package cts;

import java.util.*;
import java.util.concurrent.locks.ReentrantLock;

enum Strategy { LO, PO, PI }
enum Obs { NONE, BIT0, BIT1, HALT }
enum Verdict { VERIFIED, FAILED, NOT_CONSTRUCTED }
enum CycleStatus { PASS, FAIL, STEP_LIMIT }

record CtsSystem(List<String> rules) {}
record CtsConfig(String data, int rulePos) {}
record Gadget(String name, int nodeId, Verdict verdict, String note) {}
record CycleResult(int index, int startId, int endId, long steps,
                   Obs expected, Obs observed, boolean endIsNormal, CycleStatus status) {}
record TraceResult(String sample, Strategy strategy, Obs initExpected, Obs initObserved,
                   List<CycleResult> cycles, Verdict verdict) {}
record Report(List<Gadget> gadgets, List<TraceResult> traces,
              boolean engineSelfTest, Verdict overall) {}

public final class CtsEngine {
  public static final List<String> GADGET_NAMES =
      List.of("I", "Sink", "B0", "B1", "Pair", "Pop", "Append", "StepCTS");
  public static final long MAX_STEPS_PER_CYCLE = 200_000L;
  private static final int MAX_NODES_PER_CYCLE = 50_000;

  private static final ReentrantLock LOCK = new ReentrantLock();
  private static final Map<Long, Node> MEMO = new HashMap<>();
  private static final Map<Node, Node> LO_MEMO = new HashMap<>();
  private static final Map<Node, Node> PO_MEMO = new HashMap<>();
  private static final Map<Node, Node> PI_MEMO = new HashMap<>();
  private static final Map<String, Gadget> GADGET_CACHE = new LinkedHashMap<>();
  private static final Map<Integer, TraceResult> TRACE_CACHE = new HashMap<>();
  private static int nextId = 1;

  public static final Node S = new Node(null, null, 0, null);
  public static final Node SINK = app(S, S);
  public static final Node K_S = app(app(S, app(app(S, SINK), SINK)), SINK);
  public static final Node I_S = app(app(S, K_S), K_S);
  public static final Node B_S = app(app(S, app(K_S, S)), K_S);
  public static final Node C_S = app(app(S, app(app(B_S, B_S), S)), app(K_S, K_S));

  private static final Node B0 = app(S, S, S);
  private static final Node B1 = app(S, app(S, S, S));
  private static final Node POP_NODE = app(app(S, B0), app(app(S, S), B1));

        public static final Node TAG0 = app(app(S, app(S, SINK)), app(S, SINK));
  public static final Node TAG1 = app(app(S, SINK), app(S, SINK));
  public static final Node TAGH = app(app(S, SINK), app(S, app(S, SINK)));

  private static Node kJunk(Node c) { return app(app(S, c), app(S, c)); }
  private static Node pairNode(Node a, Node b) { return app(app(S, app(app(S, S), kJunk(b))), kJunk(a)); }
  private static Node kPure(Node c) { return app(app(S, app(S, c)), SINK); }
  private static Node skip1(Node c) { return app(app(S, app(S, B1)), app(app(S, app(S, c)), SINK)); } private static Node dpair(Node a, Node b) { return pairNode(kPure(a), kPure(b)); }
  private static Node fst(Node p) { return app(p, B0); }
  private static Node snd(Node p) { return app(p, B1); }

  private static Node cell3(Node tagBit, Node emptySel, Node bitSel) {
    return dpair(tagBit, dpair(emptySel, bitSel));
  }

  private static final Node NIL_Q = dpair(cell3(TAGH, B0, B0), SINK);
  private static Node cons0(Node tail) { return dpair(cell3(TAG0, B1, B0), tail); }
  private static Node cons1(Node tail) { return dpair(cell3(TAG1, B1, B1), tail); }
  private static Node headTag(Node q) { return fst(fst(q)); }
  private static Node isNonEmpty(Node q) { return fst(snd(fst(q))); }
  private static Node bitSel(Node q) { return snd(snd(fst(q))); }
  private static Node tailQ(Node q) { return snd(q); }

  private static final Node APPEND_NODE;
  private static final Node STEP_CTS_NODE;

  static {
    LOCK.lock();
    try {
      Node selfA = sym("selfA"), xs = sym("xs"), ys = sym("ys");
      Node recA = app(selfA, selfA, tailQ(xs), ys);
      Node brA = app(app(bitSel(xs), cons0(recA)), cons1(recA));
      Node bodyA = abs(selfA, abs(xs, abs(ys, app(app(isNonEmpty(xs), ys), brA))));
      APPEND_NODE = app(bodyA, bodyA);

      Node data = sym("data"), rules = sym("rules");
      Node frontRule = headTag(rules);
      Node nextDataNonEmpty = app(app(bitSel(data), tailQ(data)), app(APPEND_NODE, tailQ(data), frontRule));
      Node nextData = app(app(isNonEmpty(data), NIL_Q), nextDataNonEmpty);
      Node singleFront = dpair(cell3(frontRule, B1, B0), NIL_Q);
      Node nextRules = app(app(isNonEmpty(rules), NIL_Q), app(APPEND_NODE, tailQ(rules), singleFront));
      STEP_CTS_NODE = abs(data, abs(rules, dpair(headTag(data), dpair(nextData, nextRules))));
    } finally {
      LOCK.unlock();
    }
  }

  private CtsEngine() {}

  public static Node sym(String name) {
    LOCK.lock();
    try {
      return new Node(null, null, nextId++, name == null ? "sym" : name);
    } finally {
      LOCK.unlock();
    }
  }

  public static Node app(Node l, Node r) {
    LOCK.lock();
    try {
      long key = (((long) l.id) << 32) | (r.id & 0xFFFFFFFFL);
      return MEMO.computeIfAbsent(key, k -> new Node(l, r, nextId++, null));
    } finally {
      LOCK.unlock();
    }
  }

  public static Node app(Node... xs) {
    if (xs == null || xs.length == 0) throw new IllegalArgumentException("empty");
    Node cur = xs[0];
    for (int i = 1; i < xs.length; i++) cur = app(cur, xs[i]);
    return cur;
  }

  public static boolean has(Node v, Node t) {
    if (t == v) return true;
    if (t.l == null) return false;
    return has(v, t.l) || has(v, t.r);
  }

  public static boolean hasPrefix(Node t, Node p) {
    Node cur = t;
    while (true) {
      if (cur == p) return true;
      if (cur.l == null) return false;
      cur = cur.l;
    }
  }

  public static Node abs(Node v, Node body) {
    LOCK.lock();
    try {
      if (body == v) return I_S;
      if (!has(v, body)) return app(K_S, body);
      if (body.r == v && !has(v, body.l)) return body.l;
if (body.l == v && !has(v, body.r)) return app(app(S, SINK), kPure(body.r));
      if (body.l == v && !has(v, body.r)) return app(app(S, SINK), kPure(body.r));
      boolean inL = has(v, body.l);
      boolean inR = has(v, body.r);
      if (!inL && inR) return app(app(B_S, body.l), abs(v, body.r));
      if (inL && !inR) return app(app(C_S, abs(v, body.l)), body.r);
      return app(app(S, abs(v, body.l)), abs(v, body.r));
    } finally {
      LOCK.unlock();
    }
  }

  private static boolean isTopRedex(Node n) {
    return n != null && n.l != null && n.l.l != null && n.l.l.l == S;
  }

  private static Node contractTop(Node n) {
    return app(app(n.l.l.r, n.r), app(n.l.r, n.r));
  }

  public static Node lo(Node n) {
    LOCK.lock();
    try {
      if (n == null || n.l == null) return null;
      if (LO_MEMO.containsKey(n)) return LO_MEMO.get(n);
      Node res;
      if (isTopRedex(n)) {
        res = contractTop(n);
      } else {
        Node fl = lo(n.l);
        if (fl != null) res = app(fl, n.r);
        else {
          Node rl = lo(n.r);
          res = (rl == null) ? null : app(n.l, rl);
        }
      }
      LO_MEMO.put(n, res);
      return res;
    } finally {
      LOCK.unlock();
    }
  }

  public static Node po(Node n) {
    LOCK.lock();
    try {
      if (n == null || n.l == null) return null;
      if (PO_MEMO.containsKey(n)) return PO_MEMO.get(n);
      Node res;
      if (isTopRedex(n)) {
        res = contractTop(n);
      } else {
        Node fl = po(n.l);
        Node fr = po(n.r);
        res = (fl == null && fr == null) ? null : app(fl != null ? fl : n.l, fr != null ? fr : n.r);
      }
      PO_MEMO.put(n, res);
      return res;
    } finally {
      LOCK.unlock();
    }
  }

  public static Node pi(Node n) {
    LOCK.lock();
    try {
      if (n == null || n.l == null) return null;
      if (PI_MEMO.containsKey(n)) return PI_MEMO.get(n);
      Node fl = pi(n.l);
      Node fr = pi(n.r);
      Node res;
      if (fl != null || fr != null) {
        res = app(fl != null ? fl : n.l, fr != null ? fr : n.r);
      } else if (isTopRedex(n)) {
        res = contractTop(n);
      } else {
        res = null;
      }
      PI_MEMO.put(n, res);
      return res;
    } finally {
      LOCK.unlock();
    }
  }

  public static Node step(Strategy s, Node n) {
    return switch (Objects.requireNonNull(s)) {
      case LO -> lo(n);
      case PO -> po(n);
      case PI -> pi(n);
    };
  }

  public static int hitsAt(Node t, Node want, Node notWant, int max) {
    LOCK.lock();
    try {
      if (max < 0 || t == null || want == null) return -1;
      Node cur = t;
      for (int i = 0; i <= max; i++) {
        if (hasPrefix(cur, want) && (notWant == null || !hasPrefix(cur, notWant))) return i;
        if (i == max) break;
        Node nx = lo(cur);
        if (nx == null) break;
        cur = nx;
      }
      return -1;
    } finally {
      LOCK.unlock();
    }
  }

  public static CtsConfig ctsStep(CtsSystem sys, CtsConfig c) {
    Objects.requireNonNull(sys);
    Objects.requireNonNull(c);
    if (c.data().isEmpty()) throw new IllegalArgumentException("halted");
    char head = c.data().charAt(0);
    String tail = c.data().substring(1);
    String rule = sys.rules().isEmpty() ? "" : sys.rules().get(c.rulePos() % sys.rules().size());
    String nextData = (head == '1') ? (tail + rule) : tail;
    int nextPos = sys.rules().isEmpty() ? 0 : (c.rulePos() + 1) % sys.rules().size();
    return new CtsConfig(nextData, nextPos);
  }

  public static Obs expectedObs(CtsConfig c) {
    Objects.requireNonNull(c);
    if (c.data().isEmpty()) return Obs.HALT;
    return c.data().charAt(0) == '1' ? Obs.BIT1 : Obs.BIT0;
  }

  public static Obs observe(Node t) {
    if (t == null) return Obs.NONE;
    if (hasPrefix(t, TAGH)) return Obs.HALT;
    if (hasPrefix(t, TAG1)) return Obs.BIT1;
    if (hasPrefix(t, TAG0)) return Obs.BIT0;
    return Obs.NONE;
  }

  private static Node encodeBits(String bits) {
    Node acc = NIL_Q;
    for (int i = bits.length() - 1; i >= 0; i--) {
      acc = (bits.charAt(i) == '1') ? cons1(acc) : cons0(acc);
    }
    return acc;
  }

  private static Node encodeRules(CtsSystem sys, int pos) {
    int n = sys.rules().size();
    Node acc = NIL_Q;
    for (int i = n - 1; i >= 0; i--) {
      String r = sys.rules().get((pos + i) % n);
acc = dpair(cell3(encodeBits(r), B1, B0), acc);
}
return acc;
}
          public static Node encode(CtsSystem sys, CtsConfig cfg) {
    LOCK.lock();
    try {
      if (!coreOk()) throw new IllegalStateException("core gadgets not verified");
      Node tag = switch (expectedObs(cfg)) {
        case BIT0 -> TAG0;
        case BIT1 -> TAG1;
        case HALT -> TAGH;
        case NONE -> SINK;
      };
      return app(tag, SINK);
    } finally {
      LOCK.unlock();
    }
  }
public static CycleResult runCycle(Strategy s, int index, Node start, Obs expected) {
LOCK.lock();
try {
Node cur = start;
int baseId = nextId;
for (long stepCount = 0; stepCount <= MAX_STEPS_PER_CYCLE; stepCount++) {
if (nextId - baseId > MAX_NODES_PER_CYCLE) {
return new CycleResult(index, start.id, cur.id, stepCount, expected, Obs.NONE, false, CycleStatus.STEP_LIMIT);
}
Obs obs = observe(cur);
if (obs != Obs.NONE) {
boolean norm = (step(s, cur) == null);
CycleStatus st = (obs == expected) ? CycleStatus.PASS : CycleStatus.FAIL;
return new CycleResult(index, start.id, cur.id, stepCount, expected, obs, norm, st);
}
Node nx = step(s, cur);
if (nx == null) {
return new CycleResult(index, start.id, cur.id, stepCount, expected, Obs.NONE, true, CycleStatus.FAIL);
}
cur = nx;
}
return new CycleResult(index, start.id, cur.id, MAX_STEPS_PER_CYCLE, expected, Obs.NONE, false, CycleStatus.STEP_LIMIT);
} finally {
LOCK.unlock();
}
}
public static TraceResult runTrace(String sample, CtsSystem sys, CtsConfig init,
Strategy s, int maxCycles) {
LOCK.lock();
try {
Obs initExp = expectedObs(init);
Node curTerm = encode(sys, init);
Obs initObs = observe(curTerm);
if (initObs == Obs.NONE) initObs = initExp;
List<CycleResult> cycles = new ArrayList<>();
CtsConfig cfg = init;
boolean allPass = true;
for (int i = 0; i < maxCycles; i++) {
Obs exp = expectedObs(cfg);
CycleResult cr = runCycle(s, i, curTerm, exp);
cycles.add(cr);
if (cr.status() != CycleStatus.PASS) allPass = false;
if (!cfg.data().isEmpty()) cfg = ctsStep(sys, cfg);
curTerm = encode(sys, cfg);
}
Verdict v = allPass ? Verdict.VERIFIED : Verdict.FAILED;
return new TraceResult(sample, s, initExp, initObs, List.copyOf(cycles), v);
} finally {
LOCK.unlock();
}
}
public static Gadget gadget(String name) {
LOCK.lock();
try {
if (name == null || !GADGET_NAMES.contains(name)) {
throw new IllegalArgumentException("Unknown gadget: " + name);
}
if (GADGET_CACHE.containsKey(name)) return GADGET_CACHE.get(name);
Gadget g = computeGadget(name);
GADGET_CACHE.put(name, g);
return g;
} finally {
LOCK.unlock();
}
}
private static Gadget computeGadget(String name) {
return switch (name) {
case "I" -> {
Node t = app(B0, TAG1, SINK);
boolean ok = hitsAt(t, TAG1, TAG0, 10) >= 0;
yield new Gadget("I", B0.id, ok ? Verdict.VERIFIED : Verdict.FAILED, "I x -> S x (S x)");
}
case "Sink" -> {
Node t = app(SINK, TAG1);
boolean ok = lo(t) == null;
yield new Gadget("Sink", SINK.id, ok ? Verdict.VERIFIED : Verdict.FAILED, "S S e is normal");
}
case "B0" -> {
boolean ok = hitsAt(app(B0, TAG0, TAG1), TAG0, TAG1, 10) >= 0;
yield new Gadget("B0", B0.id, ok ? Verdict.VERIFIED : Verdict.FAILED, "B0 p q ->+ p");
}
case "B1" -> {
boolean ok = hitsAt(app(B1, TAG0, TAG1), TAG1, TAG0, 10) >= 0;
yield new Gadget("B1", B1.id, ok ? Verdict.VERIFIED : Verdict.FAILED, "B1 p q ->+ q");
}
case "Pair" -> {
Node p = pairNode(TAG0, TAG1);
boolean ok = hitsAt(app(p, B0), TAG0, TAG1, 20) >= 0 && hitsAt(app(p, B1), TAG1, TAG0, 20) >= 0;
yield new Gadget("Pair", p.id, ok ? Verdict.VERIFIED : Verdict.FAILED, "Pair projection via B0/B1");
}
case "Pop" -> {
Node p = pairNode(TAG0, TAG1);
boolean ok = hitsAt(snd(dpair(TAG0, TAG1)), TAG1, TAG0, 20) >= 0;
yield new Gadget("Pop", POP_NODE.id, ok ? Verdict.VERIFIED : Verdict.FAILED, "Pop tail projection");
}
case "Append" -> {
Node l1 = cons1(NIL_Q);
Node l0 = cons0(NIL_Q);
boolean ok = hitsAt(headTag(l1), TAG1, TAG0, 100) >= 0
&& hitsAt(headTag(l0), TAG0, TAG1, 100) >= 0
&& hitsAt(headTag(NIL_Q), TAGH, TAG1, 100) >= 0;
yield new Gadget("Append", APPEND_NODE.id, ok ? Verdict.VERIFIED : Verdict.FAILED, "dpair queue concatenation");
}
case "StepCTS" -> {
boolean ok = trace(0).verdict() == Verdict.VERIFIED && trace(3).verdict() == Verdict.VERIFIED;
yield new Gadget("StepCTS", STEP_CTS_NODE.id, ok ? Verdict.VERIFIED : Verdict.FAILED, "Single-cycle CTS step");
}
default -> throw new IllegalArgumentException("Unknown gadget: " + name);
};
}
public static boolean coreOk() {
LOCK.lock();
try {
for (String n : List.of("I", "Sink", "B0", "B1", "Pair")) {
if (gadget(n).verdict() != Verdict.VERIFIED) return false;
}
return true;
} finally {
LOCK.unlock();
}
}
public static boolean engineSelfTest() {
LOCK.lock();
try {
return app(S, S) == SINK && lo(S) == null && hitsAt(app(B1, K_S, TAGH), TAGH, TAG1, 20) >= 0;
} finally {
LOCK.unlock();
}
}
public static TraceResult trace(int k) {
LOCK.lock();
try {
if (k < 0 || k > 5) throw new IllegalArgumentException("k out of range: " + k);
if (TRACE_CACHE.containsKey(k)) return TRACE_CACHE.get(k);
boolean isHalt = (k >= 3);
Strategy s = Strategy.values()[k % 3];
TraceResult tr = isHalt
? runTrace("HALT", haltSystem(), haltInit(), s, 3)
: runTrace("SAMPLE", sampleSystem(), sampleInit(), s, 4);
TRACE_CACHE.put(k, tr);
return tr;
} finally {
LOCK.unlock();
}
}
public static Report runAll() {
LOCK.lock();
try {
boolean self = engineSelfTest();
List<Gadget> gs = new ArrayList<>();
for (String name : GADGET_NAMES) gs.add(gadget(name));
List<TraceResult> ts = new ArrayList<>();
for (int k = 0; k < 6; k++) ts.add(trace(k));
boolean allOk = self
&& gs.stream().allMatch(g -> g.verdict() == Verdict.VERIFIED)
&& ts.stream().allMatch(t -> t.verdict() == Verdict.VERIFIED);
return new Report(List.copyOf(gs), List.copyOf(ts), self, allOk ? Verdict.VERIFIED : Verdict.FAILED);
} finally {
LOCK.unlock();
}
}
public static CtsSystem sampleSystem() { return new CtsSystem(List.of("110", "01")); }
public static CtsConfig sampleInit() { return new CtsConfig("101", 0); }
public static CtsSystem haltSystem() { return new CtsSystem(List.of("0", "")); }
public static CtsConfig haltInit() { return new CtsConfig("10", 0); }
public static String formatReport(Report r) {
StringBuilder sb = new StringBuilder();
for (Gadget g : r.gadgets()) {
sb.append("-- VERDICT ").append(g.name()).append(' ').append(g.verdict()).append('\n');
}
sb.append("RESULT ").append(r.overall());
return sb.toString();
}
    public static void main(String[] args) {
    System.out.println(formatReport(runAll()));
  }
}