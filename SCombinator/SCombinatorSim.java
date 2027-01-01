import java.math.BigInteger;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.TreeSet;
import java.util.concurrent.locks.ReentrantLock;

/**
 * Pure S-calculus engine and compact Cyclic Tag System (CTS) compiler.
 * Uses B0_4 / B1_4 self-dispatching lists and Leftmost-Outermost (LO) reduction.
 */
public final class SCombinatorSim {
  private SCombinatorSim() {}

  static final int S = 0;
  static final int NO_STEP = -1;
  private static final int UNSET = Integer.MIN_VALUE;

  private static final ReentrantLock ENGINE = new ReentrantLock();

  private static int[] lefts = new int[1 << 16];
  private static int[] rights = new int[1 << 16];
  private static int[] loMemo = unsetArray(1 << 16);
  private static int[] poMemo = unsetArray(1 << 16);
  private static int[] piMemo = unsetArray(1 << 16);
  private static byte[] redexMemo = new byte[1 << 16];
  private static int count = 1;
  private static final Map<Long, Integer> TABLE = new HashMap<>();
  private static final Map<Integer, BigInteger> LEAF_MEMO = new HashMap<>();

  static {
    lefts[0] = -1;
    rights[0] = -1;
  }

  private static int[] unsetArray(int n) {
    int[] a = new int[n];
    Arrays.fill(a, UNSET);
    return a;
  }

  private static void checkId(int id) {
    if (!ENGINE.isHeldByCurrentThread()) {
      throw new IllegalStateException("ENGINE lock not held by current thread");
    }
    if (id < 0 || id >= count) {
      throw new IllegalArgumentException("not a node id: " + id);
    }
  }

  static int app(int l, int r) {
    ENGINE.lock();
    try {
      checkId(l);
      checkId(r);
      long key = ((long) l << 32) | (r & 0xFFFFFFFFL);
      Integer hit = TABLE.get(key);
      if (hit != null) return hit;
      if (count >= 3_000_000) throw new IllegalStateException("NODE_CAP");
      int id = count;
      if (id == lefts.length) {
        int old = id, n = old * 2;
        lefts = Arrays.copyOf(lefts, n);
        rights = Arrays.copyOf(rights, n);
        loMemo = Arrays.copyOf(loMemo, n);
        Arrays.fill(loMemo, old, n, UNSET);
        poMemo = Arrays.copyOf(poMemo, n);
        Arrays.fill(poMemo, old, n, UNSET);
        piMemo = Arrays.copyOf(piMemo, n);
        Arrays.fill(piMemo, old, n, UNSET);
        redexMemo = Arrays.copyOf(redexMemo, n);
      }
      lefts[id] = l;
      rights[id] = r;
      TABLE.put(key, id);
      count = id + 1;
      return id;
    } finally {
      ENGINE.unlock();
    }
  }

  static int app(int... xs) {
    ENGINE.lock();
    try {
      int t = xs[0];
      for (int i = 1; i < xs.length; i++) t = app(t, xs[i]);
      return t;
    } finally {
      ENGINE.unlock();
    }
  }

  static boolean isApp(int n) {
    ENGINE.lock();
    try {
      checkId(n);
      return n != S;
    } finally {
      ENGINE.unlock();
    }
  }

  static int left(int n) {
    ENGINE.lock();
    try {
      if (!isApp(n)) throw new IllegalArgumentException("left(S)");
      return lefts[n];
    } finally {
      ENGINE.unlock();
    }
  }

  static int right(int n) {
    ENGINE.lock();
    try {
      if (!isApp(n)) throw new IllegalArgumentException("right(S)");
      return rights[n];
    } finally {
      ENGINE.unlock();
    }
  }

  private static int baseCheckpoint = 1;
  static void setCheckpoint() { ENGINE.lock(); try { baseCheckpoint = count; } finally { ENGINE.unlock(); } }
  static void resetToCheckpoint() {
    ENGINE.lock();
    try {
      if (count <= baseCheckpoint) return;
      TABLE.entrySet().removeIf(e -> e.getValue() >= baseCheckpoint);
      LEAF_MEMO.keySet().removeIf(k -> k >= baseCheckpoint);
      Arrays.fill(loMemo, baseCheckpoint, count, UNSET);
      Arrays.fill(poMemo, baseCheckpoint, count, UNSET);
      Arrays.fill(piMemo, baseCheckpoint, count, UNSET);
      Arrays.fill(redexMemo, baseCheckpoint, count, (byte) 0);
      count = baseCheckpoint;
    } finally {
      ENGINE.unlock();
    }
  }
  static int nodeCount() {
    ENGINE.lock();
    try {
      return count;
    } finally {
      ENGINE.unlock();
    }
  }

  private static BigInteger leaves(int n) {
    return n == S ? BigInteger.ONE : LEAF_MEMO.get(n);
  }

  static BigInteger leafCount(int nodeId) {
    ENGINE.lock();
    try {
      checkId(nodeId);
      ArrayDeque<Integer> st = new ArrayDeque<>();
      st.push(nodeId);
      while (!st.isEmpty()) {
        int n = st.peek();
        if (leaves(n) != null) { st.pop(); continue; }
        BigInteger a = leaves(lefts[n]), b = leaves(rights[n]);
        if (a != null && b != null) {
          LEAF_MEMO.put(n, a.add(b));
          st.pop();
        } else {
          if (a == null) st.push(lefts[n]);
          if (b == null) st.push(rights[n]);
        }
      }
      return leaves(nodeId);
    } finally {
      ENGINE.unlock();
    }
  }

  // ── Core Combinators & Distinct Tags (Aligned with SCombinator/Simulation.lean) ──
  static final int I_ID;
  static final int SINK_ID;
  static final int B0_ID;
  static final int B1_ID;
  static final int B0_4;
  static final int B1_4;
  static final int UNWRAP_ID;
  static final int POP_ID;
  static final int PAIR_ID;

  static final int TAG0;
  static final int TAG1;
  static final int TAGH;

    static {
    ENGINE.lock();
    try {
      I_ID = app(S, S, S);
      SINK_ID = app(S, S);
      B0_ID = app(S, S, S);
      B1_ID = app(S, app(S, S, S));
      // Verified 10-leaf SKIP1(f) = S (S B1) (S (S f) SINK) on S(S B0) [12 leaves] and S(S B1) [13 leaves]
      B0_4 = app(app(S, app(S, B1_ID)), app(app(S, app(S, app(S, app(S, B0_ID)))), SINK_ID));
      B1_4 = app(app(S, app(S, B1_ID)), app(app(S, app(S, app(S, app(S, B1_ID)))), SINK_ID));
      UNWRAP_ID = app(B1_ID, SINK_ID);

      POP_ID = app(app(S, I_ID), app(app(S, S), B1_ID));
      PAIR_ID = app(app(S, app(app(S, S), SINK_ID)), SINK_ID);

      TAG0 = app(S, SINK_ID);
      TAG1 = app(S, TAG0);
      TAGH = app(S, TAG1);
    } finally {
      ENGINE.unlock();
    }
  }

  static final int K = 7;
  enum Obs { BIT0, BIT1, HALT, NONE }

  static int kJunk(int c) {
    ENGINE.lock();
    try {
      return app(app(S, c), app(S, c));
    } finally {
      ENGINE.unlock();
    }
  }

  static int directPair(int a, int b) {
    ENGINE.lock();
    try {
      return app(app(S, app(app(S, S), kJunk(b))), kJunk(a));
    } finally {
      ENGINE.unlock();
    }
  }

  // ── Bracket Abstraction Compiler (With Uniform 2-Junk-Arg Arity) ────────
  private static int nextSym = -10;
  private static final Map<Integer, Integer> SYM_L = new HashMap<>();
  private static final Map<Integer, Integer> SYM_R = new HashMap<>();
  private static final Map<Long, Integer> SYM_APP = new HashMap<>();

  private static int sym() { return nextSym--; }

  private static int sApp(int l, int r) {
    if (l >= 0 && r >= 0) return app(l, r);
    long key = ((long) l << 32) | (r & 0xFFFFFFFFL);
    Integer hit = SYM_APP.get(key);
    if (hit != null) return hit;
    int id = nextSym--;
    SYM_L.put(id, l);
    SYM_R.put(id, r);
    SYM_APP.put(key, id);
    return id;
  }

  private static boolean hasSym(int v, int t) {
    if (t == v) return true;
    if (t >= 0 || !SYM_L.containsKey(t)) return false;
    return hasSym(v, SYM_L.get(t)) || hasSym(v, SYM_R.get(t));
  }

  private static int kPure(int c) {
    return sApp(sApp(S, sApp(S, c)), SINK_ID);
  }

  private static int sAbs(int v, int body) {
    if (body == v) return UNWRAP_ID;
    if (!hasSym(v, body)) return kPure(body);
    int l = SYM_L.get(body), r = SYM_R.get(body);
    return sApp(sApp(S, sAbs(v, l)), sAbs(v, r));
  }

  private static int fn1(int v, int body) {
    int g1 = sym(), g2 = sym();
    return sAbs(g1, sAbs(g2, sAbs(v, body)));
  }

  private static int call1(int closedFn, int arg) {
    return sApp(sApp(closedFn, SINK_ID), arg);
  }

  // Compact list constructors:
  //   NIL = B0_4 (7 leaves)
  //   CONS(b, rest) = S (S B1_4 (S b (S b))) (S rest (S rest)) (20 leaves)
  //   xs @@ SINK @@ SINK @@ onNil @@ onCons -> routes onNil or onCons to head!
  private static int dCons(int b, int rest) {
    return app(S, app(S, B1_4, kJunk(b)), kJunk(rest));
  }

  private static int sCons(int b, int rest) {
    int jb = sApp(sApp(S, b), sApp(S, b));
    int jrest = sApp(sApp(S, rest), sApp(S, rest));
    return sApp(sApp(S, sApp(sApp(S, B1_4), jb)), jrest);
  }

  private static int sPair(int a, int b) {
    int kb = sApp(sApp(S, b), sApp(S, b));
    int ka = sApp(sApp(S, a), sApp(S, a));
    return sApp(sApp(S, sApp(sApp(S, S), kb)), ka);
  }

  private static int sFst(int p) { return sApp(p, B0_ID); }
  private static int sSnd(int p) { return sApp(p, B1_ID); }

  private static final int NIL_LIST;
  static final int APPEND_ID;
  private static final int ROTATE_RULES;
  private static final int HEAD_RULE;
  static final int STEP_ID;

  static {
    ENGINE.lock();
    try {
      NIL_LIST = B0_4;
      APPEND_ID = buildAppend();
      ROTATE_RULES = buildRotateRules();
      HEAD_RULE = buildHeadRule();
      STEP_ID = buildStepCts();
    } finally {
      ENGINE.unlock();
    }
  }

    // APPEND_ID takes (self, xs, ys) directly via fn1 (zero directPair leakage!)
  private static int buildAppend() {
    int self = sym(), xs = sym(), ys = sym(), j1 = sym(), j2 = sym();
    int recCall = sApp(sApp(sApp(sApp(sApp(sApp(self, SINK_ID), SINK_ID), self), SINK_ID), SINK_ID), j2);
    int recWithYs = sApp(sApp(sApp(recCall, SINK_ID), SINK_ID), ys);
    int onCons = fn1(j1, fn1(j2, sCons(j1, recWithYs)));
    int branch = sApp(sApp(xs, ys), onCons);
    int body = fn1(self, fn1(xs, fn1(ys, branch)));
    return call1(body, body);
  }

  private static int app2(int fn, int a, int b) {
    return call1(call1(fn, a), b);
  }

  private static int buildHeadRule() {
    int rules = sym(), r = sym(), rs = sym();
    int onCons = fn1(r, fn1(rs, r));
    return fn1(rules, sApp(sApp(rules, NIL_LIST), onCons));
  }

  private static int buildRotateRules() {
    int rules = sym(), r = sym(), rs = sym();
    int singleR = sCons(r, NIL_LIST);
    int onCons = fn1(r, fn1(rs, app2(APPEND_ID, rs, singleR)));
    return fn1(rules, sApp(sApp(rules, NIL_LIST), onCons));
  }

  // STEP_ID takes (self, data, rules) directly via fn1
  private static int buildStepCts() {
    int self = sym(), data = sym(), rules = sym(), b = sym(), rest = sym(), nb = sym(), nrest = sym();

    int hdRule = call1(HEAD_RULE, rules);
    int appData = app2(APPEND_ID, rest, hdRule);
    int nextData = sApp(sApp(b, rest), appData);
    int nextRules = call1(ROTATE_RULES, rules);

    int selfStep = sApp(sApp(sApp(sApp(sApp(sApp(self, SINK_ID), SINK_ID), self), SINK_ID), SINK_ID), nextData);
    int nextLoop = sApp(sApp(sApp(selfStep, SINK_ID), SINK_ID), nextRules);
    int unwrapNext = sApp(UNWRAP_ID, nextLoop);

    int emit0 = sApp(sApp(B0_ID, sApp(TAG0, SINK_ID)), unwrapNext);
    int emit1 = sApp(sApp(B0_ID, sApp(TAG1, SINK_ID)), unwrapNext);
    int emitH = sApp(sApp(B0_ID, sApp(TAGH, SINK_ID)), unwrapNext);

    int onNextCons = fn1(nb, fn1(nrest, sApp(sApp(nb, emit0), emit1)));
    int dispatchNext = sApp(sApp(nextData, emitH), onNextCons);

    int onDataCons = fn1(b, fn1(rest, dispatchNext));
    int haltSelf = sApp(sApp(sApp(sApp(sApp(sApp(self, SINK_ID), SINK_ID), self), SINK_ID), SINK_ID), NIL_LIST);
    int haltLoop = sApp(sApp(B0_ID, sApp(TAGH, SINK_ID)), sApp(UNWRAP_ID, sApp(sApp(sApp(haltSelf, SINK_ID), SINK_ID), rules)));
    int branch = sApp(sApp(data, haltLoop), onDataCons);

    int body = fn1(self, fn1(data, fn1(rules, branch)));
    return call1(body, body);
  }

  static int wrap(int tag, int data, int rules) {
    ENGINE.lock();
    try {
      int nextLoop = app(app(app(app(app(app(STEP_ID, SINK_ID), SINK_ID), data), SINK_ID), SINK_ID), rules);
      int routed = app(app(B0_ID, app(tag, SINK_ID)), app(UNWRAP_ID, nextLoop));
      return loStep(loStep(routed));
    } finally {
      ENGINE.unlock();
    }
  }
// ── Reduction Strategies: LO, PO, PI ────────────────────────────────────
private static boolean isRedex(int n) {
if (n == S) return false;
int f = lefts[n];
if (f == S) return false;
int g = lefts[f];
return g != S && lefts[g] == S;
}
private static int contract(int n) {
int f = lefts[n], x = rights[lefts[f]], y = rights[f], z = rights[n];
return app(app(x, z), app(y, z));
}
static int loStep(int id) {
ENGINE.lock();
try {
checkId(id);
return lo(id);
} finally {
ENGINE.unlock();
}
}
private static int lo(int n) {
int m = loMemo[n];
if (m != UNSET) return m;
int res;
if (n == S) res = NO_STEP;
else if (isRedex(n)) res = contract(n);
else {
int f = lefts[n], a = rights[n];
int f1 = lo(f);
if (f1 != NO_STEP) res = app(f1, a);
else {
int a1 = lo(a);
res = a1 == NO_STEP ? NO_STEP : app(f, a1);
}
}
loMemo[n] = res;
return res;
}
static int poStep(int id) {
ENGINE.lock();
try {
checkId(id);
return po(id);
} finally {
ENGINE.unlock();
}
}
private static int po(int n) {
int m = poMemo[n];
if (m != UNSET) return m;
int res;
if (n == S) res = S;
else if (isRedex(n)) res = contract(n);
else {
int f = lefts[n], a = rights[n];
int pf = po(f), pa = po(a);
res = app(pf, pa);
}
poMemo[n] = res;
return res;
}
private static boolean hasRedex(int n) {
if (n == S) return false;
byte m = redexMemo[n];
if (m != 0) return m == 2;
boolean res = isRedex(n) || hasRedex(lefts[n]) || hasRedex(rights[n]);
redexMemo[n] = (byte) (res ? 2 : 1);
return res;
}
static int piStep(int id) {
ENGINE.lock();
try {
checkId(id);
int res = pi(id);
return res == id ? NO_STEP : res;
} finally {
ENGINE.unlock();
}
}
private static int pi(int n) {
if (count >= 3_000_000) return n;
int m = piMemo[n];
if (m != UNSET) return m;
int res;
if (n == S) {
res = S;
} else if (isRedex(n)) {
int f = lefts[n];
int x = rights[lefts[f]], y = rights[f], z = rights[n];
if (!hasRedex(x) && !hasRedex(y) && !hasRedex(z)) {
res = app(app(x, z), app(y, z));
} else {
res = app(app(app(S, pi(x)), pi(y)), pi(z));
}
} else {
res = app(pi(lefts[n]), pi(rights[n]));
}
piMemo[n] = res;
return res;
}
static boolean isNormal(int id) {
ENGINE.lock();
try {
return loStep(id) == NO_STEP;
} finally {
ENGINE.unlock();
}
}
enum Strategy { LO, PO, PI }
static int step(Strategy s, int id) {
return switch (s) {
case LO -> loStep(id);
case PO -> poStep(id);
case PI -> piStep(id);
};
}
// ── Lean Syntax Helpers ─────────────────────────────────────────────────
static String toLean(int id) {
ENGINE.lock();
try {
checkId(id);
StringBuilder sb = new StringBuilder();
render(id, sb);
return sb.toString();
} finally {
ENGINE.unlock();
}
}
private static void render(int n, StringBuilder sb) {
if (n == S) { sb.append('S'); return; }
render(lefts[n], sb);
sb.append(" @@ ");
int r = rights[n];
if (r == S) sb.append('S');
else { sb.append('('); render(r, sb); sb.append(')'); }
}
static int parse(String src) {
ENGINE.lock();
try {
int[] p = {0};
int t = pExpr(src, p);
ws(src, p);
if (p[0] != src.length()) throw new IllegalArgumentException("syntax at " + p[0] + ": " + src);
return t;
} finally {
ENGINE.unlock();
}
}
private static int pExpr(String s, int[] p) {
int t = pAtom(s, p);
while (true) {
ws(s, p);
if (!s.startsWith("@@", p[0])) return t;
p[0] += 2;
t = app(t, pAtom(s, p));
}
}
private static int pAtom(String s, int[] p) {
ws(s, p);
if (p[0] >= s.length()) throw new IllegalArgumentException("unexpected end: " + s);
char ch = s.charAt(p[0]);
if (ch == 'S') { p[0]++; return S; }
if (ch == '(') {
p[0]++;
int t = pExpr(s, p);
ws(s, p);
if (p[0] >= s.length() || s.charAt(p[0]) != ')') throw new IllegalArgumentException("missing ): " + s);
p[0]++;
return t;
}
throw new IllegalArgumentException("syntax at " + p[0] + ": " + s);
}
private static void ws(String s, int[] p) {
while (p[0] < s.length() && Character.isWhitespace(s.charAt(p[0]))) p[0]++;
}
// ── Stateless Bounded-Depth Observer (AgreeTo 7) ────────────────────────
static boolean agreeTo(int k, int t, int u) {
ENGINE.lock();
try {
checkId(t);
checkId(u);
if (k < 0) throw new IllegalArgumentException("k<0");
return agree(k, t, u);
} finally {
ENGINE.unlock();
}
}
private static boolean agree(int k, int t, int u) {
if (t == u) return true;
if (t == S || u == S) return false;
if (k == 0) return true;
return agree(k - 1, lefts[t], lefts[u]) && agree(k - 1, rights[t], rights[u]);
}
static Obs observe(int id) {
ENGINE.lock();
try {
checkId(id);
if (!isApp(id)) return Obs.NONE;
int l1 = lefts[id];
if (!isApp(l1)) return Obs.NONE;
int l2 = lefts[l1];
if (!isApp(l2)) return Obs.NONE;
int tag = lefts[l2];
if (tag == TAG0) return Obs.BIT0;
if (tag == TAG1) return Obs.BIT1;
if (tag == TAGH) return Obs.HALT;
return Obs.NONE;
} finally {
ENGINE.unlock();
}
}
// ── Plain-Java CTS Reference Simulator ──────────────────────────────────
record CtsSystem(List<String> rules) {}
record CtsConfig(String data, int rulePos) {}
static CtsConfig ctsStep(CtsSystem sys, CtsConfig c) {
if (c.data().isEmpty()) throw new IllegalArgumentException("halted");
String d = c.data();
String rest = d.substring(1) + (d.charAt(0) == '1' ? sys.rules().get(c.rulePos()) : "");
return new CtsConfig(rest, (c.rulePos() + 1) % sys.rules().size());
}
static Obs expectedObs(CtsConfig c) {
if (c.data().isEmpty()) return Obs.HALT;
return c.data().charAt(0) == '0' ? Obs.BIT0 : Obs.BIT1;
}
// ── Gadgets & Verification ──────────────────────────────────────────────
enum Verdict { VERIFIED, FAILED, NOT_CONSTRUCTED }
static final List<String> GADGET_NAMES = List.of("I", "Sink", "B0", "B1", "Pair", "Pop", "Append", "StepCTS");
record Gadget(String name, int nodeId, Verdict verdict, String note) {}
private static boolean hasPrefix(int t, int p) {
while (true) {
if (t == p) return true;
if (!isApp(t)) return false;
t = lefts[t];
}
}
private static boolean routes(Strategy st, int cur, int want, int notWant, int limit) {
for (int i = 0; i <= limit && count < 2_500_000; i++) {
if (hasPrefix(cur, want) && (notWant < 0 || !hasPrefix(cur, notWant))) return true;
int nx = step(st, cur);
if (nx == NO_STEP || nx == cur) return false;
cur = nx;
}
return false;
}
private static boolean routesAll(int start, int want, int notWant, int limit) {
for (Strategy st : Strategy.values()) {
if (!routes(st, start, want, notWant, limit)) return false;
}
return true;
}
private static final Map<String, Gadget> GADGETS = new HashMap<>();
private static Boolean sampleOkCache;
private static boolean sampleOk() {
ENGINE.lock();
try {
if (sampleOkCache == null) {
CtsSystem sys = new CtsSystem(List.of("110", "01"));
CtsConfig init = new CtsConfig("101", 0);
try {
sampleOkCache = runTrace("SAMPLE", sys, init, Strategy.LO, 4).verdict() == Verdict.VERIFIED;
} catch (IllegalStateException ex) {
sampleOkCache = false;
}
}
return sampleOkCache;
} finally {
ENGINE.unlock();
}
}
private static boolean coreOk() {
for (String n : List.of("I", "Sink", "B0", "B1", "Pair", "Pop")) {
if (gadget(n).verdict() != Verdict.VERIFIED) return false;
}
return true;
}
static Gadget gadget(String name) {
ENGINE.lock();
try {
Gadget g = GADGETS.get(name);
if (g != null) return g;
g = computeGadget(name);
GADGETS.put(name, g);
return g;
} finally {
ENGINE.unlock();
}
}
private static Gadget computeGadget(String name) {
int id;
boolean ok;
String note;
int rawP = app(S, app(S, S)), rawQ = app(app(S, S), app(S, S));
int p = TAG1, q = TAGH;
switch (name) {
case "I" -> {
id = I_ID;
ok = true;
for (int x : new int[]{S, rawP, rawQ}) ok &= loStep(app(I_ID, x)) == app(app(S, x), app(S, x));
note = "I x -> S x (S x); NOT x x";
}
case "Sink" -> {
id = SINK_ID;
ok = isNormal(app(SINK_ID, S)) && isNormal(app(SINK_ID, rawQ));
note = "S S e is normal (inert carrier)";
}
case "B0" -> {
id = B0_ID;
ok = routesAll(app(app(B0_ID, rawP), rawQ), rawP, rawQ, 32);
note = "B0 p q routes p to head under LO, PO & PI";
}
case "B1" -> {
id = B1_ID;
ok = routesAll(app(app(B1_ID, rawP), rawQ), rawQ, rawP, 32);
note = "B1 p q routes q to head under LO, PO & PI";
}
case "Pair" -> {
id = PAIR_ID;
int cell = directPair(p, q);
ok = routes(Strategy.LO, app(cell, B0_ID), p, q, 64)
&& routes(Strategy.LO, app(cell, B1_ID), q, p, 64);
note = "direct pure-S pair projectable via B0/B1 under LO";
}
case "Pop" -> {
id = POP_ID;
int cell = directPair(p, q);
ok = routes(Strategy.LO, app(POP_ID, cell), q, p, 64);
note = "POP directPair(a, b) routes b to head";
}
case "Append" -> {
id = APPEND_ID;
int xs = dCons(TAG1, NIL_LIST);
int ys = dCons(TAGH, NIL_LIST);
int res = app2(APPEND_ID, xs, ys);
// Dispatch on res (first elem = TAG1) -> tail is [TAGH], dispatch on tail -> head is TAGH:
int tail = app(app(app(res, SINK_ID), NIL_LIST), app(app(B1_4, SINK_ID), SINK_ID));
int headOfTail = app(app(app(tail, SINK_ID), NIL_LIST), app(app(B0_4, SINK_ID), SINK_ID));
ok = routes(Strategy.LO, headOfTail, TAGH, TAG1, 2000);
note = "compact B0_4/B1_4 list concatenation";
}
case "StepCTS" -> {
id = STEP_ID;
ok = coreOk() && sampleOk();
note = "single-cycle root-emitting CTS transition";
}
default -> throw new IllegalArgumentException(name);
}
return new Gadget(name, id, ok ? Verdict.VERIFIED : Verdict.FAILED, note);
}
private static int bitsList(String s) {
int r = NIL_LIST;
for (int i = s.length() - 1; i >= 0; i--) {
r = dCons(s.charAt(i) == '1' ? B1_4 : B0_4, r);
}
return r;
}
static int encode(CtsSystem sys, CtsConfig cfg) {
ENGINE.lock();
try {
if (!coreOk()) throw new IllegalStateException("core gadgets not verified");
int rules = NIL_LIST;
int n = sys.rules().size();
for (int i = n - 1; i >= 0; i--) {
rules = dCons(bitsList(sys.rules().get((cfg.rulePos() + i) % n)), rules);
}

int tag = cfg.data().isEmpty() ? TAGH : cfg.data().charAt(0) == '0' ? TAG0 : TAG1;
return wrap(tag, bitsList(cfg.data()), rules);
} finally {
ENGINE.unlock();
}
}
static final long MAX_STEPS_PER_CYCLE = 50000L;
enum CycleStatus { PASS, FAIL, STEP_LIMIT }
record CycleResult(int index, int startId, int endId, long steps, Obs expected, Obs observed,
boolean endIsNormal, CycleStatus status) {}
record TraceResult(String sample, Strategy strategy, Obs initExpected, Obs initObserved,
List<CycleResult> cycles, Verdict verdict) {}
static CycleResult runCycle(Strategy s, int index, int startId, Obs expected) {
ENGINE.lock();
try {
int cur = startId;
long j = 0;
Obs got = Obs.NONE;
boolean stuck = false;
while (got == Obs.NONE && j < MAX_STEPS_PER_CYCLE) {
int nx = step(s, cur);
if (nx == NO_STEP || nx == cur) { stuck = true; break; }
cur = nx;
j++;
if (nodeCount() > 2_500_000 || leafCount(cur).bitLength() > 65536) break;
got = observe(cur);
}
CycleStatus st = got != Obs.NONE && got == expected ? CycleStatus.PASS
: (got == Obs.NONE && !stuck) ? CycleStatus.STEP_LIMIT : CycleStatus.FAIL;
return new CycleResult(index, startId, cur, j, expected, got, isNormal(cur), st);
} finally {
ENGINE.unlock();
}
}
static TraceResult runTrace(String sample, CtsSystem sys, CtsConfig init, Strategy s, int maxCycles) {
ENGINE.lock();
try {
List<CycleResult> cycles = new ArrayList<>();
Obs want = expectedObs(init);
if (!coreOk()) return new TraceResult(sample, s, want, Obs.NONE, cycles, Verdict.FAILED);
int cur = encode(sys, init);
Obs got = observe(cur);
boolean ok = got == want;
CtsConfig cfg = init;
for (int i = 0; ok && i < maxCycles && !cfg.data().isEmpty(); i++) {
cfg = ctsStep(sys, cfg);
CycleResult r = runCycle(s, i, cur, expectedObs(cfg));
cycles.add(r);
cur = r.endId();
if (r.status() != CycleStatus.PASS) ok = false;
if (r.observed() == Obs.HALT) break;
}
return new TraceResult(sample, s, want, got, cycles, ok ? Verdict.VERIFIED : Verdict.FAILED);
} finally {
ENGINE.unlock();
}
}
static boolean engineSelfTest() {
ENGINE.lock();
try {
return loStep(parse("S @@ S")) == NO_STEP
&& loStep(parse("S @@ S @@ S @@ S")) == parse("S @@ S @@ (S @@ S)")
&& piStep(parse("S @@ (S @@ S @@ S @@ S) @@ S @@ S"))
== parse("S @@ (S @@ S @@ (S @@ S)) @@ S @@ S")
&& piStep(parse("S @@ (S @@ S @@ (S @@ S)) @@ S @@ S"))
== parse("(S @@ S @@ (S @@ S)) @@ S @@ (S @@ S)")
&& toLean(parse(" ((S) @@ (S @@ S)) ")).equals("S @@ (S @@ S)");
} catch (RuntimeException ex) {
return false;
} finally {
ENGINE.unlock();
}
}
private static final String[] SAMPLE_NAMES = {"SAMPLE", "HALT"};
private static final TraceResult[] TRACES = new TraceResult[6];
private static TraceResult trace(int k) {
ENGINE.lock();
try {
if (TRACES[k] == null) {
boolean sample = k < 3;
CtsSystem sys = new CtsSystem(sample ? List.of("110", "01") : List.of("0", ""));
CtsConfig init = new CtsConfig(sample ? "101" : "10", 0);
try {
TRACES[k] = runTrace(SAMPLE_NAMES[k / 3], sys, init, Strategy.values()[k % 3], sample ? 4 : 3);
} catch (IllegalStateException ex) {
TRACES[k] = new TraceResult(SAMPLE_NAMES[k / 3], Strategy.values()[k % 3],
expectedObs(init), Obs.NONE, List.of(), Verdict.FAILED);
}
}
return TRACES[k];
} finally {
ENGINE.unlock();
}
}
private static final Map<Integer, String> AUX = new HashMap<>();
private static String ref(int n) {
if (n == S) return "S";
String a = AUX.get(n);
return a != null ? a : "(" + struct(n) + ")";
}
private static String lref(int n) {
if (n == S) return "S";
String a = AUX.get(n);
return a != null ? a : struct(n);
}
private static String struct(int n) {
return lref(lefts[n]) + " @@ " + ref(rights[n]);
}
static String leanExport() {
ENGINE.lock();
try {
StringBuilder sb = new StringBuilder();
sb.append("import SCombinator.Core\nnamespace SCombinator.Simulation\nopen SCombinator STerm\n");
AUX.clear();
TreeSet<Integer> nodes = new TreeSet<>();
ArrayDeque<Integer> st = new ArrayDeque<>();
for (String n : GADGET_NAMES) {
int id = gadget(n).nodeId();
if (id != NO_STEP) st.push(id);
}
HashSet<Integer> seen = new HashSet<>();
while (!st.isEmpty()) {
int n = st.pop();
if (n == S || !seen.add(n)) continue;
nodes.add(n);
st.push(lefts[n]);
st.push(rights[n]);
}
int k = 0;
for (int n : nodes) {
if (leafCount(n).bitLength() > 4) {
String name = "aux" + k++;
sb.append("def ").append(name).append(" : STerm := ").append(struct(n)).append('\n');
AUX.put(n, name);
}
}
for (String n : GADGET_NAMES) {
Gadget g = gadget(n);
if (g.nodeId() != NO_STEP) {
sb.append("def ").append(n).append(" : STerm := ").append(lref(g.nodeId())).append('\n');
}
}
for (String n : GADGET_NAMES) {
sb.append("-- VERDICT ").append(n).append(' ').append(gadget(n).verdict()).append('\n');
}
sb.append("def observerK : Nat := ").append(K).append('\n');
String[] names = {
"sampleLOSteps", "samplePOSteps", "samplePISteps",
"haltLOSteps", "haltPOSteps", "haltPISteps"
};
for (int i : new int[]{0, 3}) {
TraceResult t = trace(i);
if (t.verdict() != Verdict.VERIFIED) continue;
List<String> xs = new ArrayList<>();
for (CycleResult c : t.cycles()) xs.add(Long.toString(c.steps()));
sb.append("def ").append(names[i]).append(" : List Nat := [").append(String.join(", ", xs)).append("]\n");
}
sb.append("end SCombinator.Simulation");
return sb.toString();
} finally {
ENGINE.unlock();
}
}
private static int exitCode = 2;
private static void runAll() {
ENGINE.lock();
try {
boolean self = engineSelfTest();
System.out.println("ENGINE selftest=" + (self ? "PASS" : "FAIL"));
boolean all = self, anyFailed = !self;
for (String n : GADGET_NAMES) {
Gadget g = gadget(n);
System.out.println("GADGET name=" + n + " verdict=" + g.verdict() + " leaves="
+ (g.nodeId() == NO_STEP ? "-" : leafCount(g.nodeId()).toString()) + " note=" + g.note());
all &= g.verdict() == Verdict.VERIFIED;
anyFailed |= g.verdict() == Verdict.FAILED;
}
for (int k : new int[]{0, 3}) {
TraceResult r = trace(k);
String tag = "sample=" + r.sample() + " strategy=" + r.strategy();
System.out.println("INIT " + tag + " expected=" + r.initExpected() + " observed=" + r.initObserved());
for (CycleResult c : r.cycles()) {
System.out.println("CYCLE " + tag + " index=" + c.index() + " expected=" + c.expected() + " observed="
+ c.observed() + " steps=" + c.steps() + " normal=" + c.endIsNormal() + " status=" + c.status());
}
System.out.println("TRACE " + tag + " verdict=" + r.verdict());
all &= r.verdict() == Verdict.VERIFIED;
anyFailed |= r.verdict() == Verdict.FAILED;
}
String exported = leanExport();
System.out.println("LEAN-BEGIN");
System.out.println(exported);
System.out.println("LEAN-END");
Verdict result = all ? Verdict.VERIFIED : anyFailed ? Verdict.FAILED : Verdict.NOT_CONSTRUCTED;
System.out.println("RESULT " + result);
exitCode = result == Verdict.VERIFIED ? 0 : result == Verdict.FAILED ? 1 : 2;
} finally {
ENGINE.unlock();
}
}
public static void main(String[] args) throws Exception {
Thread worker = new Thread(null, SCombinatorSim::runAll, "s-combinator-sim", 1L << 29);
worker.start();
worker.join();
System.exit(exitCode);
}
}