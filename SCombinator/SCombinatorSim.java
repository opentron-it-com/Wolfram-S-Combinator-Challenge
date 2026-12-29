import java.math.BigInteger;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.TreeSet;

public final class SCombinatorSim {
  private SCombinatorSim() {}

  static final int S = 0;
  static final int NO_STEP = -1;
  private static final int UNSET = Integer.MIN_VALUE;
  private static final Thread OWNER = Thread.currentThread();
  private static final Map<Long, Integer> TABLE = new HashMap<>();
  private static int[] lefts = new int[65536];
  private static int[] rights = new int[65536];
  private static int[] loMemo = unsetArray(65536);
  private static int[] poMemo = unsetArray(65536);
  private static int count = 1;
  private static final Map<Integer, BigInteger> LEAF_MEMO = new HashMap<>();

  private static int[] unsetArray(int n) {
    int[] a = new int[n];
    Arrays.fill(a, UNSET);
    return a;
  }

  private static void checkId(int id) {
    if (Thread.currentThread() != OWNER) throw new IllegalStateException("single-threaded only");
    if (id < 0 || id >= count) throw new IllegalArgumentException("not a node id: " + id);
  }

  static int app(int l, int r) {
    checkId(l);
    checkId(r);
    long key = ((long) l << 32) | (r & 0xFFFFFFFFL);
    Integer hit = TABLE.get(key);
    if (hit != null) return hit;
    int id = count;
    if (id == lefts.length) {
      int old = id, n = old * 2;
      lefts = Arrays.copyOf(lefts, n);
      rights = Arrays.copyOf(rights, n);
      loMemo = Arrays.copyOf(loMemo, n);
      Arrays.fill(loMemo, old, n, UNSET);
      poMemo = Arrays.copyOf(poMemo, n);
      Arrays.fill(poMemo, old, n, UNSET);
    }
    lefts[id] = l;
    rights[id] = r;
    TABLE.put(key, id);
    count = id + 1;
    return id;
  }

  static boolean isApp(int n) { checkId(n); return n != S; }
  static int left(int n) { if (!isApp(n)) throw new IllegalArgumentException("left(S)"); return lefts[n]; }
  static int right(int n) { if (!isApp(n)) throw new IllegalArgumentException("right(S)"); return rights[n]; }
  static int nodeCount() { return count; }

  private static BigInteger leaves(int n) { return n == S ? BigInteger.ONE : LEAF_MEMO.get(n); }

  static BigInteger leafCount(int nodeId) {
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
  }

  // ── Core Combinators & Distinct Tags ────────────────────────────────────
  static final int I_ID = app(app(S, S), S);              // S @@ S @@ S (3 leaves)
  static final int SINK_ID = app(S, S);                   // S @@ S (2 leaves)
  static final int B0_ID = app(app(S, S), S);             // S @@ S @@ S (routes 1st arg)
  static final int B1_ID = app(S, app(app(S, S), S));     // S @@ (S @@ S @@ S) (routes 2nd arg)

  static final int TAG0 = app(S, S);                      // S @@ S
  static final int TAG1 = app(S, app(S, S));              // S @@ (S @@ S)
  static final int TAGH = app(S, app(S, app(S, S)));      // S @@ (S @@ (S @@ S))

  static final int K = 8;
  enum Obs { BIT0, BIT1, HALT, NONE }

  static int pairNode(int a, int b) {
    return app(app(S, app(S, a)), app(S, b));
  }

  // ── Non-Erasing Bracket Abstraction Compiler ────────────────────────────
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
    if (t >= 0) return false;
    return hasSym(v, SYM_L.get(t)) || hasSym(v, SYM_R.get(t));
  }

  private static int kPure(int c) {
    return app(app(S, app(S, c)), SINK_ID);
  }

  private static int sAbs(int v, int body) {
    if (body == v) return I_ID;
    if (!hasSym(v, body)) return kPure(body);
    int l = SYM_L.get(body), r = SYM_R.get(body);
    return sApp(sApp(S, sAbs(v, l)), sAbs(v, r));
  }

  private static int churchPair(int a, int b) {
    int k = sym();
    return sAbs(k, sApp(sApp(k, a), b));
  }

  private static final int U_ID = buildU();
  private static int buildU() {
    int x = sym();
    return sAbs(x, sApp(x, x));
  }

  static final int HEAD_ID = app(app(S, I_ID), S);
  static final int POP_ID = buildPop();
  private static int buildPop() {
    int p = sym();
    return sAbs(p, sApp(p, B1_ID));
  }

  static final int PAIR_ID = buildPairId();
  private static int buildPairId() {
    int a = sym(), b = sym(), k = sym();
    return sAbs(a, sAbs(b, sAbs(k, sApp(sApp(k, a), b))));
  }

  private static final int NIL_LIST = buildNilList();
  private static int buildNilList() {
    int onNil = sym(), onCons = sym();
    return sAbs(onNil, sAbs(onCons, onNil));
  }

  private static final int CONS_COMB = buildConsComb();
  private static int buildConsComb() {
    int b = sym(), rest = sym(), onNil = sym(), onCons = sym();
    return sAbs(b, sAbs(rest, sAbs(onNil, sAbs(onCons, sApp(sApp(onCons, b), rest)))));
  }

  private static int consList(int bit, int rest) {
    int onNil = sym(), onCons = sym();
    return sAbs(onNil, sAbs(onCons, sApp(sApp(onCons, bit), rest)));
  }

  static final int APPEND_ID = buildAppend();
  private static int buildAppend() {
    int self = sym(), xs = sym(), ys = sym(), dummy = sym(), b = sym(), rest = sym();
    int onNil = sAbs(dummy, ys);
    int rec = sApp(sApp(sApp(self, self), rest), ys);
    int onCons = sAbs(b, sAbs(rest, sApp(sApp(CONS_COMB, b), rec)));
    int body = sAbs(self, sAbs(xs, sAbs(ys, sApp(sApp(xs, onNil), onCons))));
    return app(U_ID, body);
  }

  private static final int ROTATE_RULES = buildRotateRules();
  private static int buildRotateRules() {
    int rules = sym(), dummy = sym(), r = sym(), rs = sym();
    int onNil = sAbs(dummy, NIL_LIST);
    int singleR = sApp(sApp(CONS_COMB, r), NIL_LIST);
    int onCons = sAbs(r, sAbs(rs, sApp(sApp(APPEND_ID, rs), singleR)));
    return sAbs(rules, sApp(sApp(rules, onNil), onCons));
  }

  private static final int HEAD_RULE = buildHeadRule();
  private static int buildHeadRule() {
    int rules = sym(), dummy = sym(), r = sym(), rs = sym();
    int onNil = sAbs(dummy, NIL_LIST);
    int onCons = sAbs(r, sAbs(rs, r));
    return sAbs(rules, sApp(sApp(rules, onNil), onCons));
  }

  static final int STEP_ID = buildStepCts();
  private static int buildStepCts() {
    int self = sym(), tagState = sym(), st = sym();
    int d0 = sym(), b = sym(), rest = sym(), d1 = sym();
    int nd = sym(), nr = sym(), nb = sym(), nrest = sym();

    int selfCall = sApp(self, self);
    int wrappedNState = sApp(sApp(S, sApp(S, churchPair(nd, nr))), SINK_ID);
    int onHalt = sAbs(d1, sApp(selfCall, sApp(TAGH, wrappedNState)));
    int onBit0 = sApp(selfCall, sApp(TAG0, wrappedNState));
    int onBit1 = sApp(selfCall, sApp(TAG1, wrappedNState));
    int onNonEmpty = sAbs(nb, sAbs(nrest, sApp(sApp(nb, onBit0), onBit1)));
    int mkResult = sAbs(nd, sAbs(nr, sApp(sApp(nd, onHalt), onNonEmpty)));

    int dataExpr = sApp(st, B0_ID);
    int rulesExpr = sApp(st, B1_ID);
    int onEmptyData = sAbs(d0, sApp(sApp(mkResult, NIL_LIST), rulesExpr));
    int appendedData = sApp(sApp(APPEND_ID, rest), sApp(HEAD_RULE, rulesExpr));
    int nextDataExpr = sApp(sApp(b, rest), appendedData);
    int nextRulesExpr = sApp(ROTATE_RULES, rulesExpr);
    int onConsData = sAbs(b, sAbs(rest, sApp(sApp(mkResult, nextDataExpr), nextRulesExpr)));
    int stepState = sAbs(st, sApp(sApp(dataExpr, onEmptyData), onConsData));

    int unpackedSt = sApp(sApp(sApp(tagState, B1_ID), I_ID), I_ID);
    int closedBody = sAbs(self, sAbs(tagState, sApp(stepState, unpackedSt)));
    return app(U_ID, closedBody);
  }

  static int wrap(int tag, int state) {
    return app(STEP_ID, app(tag, kPure(state)));
  }

  // ── Reduction ───────────────────────────────────────────────────────────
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

  static int loStep(int id) { checkId(id); return lo(id); }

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

  static int poStep(int id) { checkId(id); return po(id); }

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

  static boolean isNormal(int id) { return loStep(id) == NO_STEP; }
enum Strategy { LO, PO }
static int step(Strategy s, int id) { return s == Strategy.LO ? loStep(id) : poStep(id); }
// ── Lean syntax ─────────────────────────────────────────────────────────
static String toLean(int id) {
checkId(id);
StringBuilder sb = new StringBuilder();
render(id, sb);
return sb.toString();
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
int[] p = {0};
int t = pExpr(src, p);
ws(src, p);
if (p[0] != src.length()) throw new IllegalArgumentException("syntax at " + p[0] + ": " + src);
return t;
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
// ── State-independent bounded observer ──────────────────────────────────
static boolean agreeTo(int k, int t, int u) {
checkId(t);
checkId(u);
if (k < 0) throw new IllegalArgumentException("k<0");
return agree(k, t, u);
}
private static boolean agree(int k, int t, int u) {
if (t == u) return true;
if (t == S || u == S) return false;
if (k == 0) return true;
return agree(k - 1, lefts[t], lefts[u]) && agree(k - 1, rights[t], rights[u]);
}
static Obs observe(int id) {
checkId(id);
if (!isApp(id)) return Obs.NONE;
if (lefts[id] != STEP_ID) return Obs.NONE;
int inner = rights[id];
if (!isApp(inner)) return Obs.NONE;
int tag = lefts[inner];
if (tag == TAG0) return Obs.BIT0;
if (tag == TAG1) return Obs.BIT1;
if (tag == TAGH) return Obs.HALT;
return Obs.NONE;
}
// ── CTS oracle ──────────────────────────────────────────────────────────
record CtsSystem(List rules) {}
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
// ── Gadgets ─────────────────────────────────────────────────────────────
enum Verdict { VERIFIED, FAILED, NOT_CONSTRUCTED }
static final List GADGET_NAMES = List.of("I", "Sink", "B0", "B1", "Pair", "Pop", "Append", "StepCTS");
record Gadget(String name, int nodeId, Verdict verdict, String note) {}
private static boolean hasPrefix(int t, int p) {
while (true) {
if (t == p) return true;
if (!isApp(t)) return false;
t = lefts[t];
}
}
private static boolean routesBoth(int start, int want, int notWant, int limit) {
for (Strategy st : Strategy.values()) {
int cur = start;
boolean ok = false;
for (int i = 0; i <= limit; i++) {
if (hasPrefix(cur, want) && (notWant < 0 || !hasPrefix(cur, notWant))) { ok = true; break; }
int nx = step(st, cur);
if (nx == NO_STEP || nx == cur) break;
cur = nx;
}
if (!ok) return false;
}
return true;
}
private static final Map<String, Gadget> GADGETS = new HashMap<>();
private static boolean sampleChecked, sampleOk;
private static boolean sampleOk() {
if (!sampleChecked) {
sampleChecked = true;
CtsSystem sys = new CtsSystem(List.of("110", "01"));
CtsConfig init = new CtsConfig("101", 0);
sampleOk = runTrace("SAMPLE", sys, init, Strategy.LO, 4).verdict() == Verdict.VERIFIED
&& runTrace("SAMPLE", sys, init, Strategy.PO, 4).verdict() == Verdict.VERIFIED;
}
return sampleOk;
}
private static boolean coreOk() {
for (String n : List.of("I", "Sink", "B0", "B1", "Pair")) {
if (gadget(n).verdict() != Verdict.VERIFIED) return false;
}
return true;
}
static Gadget gadget(String name) {
Gadget g = GADGETS.get(name);
if (g != null) return g;
int id;
boolean ok;
String note;
int p = app(S, app(S, S)), q = app(app(S, S), app(S, S));
switch (name) {
case "I" -> {
id = I_ID;
ok = true;
for (int x : new int[]{S, p, q}) ok &= loStep(app(I_ID, x)) == app(app(S, x), app(S, x));
note = "I x -> S x (S x); NOT x x";
}
case "Sink" -> {
id = SINK_ID;
ok = isNormal(app(SINK_ID, S)) && isNormal(app(SINK_ID, q));
note = "S S e is normal (inert carrier)";
}
case "B0" -> {
id = B0_ID;
ok = routesBoth(app(app(B0_ID, p), q), p, q, 32);
note = "B0 p q routes p to head under LO & PO";
}
case "B1" -> {
id = B1_ID;
ok = routesBoth(app(app(B1_ID, p), q), q, p, 32);
note = "B1 p q routes q to head under LO & PO";
}
case "Pair" -> {
id = PAIR_ID;
int cell = churchPair(p, q);
ok = routesBoth(app(cell, B0_ID), p, q, 64);
note = "non-erasing Church pair cell projectable via B0/B1";
}
case "Pop" -> {
id = POP_ID;
int cell = churchPair(p, q);
ok = routesBoth(app(POP_ID, cell), q, p, 64);
note = "POP pair(a, b) routes b to head";
}
case "Append" -> {
id = APPEND_ID;
ok = coreOk() && sampleOk();
note = "non-erasing Scott-list concatenation";
}
case "StepCTS" -> {
id = STEP_ID;
ok = coreOk() && sampleOk();
note = "single-cycle CTS transition";
}
default -> throw new IllegalArgumentException(name);
}
g = new Gadget(name, id, ok ? Verdict.VERIFIED : Verdict.FAILED, note);
GADGETS.put(name, g);
return g;
}
private static int bitsList(String s) {
int r = NIL_LIST;
for (int i = s.length() - 1; i >= 0; i--) {
r = consList(s.charAt(i) == '1' ? B1_ID : B0_ID, r);
}
return r;
}
static int encode(CtsSystem sys, CtsConfig cfg) {
if (!coreOk()) throw new IllegalStateException("core gadgets not verified");
int rules = NIL_LIST;
int n = sys.rules().size();
for (int i = n - 1; i >= 0; i--) {
rules = consList(bitsList(sys.rules().get((cfg.rulePos() + i) % n)), rules);
}
int state = churchPair(bitsList(cfg.data()), rules);
int tag = cfg.data().isEmpty() ? TAGH : cfg.data().charAt(0) == '0' ? TAG0 : TAG1;
return wrap(tag, state);
}
static final long MAX_STEPS_PER_CYCLE = 2000L;
enum CycleStatus { PASS, FAIL, STEP_LIMIT }
record CycleResult(int index, int startId, int endId, long steps, Obs expected, Obs observed,
boolean endIsNormal, CycleStatus status) {}
record TraceResult(String sample, Strategy strategy, Obs initExpected, Obs initObserved,
List cycles, Verdict verdict) {}
static CycleResult runCycle(Strategy s, int index, int startId, Obs expected) {
int cur = startId;
long j = 0;
Obs got = Obs.NONE;
boolean stuck = false;
while (got == Obs.NONE && j < MAX_STEPS_PER_CYCLE) {
int nx = step(s, cur);
if (nx == NO_STEP || nx == cur) { stuck = true; break; }
cur = nx;
j++;
if (nodeCount() > 1_000_000 || leafCount(cur).bitLength() > 4000) break;
got = observe(cur);
}
CycleStatus st = got != Obs.NONE && got == expected ? CycleStatus.PASS
: (got == Obs.NONE && !stuck) ? CycleStatus.STEP_LIMIT : CycleStatus.FAIL;
return new CycleResult(index, startId, cur, j, expected, got, isNormal(cur), st);
}
static TraceResult runTrace(String sample, CtsSystem sys, CtsConfig init, Strategy s, int maxCycles) {
List cycles = new ArrayList<>();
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
}
static boolean engineSelfTest() {
try {
return loStep(parse("S @@ S")) == NO_STEP
&& loStep(parse("S @@ S @@ S @@ S")) == parse("S @@ S @@ (S @@ S)")
&& poStep(parse("S @@ S @@ S @@ S @@ S")) == parse("S @@ S @@ (S @@ S) @@ S")
&& loStep(parse("S @@ S @@ S @@ S @@ S")) == parse("S @@ S @@ (S @@ S) @@ S")
&& toLean(parse(" ((S) @@ (S @@ S)) ")).equals("S @@ (S @@ S)")
&& poStep(parse("S @@ (S @@ S @@ S @@ S @@ S)")) == parse("S @@ (S @@ S @@ (S @@ S) @@ S)")
&& poStep(parse("S @@ (S @@ S @@ S @@ S) @@ (S @@ S @@ S @@ S)"))
== parse("S @@ (S @@ S @@ (S @@ S)) @@ (S @@ S @@ (S @@ S))");
} catch (RuntimeException ex) {
return false;
}
}
private static final String[] SAMPLE_NAMES = {"SAMPLE", "HALT"};
private static final TraceResult[] TRACES = new TraceResult[4];
private static TraceResult trace(int k) {
if (TRACES[k] == null) {
boolean sample = k < 2;
CtsSystem sys = new CtsSystem(sample ? List.of("110", "01") : List.of("0", ""));
CtsConfig init = new CtsConfig(sample ? "101" : "10", 0);
TRACES[k] = runTrace(SAMPLE_NAMES[k / 2], sys, init, Strategy.values()[k % 2], sample ? 4 : 3);
}
return TRACES[k];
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
private static String struct(int n) { return lref(lefts[n]) + " @@ " + ref(rights[n]); }
static String leanExport() {
StringBuilder sb = new StringBuilder();
sb.append("import SCombinator.Core\nnamespace SCombinator.Simulation\nopen SCombinator STerm\n");
AUX.clear();
TreeSet nodes = new TreeSet<>();
ArrayDeque st = new ArrayDeque<>();
for (String n : GADGET_NAMES) {
int id = gadget(n).nodeId();
if (id != NO_STEP) st.push(id);
}
HashSet seen = new HashSet<>();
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
String[] names = {"sampleLOSteps", "samplePOSteps", "haltLOSteps", "haltPOSteps"};
for (int i = 0; i < 4; i++) {
TraceResult t = trace(i);
if (t.verdict() != Verdict.VERIFIED) continue;
List xs = new ArrayList<>();
for (CycleResult c : t.cycles()) xs.add(Long.toString(c.steps()));
sb.append("def ").append(names[i]).append(" : List Nat := [").append(String.join(", ", xs)).append("]\n");
}
sb.append("end SCombinator.Simulation");
return sb.toString();
}
public static void main(String[] args) {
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
for (int k = 0; k < 4; k++) {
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
System.out.println("LEAN-BEGIN");
System.out.println(leanExport());
System.out.println("LEAN-END");
Verdict result = all ? Verdict.VERIFIED : anyFailed ? Verdict.FAILED : Verdict.NOT_CONSTRUCTED;
System.out.println("RESULT " + result);
System.exit(result == Verdict.VERIFIED ? 0 : result == Verdict.FAILED ? 1 : 2);
}
}