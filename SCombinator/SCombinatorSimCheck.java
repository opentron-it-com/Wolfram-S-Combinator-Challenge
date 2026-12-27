import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * Independent audit of SCombinatorSim through its package-private API and stdout format.
 * Single-threaded by design: SCombinatorSim's static state is confined to the main thread.
 *
 * Usage:
 *   javac SCombinatorSim.java SCombinatorSimCheck.java
 *   java -Xss64m SCombinatorSim > sim.out
 *   java -Xss64m SCombinatorSimCheck sim.out <exit> [--require-verified]
 */
public final class SCombinatorSimCheck {
  private SCombinatorSimCheck() {}

  private static final int S = SCombinatorSim.S;
  private static final int NO_STEP = SCombinatorSim.NO_STEP;
  private static final int AUDIT_STEPS = 200;

  private static final String[] SAMPLES = {"SAMPLE", "HALT"};
  private static final String[][] RULES = {{"110", "01"}, {"0", ""}};
  private static final String[][] DATA = {{"101", "01110", "1110", "110110", "1011001"}, {"10", "00", "0", ""}};
  private static final String[][] OBS = {{"BIT1", "BIT0", "BIT1", "BIT1", "BIT1"}, {"BIT1", "BIT0", "BIT0", "HALT"}};
  private static final String[] STEP_DEFS = {"sampleLOSteps", "samplePOSteps", "haltLOSteps", "haltPOSteps"};

  private static final String[][] VECTORS = {
    {"S", null, "S"},
    {"S @@ S", null, "S @@ S"},
    {"S @@ S @@ S", null, "S @@ S @@ S"},
    {"S @@ S @@ (S @@ S @@ S)", null, "S @@ S @@ (S @@ S @@ S)"},
    {"S @@ S @@ S @@ S", "S @@ S @@ (S @@ S)", "S @@ S @@ (S @@ S)"},
    {"S @@ (S @@ S @@ S @@ S) @@ S @@ S",
     "(S @@ S @@ S @@ S) @@ S @@ (S @@ S)", "(S @@ S @@ S @@ S) @@ S @@ (S @@ S)"},
    {"S @@ S @@ S @@ S @@ S", "S @@ S @@ (S @@ S) @@ S", "S @@ S @@ (S @@ S) @@ S"},
    {"S @@ (S @@ S @@ S @@ S)", "S @@ (S @@ S @@ (S @@ S))", "S @@ (S @@ S @@ (S @@ S))"},
    {"S @@ (S @@ S @@ S @@ S) @@ (S @@ S @@ S @@ S)",
     "S @@ (S @@ S @@ (S @@ S)) @@ (S @@ S @@ S @@ S)", "S @@ (S @@ S @@ (S @@ S)) @@ (S @@ S @@ (S @@ S))"},
  };

  private static final Pattern DEF = Pattern.compile("^def ([A-Za-z_][A-Za-z0-9_]*) : STerm := (.*)$");
  private static final Pattern TOKEN = Pattern.compile("(@@|\\(|\\)|[A-Za-z_][A-Za-z0-9_]*)");
  private static final Pattern FORBIDDEN = Pattern.compile("\\b(sorry|axiom|native_decide|partial|unsafe|opaque)\\b");

  private static final SCombinatorSim.TraceResult[] TRACES = new SCombinatorSim.TraceResult[4];
  private static final List<List<Long>> COUNTS = new ArrayList<>();
  private static final Map<Integer, BigInteger> LEAVES = new HashMap<>();
  private static int passed, failed, skipped;

  private static void check(String id, boolean ok, String detail) {
    if (ok) { passed++; return; }
    failed++;
    System.out.println("CHECK id=" + id + " status=FAIL detail=" + detail);
  }

  private static void auditLine(String name, String status) {
    System.out.println("AUDIT name=" + name + " status=" + status);
  }

  private static int app(int l, int r) { return SCombinatorSim.app(l, r); }
  private static int p(String lean) { return SCombinatorSim.parse(lean); }

  private static BigInteger leaves(int id) {
    if (!SCombinatorSim.isApp(id)) return BigInteger.ONE;
    BigInteger c = LEAVES.get(id);
    if (c == null) {
      c = leaves(SCombinatorSim.left(id)).add(leaves(SCombinatorSim.right(id)));
      LEAVES.put(id, c);
    }
    return c;
  }

  private static String show(int id) {
    if (id == NO_STEP) return "none";
    return leaves(id).bitLength() <= 7 ? SCombinatorSim.toLean(id) : "#" + id + " (~2^" + leaves(id).bitLength() + " leaves)";
  }

  // â”€â”€ Engine: Lean vectors, hash-consing, DAG cost â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€
  private static void engineChecks() {
    check("engine.constants", S == 0 && NO_STEP == -1 && !SCombinatorSim.isApp(S), "S must be 0 and NO_STEP -1");
    int a = app(S, S);
    int before = SCombinatorSim.nodeCount();
    check("hashcons.sameId", app(S, S) == a && SCombinatorSim.nodeCount() == before, "re-interning allocated a node");
    int c = app(a, S);
    check("hashcons.shape", SCombinatorSim.isApp(c) && SCombinatorSim.left(c) == a && SCombinatorSim.right(c) == S && a < c,
        "left/right/id-order broken");

    for (String[] v : VECTORS) {
      int t = p(v[0]);
      int wantLo = v[1] == null ? NO_STEP : p(v[1]);
      int lo = SCombinatorSim.loStep(t);
      int po = SCombinatorSim.poStep(t);
      check("lo[" + v[0] + "]", lo == wantLo, "got " + show(lo));
      check("po[" + v[0] + "]", po == p(v[2]), "got " + show(po));
      check("step[" + v[0] + "]", SCombinatorSim.step(SCombinatorSim.Strategy.LO, t) == lo
          && SCombinatorSim.step(SCombinatorSim.Strategy.PO, t) == po
          && SCombinatorSim.isNormal(t) == (v[1] == null), "step/isNormal disagree with loStep/poStep");
      check("leafCount[" + v[0] + "]", SCombinatorSim.leafCount(t).equals(leaves(t)), "got " + SCombinatorSim.leafCount(t));
    }
    int five = p("S @@ S @@ S @@ S @@ S");
    int nf = p("S @@ S @@ (S @@ S @@ S)");
    check("lo.twoSteps", SCombinatorSim.loStep(SCombinatorSim.loStep(five)) == nf, "LO^2 wrong");
    check("po.threeSteps", SCombinatorSim.poStep(SCombinatorSim.poStep(SCombinatorSim.poStep(five))) == nf, "PO^3 wrong");

    check("toLean.example", SCombinatorSim.toLean(p("S @@ S @@ (S @@ S)")).equals("S @@ S @@ (S @@ S)"), "not canonical");
    check("toLean.redundantParens", SCombinatorSim.toLean(p(" ( (S) @@ ((S @@ S)) ) ")).equals("S @@ (S @@ S)")
        && SCombinatorSim.toLean(p("(S @@ S) @@ S")).equals("S @@ S @@ S"), "parse/toLean not inverse");

    int i3 = p("S @@ S @@ S");
    for (int x : new int[] {S, a, i3}) {
      check("I.rule", SCombinatorSim.loStep(app(i3, x)) == app(app(S, x), app(S, x)), "I @@ x reduced wrongly for x=" + show(x));
    }
    check("I.notDuplicator", SCombinatorSim.loStep(app(i3, S)) != app(S, S), "I @@ S must not reduce to S @@ S");

    int t = S;
    for (int i = 0; i < 200; i++) t = app(t, t);
    check("dag.leaves", leaves(t).equals(BigInteger.ONE.shiftLeft(200)), "sharing lost");
    int n0 = SCombinatorSim.nodeCount();
    int po = SCombinatorSim.poStep(t);
    int lo = SCombinatorSim.loStep(t);
    int grew = SCombinatorSim.nodeCount() - n0;
    check("dag.cost", lo != NO_STEP && po != t && grew <= 2000, "one step allocated " + grew + " nodes");
    check("dag.leafMonotone", leaves(lo).compareTo(leaves(t)) >= 0 && leaves(po).compareTo(leaves(t)) >= 0, "leaf count decreased");
  }

  // â”€â”€ Observer: AgreeTo vectors and boundedness audit â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€
  private static void agreeChecks() {
    int before = failed;
    int redex = p("S @@ S @@ S @@ S");
    check("observer.K", SCombinatorSim.K >= 0 && SCombinatorSim.K <= 8, "K=" + SCombinatorSim.K);
    check("agree.leaf", SCombinatorSim.agreeTo(5, S, S), "AgreeTo 5 S S");
    check("agree.cut", SCombinatorSim.agreeTo(0, p("S @@ S"), p("S @@ S @@ S")), "AgreeTo.cut");
    check("agree.depth1", SCombinatorSim.agreeTo(1, p("S @@ S @@ S"), redex), "depth 1");
    check("agree.depth2", SCombinatorSim.agreeTo(2, redex, app(redex, S)), "depth 2");
    check("agree.neg.root", !SCombinatorSim.agreeTo(0, S, p("S @@ S")), "S vs app at the root");
    check("agree.neg.depth3", !SCombinatorSim.agreeTo(3, redex, app(redex, S)), "head differs at depth 3");
    checkBounded("agree.probe.redex", redex);
    checkBounded("agree.probe.leaf", S);
    auditLine("agreeBounded", failed == before ? "PASS" : "FAIL");
  }

  private static int mutate(int t, int k, int fill) {
    if (!SCombinatorSim.isApp(t)) return t;
    if (k == 0) return app(fill, fill);
    return app(mutate(SCombinatorSim.left(t), k - 1, fill), mutate(SCombinatorSim.right(t), k - 1, fill));
  }

  private static void checkBounded(String id, int t) {
    for (int fill : new int[] {S, p("S @@ S @@ S @@ S")}) {
      int m = mutate(t, SCombinatorSim.K, fill);
      check(id + ".agree", SCombinatorSim.agreeTo(SCombinatorSim.K, t, m), "agreeTo(K) rejects a depth-K mutant of #" + t);
      check(id + ".bounded", SCombinatorSim.observe(t) == SCombinatorSim.observe(m),
          "observe reads below depth K on #" + t + ": " + SCombinatorSim.observe(t) + " vs " + SCombinatorSim.observe(m));
    }
  }

  // â”€â”€ Oracle â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€
  private static SCombinatorSim.CtsConfig refStep(SCombinatorSim.CtsSystem sys, SCombinatorSim.CtsConfig c) {
    String d = c.data();
    String rest = d.substring(1) + (d.charAt(0) == '1' ? sys.rules().get(c.rulePos()) : "");
    return new SCombinatorSim.CtsConfig(rest, (c.rulePos() + 1) % sys.rules().size());
  }

  private static SCombinatorSim.Obs refObs(String d) {
    if (d.isEmpty()) return SCombinatorSim.Obs.HALT;
    return d.charAt(0) == '0' ? SCombinatorSim.Obs.BIT0 : SCombinatorSim.Obs.BIT1;
  }

  private static void oracleChecks() {
    for (int si = 0; si < 2; si++) {
      SCombinatorSim.CtsSystem sys = new SCombinatorSim.CtsSystem(List.of(RULES[si]));
      SCombinatorSim.CtsConfig cfg = new SCombinatorSim.CtsConfig(DATA[si][0], 0);
      for (int i = 0; i < DATA[si].length; i++) {
        check("oracle." + SAMPLES[si] + "." + i, cfg.data().equals(DATA[si][i])
            && SCombinatorSim.expectedObs(cfg).name().equals(OBS[si][i]) && refObs(cfg.data()).name().equals(OBS[si][i]),
            "boundary " + i + " is " + cfg + ", contract says data=" + DATA[si][i] + " obs=" + OBS[si][i]);
        if (i + 1 < DATA[si].length) cfg = SCombinatorSim.ctsStep(sys, cfg);
      }
    }
  }

  // â”€â”€ Gadgets â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€
  private static void gadgetChecks() {
    check("gadget.names", SCombinatorSim.GADGET_NAMES.equals(List.of("I", "Sink", "B0", "B1", "Pair", "Pop", "Append", "StepCTS")),
        "GADGET_NAMES=" + SCombinatorSim.GADGET_NAMES);
    for (String n : SCombinatorSim.GADGET_NAMES) {
SCombinatorSim.Gadget g = SCombinatorSim.gadget(n);
boolean built = g.nodeId() != NO_STEP;
check("gadget." + n + ".verdict", g.name().equals(n) && built == (g.verdict() != SCombinatorSim.Verdict.NOT_CONSTRUCTED),
"nodeId/verdict mismatch: " + g);
if (!built) { skipped++; continue; }
check("gadget." + n + ".leaves", SCombinatorSim.leafCount(g.nodeId()).equals(leaves(g.nodeId())), "leafCount wrong");
if (leaves(g.nodeId()).bitLength() <= 16) {
check("gadget." + n + ".roundTrip", p(SCombinatorSim.toLean(g.nodeId())) == g.nodeId(), "parse(toLean) != id");
}
if (n.equals("I")) check("gadget.I.def", g.nodeId() == p("S @@ S @@ S"), "I must be S @@ S @@ S, got " + show(g.nodeId()));
}
}
// â”€â”€ Traces: oracle-driven replay â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€
private static List<Long> replay(String id, SCombinatorSim.CtsSystem sys, SCombinatorSim.CtsConfig init,
SCombinatorSim.Strategy st, int maxCycles, SCombinatorSim.TraceResult claimed) {
SCombinatorSim.CtsConfig cfg = init;
int cur = SCombinatorSim.encode(sys, init);
SCombinatorSim.Obs want = refObs(cfg.data());
SCombinatorSim.Obs got = SCombinatorSim.observe(cur);
check(id + ".init", got == want && SCombinatorSim.expectedObs(cfg) == want
&& (claimed == null || (claimed.initExpected() == want && claimed.initObserved() == got)),
"expected " + want + " observed " + got);
if (got != want) return null;
checkBounded(id + ".init", cur);
List<Long> counts = new ArrayList<>();
for (int i = 0; i < maxCycles && !cfg.data().isEmpty(); i++) {
SCombinatorSim.CtsConfig next = refStep(sys, cfg);
check(id + ".oracle" + i, next.equals(SCombinatorSim.ctsStep(sys, cfg)), "ctsStep differs from reference at " + cfg);
cfg = next;
want = refObs(cfg.data());
int start = cur;
long j = 0;
got = SCombinatorSim.Obs.NONE;
while (got == SCombinatorSim.Obs.NONE && j < SCombinatorSim.MAX_STEPS_PER_CYCLE) {
int nx = SCombinatorSim.step(st, cur);
if (nx == NO_STEP || nx == cur) break;
if (j < AUDIT_STEPS) {
check(id + ".leaves", leaves(nx).compareTo(leaves(cur)) >= 0, "leaf count decreased, cycle " + i + " step " + j);
checkBounded(id + ".step", nx);
}
cur = nx;
j++;
got = SCombinatorSim.observe(cur);
}
check(id + ".cycle" + i, got == want, "after " + j + " steps expected " + want + " observed " + got);
if (got != want) return null;
checkBounded(id + ".cycle" + i, cur);
if (claimed != null && i < claimed.cycles().size()) {
SCombinatorSim.CycleResult c = claimed.cycles().get(i);
check(id + ".cycle" + i + ".record", c.startId() == start && c.endId() == cur && c.steps() == j
&& c.expected() == want && c.observed() == got && c.status() == SCombinatorSim.CycleStatus.PASS
&& c.endIsNormal() == SCombinatorSim.isNormal(cur), "runTrace record differs from replay: " + c);
}
counts.add(j);
}
if (claimed != null) {
check(id + ".cycleCount", claimed.cycles().size() == counts.size(),
"runTrace has " + claimed.cycles().size() + " cycles, replay has " + counts.size());
}
return counts;
}
private static void traceChecks() {
boolean allVerified = true;
int k = 0;
for (int si = 0; si < 2; si++) {
SCombinatorSim.CtsSystem sys = new SCombinatorSim.CtsSystem(List.of(RULES[si]));
SCombinatorSim.CtsConfig init = new SCombinatorSim.CtsConfig(DATA[si][0], 0);
for (SCombinatorSim.Strategy st : SCombinatorSim.Strategy.values()) {
String id = SAMPLES[si] + "/" + st;
SCombinatorSim.TraceResult r = SCombinatorSim.runTrace(SAMPLES[si], sys, init, st, DATA[si].length - 1);
TRACES[k++] = r;
List<Long> counts = null;
if (r.verdict() == SCombinatorSim.Verdict.NOT_CONSTRUCTED) {
check(id + ".empty", r.cycles().isEmpty(), "NOT_CONSTRUCTED trace carries cycle records");
skipped++;
auditLine(id, "SKIP");
} else if (r.verdict() == SCombinatorSim.Verdict.VERIFIED) {
counts = replay(id, sys, init, st, DATA[si].length - 1, r);
check(id + ".replay", counts != null, "VERIFIED was reported but the independent replay failed");
auditLine(id, counts != null ? "PASS" : "FAIL");
} else {
check(id + ".verdict", false, "trace verdict is FAILED");
auditLine(id, "FAIL");
}
allVerified &= r.verdict() == SCombinatorSim.Verdict.VERIFIED;
COUNTS.add(counts);
}
}
String[][] extraRules = {{"1", "0", "11"}, {"", "1"}};
String[] extraData = {"11", "111"};
for (int e = 0; e < extraRules.length; e++) {
if (!allVerified) {
skipped++;
auditLine("EXTRA" + e, "SKIP");
continue;
}
boolean extraOk = true;
for (SCombinatorSim.Strategy st : SCombinatorSim.Strategy.values()) {
String id = "EXTRA" + e + "/" + st;
List<Long> c = replay(id, new SCombinatorSim.CtsSystem(List.of(extraRules[e])),
new SCombinatorSim.CtsConfig(extraData[e], 0), st, 4, null);
check(id + ".replay", c != null, "construction fails outside the two fixed samples");
extraOk &= c != null;
}
auditLine("EXTRA" + e, extraOk ? "PASS" : "FAIL");
}
}
// â”€â”€ Lean export â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€
private static int eval(String src, Map<String, Integer> env) {
List<String> toks = new ArrayList<>();
Matcher m = TOKEN.matcher(src);
int pos = 0;
while (true) {
while (pos < src.length() && Character.isWhitespace(src.charAt(pos))) pos++;
if (pos == src.length()) break;
m.region(pos, src.length());
if (!m.lookingAt()) throw new IllegalArgumentException("bad token at column " + pos);
toks.add(m.group(1));
pos = m.end();
}
int[] at = {0};
int id = expr(toks, at, env);
if (at[0] != toks.size()) throw new IllegalArgumentException("trailing tokens");
return id;
}
private static int expr(List<String> toks, int[] at, Map<String, Integer> env) {
int acc = atom(toks, at, env);
while (at[0] < toks.size() && toks.get(at[0]).equals("@@")) {
at[0]++;
acc = app(acc, atom(toks, at, env));
}
return acc;
}
private static int atom(List<String> toks, int[] at, Map<String, Integer> env) {
if (at[0] >= toks.size()) throw new IllegalArgumentException("unexpected end of expression");
String tk = toks.get(at[0]++);
if (tk.equals("(")) {
int v = expr(toks, at, env);
if (at[0] >= toks.size() || !toks.get(at[0]++).equals(")")) throw new IllegalArgumentException("missing )");
return v;
}
if (tk.equals("S")) return S;
Integer id = env.get(tk);
if (id == null) throw new IllegalArgumentException("name used before definition: " + tk);
return id;
}
private static void leanChecks() {
int before = failed;
List<String> lines = new ArrayList<>();
for (String l : SCombinatorSim.leanExport().split("\n")) if (!l.isBlank()) lines.add(l.strip());
check("lean.frame", lines.size() >= 4 && lines.get(0).equals("import SCombinator.Core")
&& lines.get(1).equals("namespace SCombinator.Simulation") && lines.get(2).equals("open SCombinator STerm")
&& lines.get(lines.size() - 1).equals("end SCombinator.Simulation"), "header/footer differ from the contract");
Map<String, Integer> env = new HashMap<>();
List<String> order = new ArrayList<>();
for (String l : lines) {
check("lean.clean", !FORBIDDEN.matcher(l).find(), "forbidden keyword in: " + l);
Matcher m = DEF.matcher(l);
if (!m.matches()) continue;
String name = m.group(1);
String body = m.group(2);
int cut = body.indexOf("--");
if (cut >= 0) body = body.substring(0, cut);
boolean isGadget = SCombinatorSim.GADGET_NAMES.contains(name);
check("lean.def." + name + ".name", (isGadget || name.matches("aux[0-9]+")) && !env.containsKey(name),
"unexpected or duplicate def");
try {
env.put(name, eval(body, env));
if (isGadget) order.add(name);
} catch (IllegalArgumentException e) {
check("lean.def." + name + ".parse", false, e.getMessage());
}
}
List<String> built = new ArrayList<>();
for (String n : SCombinatorSim.GADGET_NAMES) {
SCombinatorSim.Gadget g = SCombinatorSim.gadget(n);
check("lean.verdict." + n, lines.contains("-- VERDICT " + n + " " + g.verdict()), "VERDICT line missing or wrong");
if (g.nodeId() == NO_STEP) {
check("lean.def." + n + ".absent", !env.containsKey(n), "def emitted for an unconstructed gadget");
} else {
built.add(n);
Integer id = env.get(n);
check("lean.def." + n + ".term", id != null && id == g.nodeId(), "exported def is not the engine's term");
}
}
check("lean.order", order.equals(built), "gadget defs " + order + ", expected " + built);
check("lean.observerK", lines.contains("def observerK : Nat := " + SCombinatorSim.K), "observerK missing or wrong");
for (int k = 0; k < 4; k++) {
String prefix = "def " + STEP_DEFS[k] + " : List Nat := [";
String found = null;
for (String l : lines) if (l.startsWith(prefix) && l.endsWith("]")) found = l.substring(prefix.length(), l.length() - 1);
check("lean." + STEP_DEFS[k] + ".presence", (found != null) == (TRACES[k].verdict() == SCombinatorSim.Verdict.VERIFIED),
"step list must be emitted iff the trace is VERIFIED");
if (found == null || COUNTS.get(k) == null) continue;
List<Long> got = new ArrayList<>();
try {
for (String n : found.split(",")) if (!n.isBlank()) got.add(Long.parseLong(n.strip()));
} catch (NumberFormatException e) {
got = null;
}
check("lean." + STEP_DEFS[k] + ".values", COUNTS.get(k).equals(got), "exported [" + found + "], replayed " + COUNTS.get(k));
}
auditLine("leanExport", failed == before ? "PASS" : "FAIL");
}
// â”€â”€ Stdout format â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€
private static SCombinatorSim.Verdict overall(boolean self) {
boolean all = self;
boolean anyFailed = !self;
for (String n : SCombinatorSim.GADGET_NAMES) {
SCombinatorSim.Verdict v = SCombinatorSim.gadget(n).verdict();
all &= v == SCombinatorSim.Verdict.VERIFIED;
anyFailed |= v == SCombinatorSim.Verdict.FAILED;
}
for (SCombinatorSim.TraceResult r : TRACES) {
all &= r.verdict() == SCombinatorSim.Verdict.VERIFIED;
anyFailed |= r.verdict() == SCombinatorSim.Verdict.FAILED;
}
if (all) return SCombinatorSim.Verdict.VERIFIED;
return anyFailed ? SCombinatorSim.Verdict.FAILED : SCombinatorSim.Verdict.NOT_CONSTRUCTED;
}
private static void stdoutChecks(List<String> out, boolean self, SCombinatorSim.Verdict result) {
check("stdout.resultPresent", !out.isEmpty() && out.get(out.size() - 1).startsWith("RESULT "),
"missing terminal RESULT line (possible crash or truncation)");
List<String> want = new ArrayList<>();
want.add("ENGINE selftest=" + (self ? "PASS" : "FAIL"));
for (String n : SCombinatorSim.GADGET_NAMES) {
SCombinatorSim.Gadget g = SCombinatorSim.gadget(n);
String leavesField = g.nodeId() == NO_STEP ? "-" : SCombinatorSim.leafCount(g.nodeId()).toString();
want.add("GADGET name=" + n + " verdict=" + g.verdict() + " leaves=" + leavesField + " note=");
}
int gadgetEnd = want.size();
for (int k = 0; k < 4; k++) {
SCombinatorSim.TraceResult r = TRACES[k];
String tag = "sample=" + SAMPLES[k / 2] + " strategy=" + SCombinatorSim.Strategy.values()[k % 2];
if (r.verdict() != SCombinatorSim.Verdict.NOT_CONSTRUCTED) {
want.add("INIT " + tag + " expected=" + r.initExpected() + " observed=" + r.initObserved());
for (SCombinatorSim.CycleResult c : r.cycles()) {
want.add("CYCLE " + tag + " index=" + c.index() + " expected=" + c.expected() + " observed=" + c.observed()
+ " steps=" + c.steps() + " normal=" + c.endIsNormal() + " status=" + c.status());
}
}
want.add("TRACE " + tag + " verdict=" + r.verdict());
}
want.add("LEAN-BEGIN");
want.addAll(SCombinatorSim.leanExport().lines().toList());
want.add("LEAN-END");
want.add("RESULT " + result);
check("stdout.lineCount", out.size() == want.size(), "got " + out.size() + " lines, expected " + want.size());
for (int i = 0; i < Math.min(out.size(), want.size()); i++) {
boolean prefixOnly = i >= 1 && i < gadgetEnd;
boolean ok = prefixOnly ? out.get(i).startsWith(want.get(i)) : out.get(i).equals(want.get(i));
check("stdout.line" + (i + 1), ok, "got <" + out.get(i) + "> expected <" + want.get(i) + (prefixOnly ? "...>" : ">"));
}
}
public static void main(String[] args) throws Exception {
boolean requireVerified = false;
for (String arg : args) {
if ("--require-verified".equals(arg)) requireVerified = true;
}
boolean self = SCombinatorSim.engineSelfTest();
check("engine.selfTest", self, "backend self-test reports FAIL");
engineChecks();
agreeChecks();
oracleChecks();
gadgetChecks();
traceChecks();
leanChecks();
SCombinatorSim.Verdict result = overall(self);
int exit = result == SCombinatorSim.Verdict.VERIFIED ? 0 : result == SCombinatorSim.Verdict.FAILED ? 1 : 2;
if (args.length >= 1 && !args[0].startsWith("--")) {
stdoutChecks(Files.readAllLines(Path.of(args[0])), self, result);
}
if (args.length >= 2 && !args[1].startsWith("--")) {
check("stdout.exitCode", Integer.parseInt(args[1]) == exit, "got " + args[1] + " expected " + exit);
}
if (requireVerified && result != SCombinatorSim.Verdict.VERIFIED) {
check("strict.requireVerified", false, "expected VERIFIED, got " + result);
}
System.out.println("CHECK-SUMMARY passed=" + passed + " failed=" + failed + " skipped=" + skipped
+ " expectedResult=" + result + " expectedExit=" + exit);
System.exit(failed == 0 ? 0 : 1);
}
}
