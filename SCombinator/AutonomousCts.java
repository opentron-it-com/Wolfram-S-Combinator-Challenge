import java.util.*;

public final class AutonomousCts {
  static final class Node {
    final Node l, r; final int id; final String sym;
    Node(Node l, Node r, int id, String sym) { this.l = l; this.r = r; this.id = id; this.sym = sym; }
    int leaves() { return l == null ? 1 : l.leaves() + r.leaves(); }
  }

  static final Map<Long, Node> MEMO = new HashMap<>();
  static final Map<Node, Node> LO_MEMO = new HashMap<>();
  static int nextId = 1;
  static final Node S = new Node(null, null, 0, null);
  static Node sym(String name) { return new Node(null, null, nextId++, name); }
  static Node app(Node l, Node r) {
    long k = (((long) l.id) << 32) | (r.id & 0xFFFFFFFFL);
    return MEMO.computeIfAbsent(k, _k -> new Node(l, r, nextId++, null));
  }
  static Node app(Node... xs) { Node t = xs[0]; for (int i = 1; i < xs.length; i++) t = app(t, xs[i]); return t; }

  static Node lo(Node n) {
    if (n == null || n.l == null) return null;
    if (LO_MEMO.containsKey(n)) return LO_MEMO.get(n);
    Node res;
    if (n.l.l != null && n.l.l.l == S) {
      res = app(app(n.l.l.r, n.r), app(n.l.r, n.r));
    } else {
      Node fl = lo(n.l);
      if (fl != null) res = app(fl, n.r);
      else { Node rl = lo(n.r); res = (rl == null) ? null : app(n.l, rl); }
    }
    LO_MEMO.put(n, res);
    return res;
  }

  // Strict normal-form tags & routers (0 internal redexes)
  static final Node SINK = app(S, S);
  static final Node B0 = app(S, S, S);           // B0 a b ->+ a
  static final Node B1 = app(S, app(S, S, S));   // B1 a b ->+ b
  static final Node TAG0 = app(app(S, app(S, SINK)), app(S, SINK));
  static final Node TAG1 = app(app(S, SINK), app(S, SINK));
  static final Node TAGH = app(S, app(S, SINK)); // Strict normal form (lo(TAGH) == null)!

  static Node kJunk(Node c) { return app(app(S, c), app(S, c)); }
  static Node pair(Node a, Node b) { return app(app(S, app(app(S, S), kJunk(b))), kJunk(a)); }
  static Node kPure(Node c) { return app(app(S, app(S, c)), SINK); }
  static Node skip1(Node c) { return app(app(S, app(S, B1)), app(app(S, app(S, c)), SINK)); }

  static Node box(Node v) { return pair(skip1(v), SINK); }
  static Node unbox(Node b) { return app(b, B0); }

  static final Node K_S = app(app(S, app(app(S, SINK), SINK)), SINK);
  static final Node I_S = app(app(S, K_S), K_S);
  static final Node B_S = app(app(S, app(K_S, S)), K_S);
  static final Node C_S = app(app(S, app(app(B_S, B_S), S)), app(K_S, K_S));

  static boolean has(Node v, Node t) { return t == v || (t.l != null && (has(v, t.l) || has(v, t.r))); }
  static Node abs(Node v, Node b) {
    if (b == v) return I_S;
    if (!has(v, b)) return app(K_S, b);
    if (b.r == v && !has(v, b.l)) return b.l;
    boolean inL = has(v, b.l), inR = has(v, b.r);
    if (!inL && inR) return app(app(B_S, b.l), abs(v, b.r));
    if (inL && !inR) return app(app(C_S, abs(v, b.l)), b.r);
    return app(app(S, abs(v, b.l)), abs(v, b.r));
  }

  static final Node TRUE_B;
  static final Node FALSE_B;
  static final Node NIL_B;
  static final Node CONS_B;
  static final Node APPEND_B;
  static final Node STEP_CTS_B;

  static Node lam(Node v, Node body) { return box(abs(v, body)); }
  static Node ap(Node fnBox, Node argBox) { return app(unbox(fnBox), argBox); }

  static {
    Node x = sym("x"), y = sym("y");
    TRUE_B = lam(x, lam(y, x));
    FALSE_B = lam(x, lam(y, y));
    NIL_B = FALSE_B;

    Node h = sym("h"), t = sym("t"), c = sym("c"), n = sym("n");
    CONS_B = lam(h, lam(t, lam(c, lam(n, ap(ap(c, h), ap(ap(t, c), n))))));

    Node xs = sym("xs"), ys = sym("ys");
    APPEND_B = lam(xs, lam(ys, ap(ap(xs, CONS_B), ys)));

    Node self = sym("self"), data = sym("data"), rules = sym("rules");
    Node bit = sym("bit"), rest = sym("rest"), r = sym("r"), rs = sym("rs");

    Node headRule = ap(ap(rules, lam(r, lam(rs, r))), NIL_B);
    Node rotRules = ap(ap(rules,
        lam(r, lam(rs, ap(ap(APPEND_B, rs), ap(ap(CONS_B, r), NIL_B))))),
        NIL_B);

    Node emitBitTag = ap(ap(bit, TAG1), TAG0);
    Node nextData = ap(ap(bit, ap(ap(APPEND_B, rest), headRule)), rest);

    Node onCons = lam(bit, lam(rest,
        pair(kPure(emitBitTag), ap(ap(ap(self, self), nextData), rotRules))));
    // True normal-form halting branch: discards `self` and `rules`, reducing to strict normal form TAGH!
    Node onNil = pair(TAGH, TAGH);

    Node stepBody = lam(self, lam(data, lam(rules, ap(ap(data, onCons), onNil))));
    STEP_CTS_B = ap(stepBody, stepBody);
  }

  static Node encodeBits(String s) {
    Node q = NIL_B;
    for (int i = s.length() - 1; i >= 0; i--) {
      q = ap(ap(CONS_B, s.charAt(i) == '1' ? TRUE_B : FALSE_B), q);
    }
    return q;
  }

  static Node encodeRules(List<String> rules) {
    Node q = NIL_B;
    for (int i = rules.size() - 1; i >= 0; i--) {
      q = ap(ap(CONS_B, encodeBits(rules.get(i))), q);
    }
    return q;
  }

  static boolean hasPrefix(Node t, Node p) {
    while (true) { if (t == p) return true; if (t.l == null) return false; t = t.l; }
  }

  static String observeCycle(Node term, int maxSteps) {
    Node cur = term;
    int baseId = nextId;
    for (int i = 0; i <= maxSteps; i++) {
      if (nextId - baseId > 300_000) return "NODE_LIMIT(step=" + i + ")";
      if (cur == TAGH || hasPrefix(cur, TAGH)) return "HALT(step=" + i + ", normal=" + (lo(cur) == null) + ")";
      if (hasPrefix(cur, TAG1)) return "BIT1(step=" + i + ")";
      if (hasPrefix(cur, TAG0)) return "BIT0(step=" + i + ")";
      Node nx = lo(cur);
      if (nx == null) return "NORMAL_NONE(step=" + i + ")";
      cur = nx;
    }
    return "STEP_LIMIT";
  }

  public static void main(String[] args) {
    System.out.println("CONS_B=" + CONS_B.leaves() + ", APPEND_B=" + APPEND_B.leaves() + ", STEP_CTS_B=" + STEP_CTS_B.leaves());

    // 1. Verify true erasing TRUE_B / FALSE_B
    System.out.println("TRUE_B  TAG1 TAG0 -> " + observeCycle(ap(ap(TRUE_B, TAG1), TAG0), 100));
    System.out.println("FALSE_B TAG1 TAG0 -> " + observeCycle(ap(ap(FALSE_B, TAG1), TAG0), 100));

    // 2. Verify autonomous HALT ("10", rules ["0", ""]) -> BIT1, BIT0, BIT0, HALT (normal=true)
    Node stateHalt = ap(ap(STEP_CTS_B, encodeBits("10")), encodeRules(List.of("0", "")));
    List<String> haltTrace = new ArrayList<>();
    for (int c = 0; c < 4; c++) {
      haltTrace.add(observeCycle(app(stateHalt, B0), 100_000));
      stateHalt = app(stateHalt, B1); // Pure-S autonomous step: ZERO Java ctsStep calls!
    }
    System.out.println("AUTONOMOUS HALT   (expect BIT1,BIT0,BIT0,HALT): " + haltTrace);

    // 3. Verify autonomous SAMPLE ("101", rules ["110", "01"]) -> BIT1, BIT0, BIT1, BIT1
    Node stateSample = ap(ap(STEP_CTS_B, encodeBits("101")), encodeRules(List.of("110", "01")));
    List<String> sampleTrace = new ArrayList<>();
    for (int c = 0; c < 4; c++) {
      sampleTrace.add(observeCycle(app(stateSample, B0), 100_000));
      stateSample = app(stateSample, B1); // Pure-S autonomous step: ZERO Java ctsStep calls!
    }
    System.out.println("AUTONOMOUS SAMPLE (expect BIT1,BIT0,BIT1,BIT1): " + sampleTrace);
  }
}