import java.util.*;

public final class SkiInS {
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

  // Verified pure-S primitives:
  static final Node SINK = app(S, S);
  static final Node B0 = app(S, S, S);           // B0 a b ->+ a
  static final Node B1 = app(S, app(S, S, S));   // B1 a b ->+ b
  static final Node TAG0 = app(app(S, app(S, SINK)), app(S, SINK));
  static final Node TAG1 = app(app(S, SINK), app(S, SINK));
  static final Node TAGH = app(app(S, SINK), app(S, app(S, SINK)));

  static Node kJunk(Node c) { return app(app(S, c), app(S, c)); }
  static Node pair(Node a, Node b) { return app(app(S, app(app(S, S), kJunk(b))), kJunk(a)); }
  static Node kPure(Node c) { return app(app(S, app(S, c)), SINK); }
  static Node skip1(Node c) { return app(app(S, app(S, B1)), app(app(S, app(S, c)), SINK)); }

  // Verified invariant pair (Stack K-erasure BIT1@8, Stack 2nd BIT0@25):
  static Node dpair(Node a, Node b) { return pair(kPure(a), skip1(b)); }
  static Node fst(Node p) { return app(p, B0); }
  static Node snd(Node p) { return app(p, B1); }

  // Spine stack operations:
  static final Node EMPTY_STACK = SINK;
  static Node push(Node arg, Node stack) { return dpair(arg, stack); }
  static Node top(Node stack)  { return fst(stack); }
  static Node pop(Node stack)  { return snd(stack); }

  // {S, K, I, App, Tag} AST encoded purely in S:
  //   astNode = dpair(dpair(selIsAppOrTag, selSub), payload)
  //     - I_AST:        selIsAppOrTag=B0, selSub=B0 (1 arg: eval(top(st), pop(st)))
  //     - K_AST:        selIsAppOrTag=B0, selSub=B1 (2 args: eval(top(st), pop(pop(st))))
  //     - S_AST:        selIsAppOrTag=B1, payload=B0 (3 args: eval(x, push(appAst(y,z), push(z, pop3))))
  //     - APP_AST(f,a): selIsAppOrTag=B1, payload=dpair(B1, dpair(f, a)) (eval(f, push(a, st)))
  //     - TAG_AST(tag): selIsAppOrTag=B0, selSub=TAG (emits `tag` directly!)
  static final Node I_AST = dpair(dpair(B0, dpair(B0, B0)), SINK);
  static final Node K_AST = dpair(dpair(B0, dpair(B0, B1)), SINK);
  static final Node S_AST = dpair(dpair(B1, dpair(B0, B0)), SINK);
  static Node appAst(Node f, Node a) { return dpair(dpair(B1, dpair(B1, B0)), dpair(f, a)); }
  static Node tagAst(Node tag) { return dpair(dpair(B0, dpair(B1, tag)), SINK); }

  // Raw {S, K_S, I_S, B_S, C_S} compiler ONLY for the single fixed 15-line EVAL_SKI loop:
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

  // Single fixed Krivine {S, K, I} evaluator in pure S (`EVAL_SKI`):
  static final Node EVAL_SKI;
  static {
    Node self = sym("self"), term = sym("term"), st = sym("st");
    // Individual branch handlers (each compiled ONCE, zero duplication!):
    Node fnI   = abs(self, abs(term, abs(st, app(self, self, top(st), pop(st)))));
    Node fnK   = abs(self, abs(term, abs(st, app(self, self, top(st), pop(pop(st))))));
    Node fnTag = abs(self, abs(term, abs(st, snd(snd(fst(term))))));
    Node fnApp = abs(self, abs(term, abs(st, app(self, self, fst(snd(term)), push(snd(snd(term)), st)))));
    Node fnS   = abs(self, abs(term, abs(st,
        app(self, self, top(st),
            push(appAst(top(pop(st)), top(pop(pop(st)))), push(top(pop(pop(st))), pop(pop(pop(st)))))))));

    Node doIK  = app(snd(snd(fst(term))), fnI, fnK);
    Node leftH = app(fst(snd(fst(term))), doIK, fnTag);
    Node rightH= app(fst(snd(fst(term))), fnS, fnApp);
    Node handler = app(fst(fst(term)), leftH, rightH);

    Node body = abs(self, abs(term, abs(st, app(handler, self, term, st))));
    EVAL_SKI = app(body, body);
  }

  // Standard {S, K, I} AST builder (true erasing K_AST!):
  static Node skiAbs(Node v, Node b) {
    if (b == v) return I_AST;
    if (!has(v, b)) return appAst(K_AST, b);
    return appAst(appAst(S_AST, skiAbs(v, b.l)), skiAbs(v, b.r));
  }

  static boolean hasPrefix(Node t, Node p) {
    while (true) { if (t == p) return true; if (t.l == null) return false; t = t.l; }
  }
  static String runObs(Node cur, int max) {
    int base = nextId;
    for (int i = 0; i <= max; i++) {
      if (nextId - base > 300_000) return "NODE_LIMIT(step=" + i + ")";
      if (hasPrefix(cur, TAGH)) return "HALT(step=" + i + ")";
      if (hasPrefix(cur, TAG1)) return "BIT1(step=" + i + ")";
      if (hasPrefix(cur, TAG0)) return "BIT0(step=" + i + ")";
      Node nx = lo(cur);
      if (nx == null) return "NORMAL_NONE(step=" + i + ")";
      cur = nx;
    }
    return "STEP_LIMIT";
  }

  public static void main(String[] args) {
    System.out.println("EVAL_SKI leaves=" + EVAL_SKI.leaves());

    // 1. Test true erasing K_AST: K TAG1 TAG0 -> TAG1
    Node kExpr = appAst(appAst(K_AST, tagAst(TAG1)), tagAst(TAG0));
    System.out.println("EVAL(K TAG1 TAG0)   -> " + runObs(app(EVAL_SKI, kExpr, EMPTY_STACK), 2000));

    // 2. Test S_AST: S K K TAG0 -> TAG0
    Node skkExpr = appAst(appAst(appAst(S_AST, K_AST), K_AST), tagAst(TAG0));
    System.out.println("EVAL(S K K TAG0)    -> " + runObs(app(EVAL_SKI, skkExpr, EMPTY_STACK), 2000));

    // 3. Test {S, K, I} Church list APPEND [TAG1] ++ [TAG0] -> 1st BIT1, 2nd BIT0
    Node x = sym("x"), y = sym("y"), h = sym("h"), t = sym("t"), c = sym("c"), n = sym("n");
    Node TRUE_SKI  = skiAbs(x, skiAbs(y, x));
    Node FALSE_SKI = skiAbs(x, skiAbs(y, y));
    Node NIL_SKI   = FALSE_SKI;
    Node CONS_SKI  = skiAbs(h, skiAbs(t, skiAbs(c, skiAbs(n, appAst(appAst(c, h), appAst(appAst(t, c), n))))));
    Node xs = sym("xs"), ys = sym("ys");
    Node APPEND_SKI = skiAbs(xs, skiAbs(ys, appAst(appAst(xs, CONS_SKI), ys)));

    Node l1 = appAst(appAst(CONS_SKI, tagAst(TAG1)), NIL_SKI);
    Node l0 = appAst(appAst(CONS_SKI, tagAst(TAG0)), NIL_SKI);
    Node joined = appAst(appAst(APPEND_SKI, l1), l0);
    Node first = appAst(appAst(joined, TRUE_SKI), tagAst(TAGH));
    System.out.println("EVAL([1]++[0] 1st)  -> " + runObs(app(EVAL_SKI, first, EMPTY_STACK), 10000));
  }
}