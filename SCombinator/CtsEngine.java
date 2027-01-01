import java.util.*;

public final class CtsEngine {
  static final class Node {
    final Node l, r; final int id; final String sym;
    Node(Node l, Node r, int id) { this.l = l; this.r = r; this.id = id; this.sym = null; }
    Node(String sym, int id) { this.l = null; this.r = null; this.id = id; this.sym = sym; }
    int leaves() { return l == null ? 1 : l.leaves() + r.leaves(); }
  }
  static final Map<Long, Node> MEMO = new HashMap<>();
  static final Map<Node, Node> LO_MEMO = new HashMap<>();
  static int nextId = 1;
  static final Node S = new Node(null, null, 0);
  static Node sym(String name) { return new Node(name, nextId++); }
  static Node app(Node l, Node r) {
    long k = ((long) l.id << 32) | (r.id & 0xFFFFFFFFL);
    return MEMO.computeIfAbsent(k, _k -> new Node(l, r, nextId++));
  }
  static Node app(Node... xs) { Node t = xs[0]; for (int i = 1; i < xs.length; i++) t = app(t, xs[i]); return t; }
  static Node lo(Node n) {
    if (n.l == null) return null;
    if (LO_MEMO.containsKey(n)) return LO_MEMO.get(n);
    Node res;
    if (n.l.l != null && n.l.l.l == S) res = app(app(n.l.l.r, n.r), app(n.l.r, n.r));
    else { Node fl = lo(n.l); if (fl != null) res = app(fl, n.r); else { Node rl = lo(n.r); res = rl == null ? null : app(n.l, rl); } }
    LO_MEMO.put(n, res);
    return res;
  }

  static final Node SINK = app(S, S);
  static final Node K_S = app(app(S, app(app(S, SINK), SINK)), SINK);
  static final Node I_S = app(app(S, K_S), K_S);
  static final Node B_S = app(app(S, app(K_S, S)), K_S);
  static final Node C_S = app(app(S, app(app(B_S, B_S), S)), app(K_S, K_S));

  static final Node TAG0 = app(S, SINK), TAG1 = app(S, TAG0), TAGH = app(S, TAG1);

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

  static boolean hasPrefix(Node t, Node p) {
    while (true) { if (t == p) return true; if (t.l == null) return false; t = t.l; }
  }
  static int hitsAt(Node t, Node want, Node notWant, int max) {
    for (int i = 0; i <= max; i++) {
      if (hasPrefix(t, want) && (notWant == null || !hasPrefix(t, notWant))) return i;
      Node nx = lo(t); if (nx == null) break; t = nx;
    }
    return -1;
  }

  public static void main(String[] args) {
    Node TRUE = K_S;
    Node B1 = app(S, app(S, S, S)); Node FALSE = B1;
    Node NIL = FALSE;
    Node h = sym("h"), t = sym("t"), c = sym("c"), n = sym("n");
    Node CONS = abs(h, abs(t, abs(c, abs(n, app(app(c, h), app(app(t, c), n))))));
    Node xs = sym("xs"), ys = sym("ys");
    Node APPEND = abs(xs, abs(ys, app(app(xs, CONS), ys)));
    Node HEAD = abs(xs, app(app(xs, TRUE), TAGH));

    Node l1 = app(app(CONS, TAG1), NIL);
    Node l0 = app(app(CONS, TAG0), NIL);
    Node joined = app(app(APPEND, l1), l0);
    System.out.println("SKI APPEND leaves=" + APPEND.leaves());
    System.out.println("NIL head=TAGH step=" + hitsAt(app(HEAD, NIL), TAGH, TAG1, 100));
    System.out.println("[1]++[0] 1st=TAG1 step=" + hitsAt(app(HEAD, joined), TAG1, TAG0, 500));
  }
}

