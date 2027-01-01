public class TestCTS {
  static record Node(Node l, Node r) {
    public String toString() { return l == null ? "S" : "(" + l + " " + r + ")"; }
  }
  static final Node S = new Node(null, null);
  static Node a(Node... xs) { Node t = xs[0]; for (int i = 1; i < xs.length; i++) t = new Node(t, xs[i]); return t; }
  static Node lo(Node n) {
    if (n.l == null) return null;
    if (n.l.l != null && n.l.l.l == S) return a(a(n.l.l.r, n.r), a(n.l.r, n.r));
    Node fl = lo(n.l); if (fl != null) return new Node(fl, n.r);
    Node rl = lo(n.r); return rl == null ? null : new Node(n.l, rl);
  }
  static boolean hasPrefix(Node t, Node p) {
    while (true) { if (t.equals(p)) return true; if (t.l == null) return false; t = t.l; }
  }
  static int hitsAt(Node t, Node want, int max) {
    for (int i = 0; i <= max; i++) {
      if (hasPrefix(t, want)) return i;
      Node nx = lo(t); if (nx == null) break; t = nx;
    }
    return -1;
  }
  public static void main(String[] args) {
    Node B0 = a(S, S, S), B1 = a(S, a(S, S, S)), SINK = a(S, S);
    // kPure(c) = S (S c) SINK  ==>  kPure(c) j ->+ c (SINK j) (j (SINK j)) [2 junk args!]
    // Therefore kPure(B0) j1 p q ->+ B0 (SINK j1) (j1 (SINK j1)) p q ->+ (SINK j1) ... (eats j1 in 1 arg!)
    // Wait: why did kPure(B0) feed B0 2 junk args? Because kPure(c) ALWAYS feeds c 2 junk args!
    // So if we put B0_4 inside kPure, it gets 2 junk args from j1 AND 2 junk args from j2 = 4 junk args!
    // Look at S (S (S (S B0)) SINK) SINK vs S (S (S (S (S B0)) SINK)) SINK:
    Node B0_4 = a(S, a(S, a(S, a(S, B0))), SINK);
    Node B1_4 = a(S, a(S, a(S, a(S, B1))), SINK);
    Node TAG0 = a(S, SINK), TAG1 = a(S, TAG0), TAGH = a(S, TAG1);
    Node ys = a(S, a(S, B1_4, a(S, TAGH, a(S, TAGH))), a(S, B0_4, a(S, B0_4)));
    System.out.println("NIL ++ ys hits ys at step: " + hitsAt(a(B0_4, SINK, SINK, ys, TAG1), ys, 50));
    System.out.println("B1_4 hits TAG1 at step:    " + hitsAt(a(B1_4, SINK, SINK, ys, TAG1), TAG1, 50));
  }
}

