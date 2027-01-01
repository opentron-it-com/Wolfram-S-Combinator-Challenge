public class PrintSpine {
  static final class Node {
    final Node l, r; final String name;
    Node(Node l, Node r) { this.l = l; this.r = r; this.name = null; }
    Node(String name) { this.l = null; this.r = null; this.name = name; }
    public String toString() { return name != null ? name : "(" + l + " " + r + ")"; }
  }
  static final Node S = new Node("S"), B0 = a(S, S, S), B1 = a(S, a(S, S, S)), SINK = a(S, S);
  static Node a(Node... xs) { Node t = xs[0]; for (int i = 1; i < xs.length; i++) t = new Node(t, xs[i]); return t; }
  static Node lo(Node n) {
    if (n.l == null) return null;
    if (n.l.l != null && n.l.l.l == S) return a(a(n.l.l.r, n.r), a(n.l.r, n.r));
    Node fl = lo(n.l); if (fl != null) return new Node(fl, n.r);
    Node rl = lo(n.r); return rl == null ? null : new Node(n.l, rl);
  }
  static Node head(Node t) { while (t.l != null) t = t.l; return t; }
  static int hit(Node t, Node want) {
    for (int i = 0; i < 30; i++) {
      if (head(t) == want) return i;
      Node nx = lo(t); if (nx == null) break; t = nx;
    }
    return -1;
  }
  // skip2(f) = S (S (S (S (S f)))) SINK [9 leaves]: skip2(f) j1 j2 p q ->+ f p q!
  static Node skip2(Node f) { return a(S, a(S, a(S, a(S, a(S, f)))), SINK); }
  public static void main(String[] args) {
    Node J1 = new Node("J1"), J2 = new Node("J2"), P = new Node("P"), Q = new Node("Q");
    Node B0_4 = skip2(B0);
    Node B1_4 = skip2(B1);
    System.out.println("skip2(B0) hitP=" + hit(a(B0_4, J1, J2, P, Q), P));
    System.out.println("skip2(B1) hitQ=" + hit(a(B1_4, J1, J2, P, Q), Q));
  }
}
