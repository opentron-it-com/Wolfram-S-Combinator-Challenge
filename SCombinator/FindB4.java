public class FindB4 {
  static final class Node {
    final Node l, r; final String name;
    Node(Node l, Node r) { this.l = l; this.r = r; this.name = null; }
    Node(String name) { this.l = null; this.r = null; this.name = name; }
    public String toString() { return name != null ? name : "(" + l + " " + r + ")"; }
  }
  static final Node S = new Node("S"), B0 = a(S, S, S), B1 = a(S, a(S, S, S));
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
  public static void main(String[] args) {
    Node onNil = new Node("NIL_BR"), onCons = new Node("CONS_BR");
    Node P = new Node("P"), Q = new Node("Q");
    // BIT1 = S (S B1) [6 leaves]: inside CONS, A = BIT1 onNil (S BIT1 onNil), so A @@ Q ->+ Q!
    // BIT0 = S (S (S B1)) [7 leaves]: inside CONS, A = BIT0 onNil (S BIT0 onNil), so A @@ Q @@ P ->+ P!
    Node BIT1 = a(S, a(S, B0));
    Node BIT0 = a(S, a(S, a(S, B0)));
    Node cons0 = a(S, a(S, B1, a(S, BIT0, a(S, BIT0))), a(S, B0, a(S, B0)));
    Node cons1 = a(S, a(S, B1, a(S, BIT1, a(S, BIT1))), a(S, B0, a(S, B0)));
    // Extract A from cons @@ onNil @@ (S (S B0) ...) -> or test A directly:
    Node A0 = a(BIT0, onNil, a(S, BIT0, onNil));
    Node A1 = a(BIT1, onNil, a(S, BIT1, onNil));
    System.out.println("BIT0 A0 Q P hitP=" + hit(a(A0, Q, P), P));
    System.out.println("BIT1 A1 Q P hitQ=" + hit(a(A1, Q, P), Q));
  }
}

