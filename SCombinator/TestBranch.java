public class TestBranch {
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
  public static void main(String[] args) {
    Node B0 = a(S, S, S), B1 = a(S, a(S, S, S)), SINK = a(S, S);
    Node TAG1 = a(S, a(S, SINK)), TAGH = a(S, TAG1);
    // NIL = B0; CONS(b, rest) = S (S B1 (S S b)) (S S rest) -> wait: S S x is normal, use kJunk(x) = S x (S x):
    // Let's check: (S (S B1 (S b (S b))) (S rest (S rest))) onNil onCons:
    // Step 1 on onNil: ((S B1 (S b (S b))) onNil) ((S rest (S rest)) onNil)
    //   -> (B1 onNil ((S b (S b)) onNil)) (rest onNil (S rest onNil))
    // Step 2 on onCons: B1 onNil A onCons B -> routes onCons to head with A = b onNil (S b onNil) and B = rest onNil (S rest onNil)!
    Node b = TAG1, rest = TAGH, onNil = TAG1, onCons = TAGH;
    Node NIL = B0;
    Node CONS = a(S, a(S, B1, a(S, b, a(S, b))), a(S, rest, a(S, rest)));
    Node tNil = a(NIL, onNil, onCons);
    Node tCons = a(CONS, onNil, onCons);
    for (int i = 0; i < 20; i++) { Node nx = lo(tNil); if (nx == null) break; tNil = nx; }
    for (int i = 0; i < 20; i++) { Node nx = lo(tCons); if (nx == null) break; tCons = nx; }
    System.out.println("tNil  head=" + tNil.toString().substring(0, Math.min(45, tNil.toString().length())));
    System.out.println("tCons head=" + tCons.toString().substring(0, Math.min(45, tCons.toString().length())));
  }
}
