package cts;

final class Node {
  final Node l, r;
  final int id;
  final String sym;
  private final int leafCount;

  Node(Node l, Node r, int id, String sym) {
    this.l = l;
    this.r = r;
    this.id = id;
    this.sym = sym;
    this.leafCount = (l == null) ? 1 : (l.leafCount + r.leafCount);
  }

  int leaves() {
    return leafCount;
  }

  @Override
  public String toString() {
    if (sym != null) return sym;
    if (l == null) return "S";
    return "(" + l + " " + r + ")";
  }
}
