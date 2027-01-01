import java.util.*;

public final class DirectCts {
  static final class Node {
    final Node l, r; final int id;
    Node(Node l, Node r, int id) { this.l = l; this.r = r; this.id = id; }
  }
  static final Map<Long, Node> MEMO = new HashMap<>();
  static final Map<Node, Node> LO_MEMO = new HashMap<>();
  static int nextId = 1;
  static final Node S = new Node(null, null, 0);
  static Node app(Node l, Node r) {
    long k = (((long) l.id) << 32) | (r.id & 0xFFFFFFFFL);
    return MEMO.computeIfAbsent(k, _k -> new Node(l, r, nextId++));
  }
  static Node app(Node... xs) { Node t = xs[0]; for (int i = 1; i < xs.length; i++) t = app(t, xs[i]); return t; }
  static Node lo(Node n) {
    if (n == null || n.l == null) return null;
    if (LO_MEMO.containsKey(n)) return LO_MEMO.get(n);
    Node res;
    if (n.l.l != null && n.l.l.l == S) res = app(app(n.l.l.r, n.r), app(n.l.r, n.r));
    else { Node fl = lo(n.l); if (fl != null) res = app(fl, n.r); else { Node rl = lo(n.r); res = rl == null ? null : app(n.l, rl); } }
    LO_MEMO.put(n, res);
    return res;
  }

  static final Node SINK = app(S, S), B0 = app(S, S, S), B1 = app(S, app(S, S, S));
  static final Node TAG0 = app(app(S, app(S, SINK)), app(S, SINK));
  static final Node TAG1 = app(app(S, SINK), app(S, SINK));
  static final Node TAGH = app(app(S, SINK), app(S, app(S, SINK)));

  static Node kJunk(Node c) { return app(app(S, c), app(S, c)); }
  static Node pair(Node a, Node b) { return app(app(S, app(app(S, S), kJunk(b))), kJunk(a)); }

  // `kPure(c)` eats 2 args (j1, j2) and emits `c` at the root spine:
  static Node kPure(Node c) { return app(app(S, app(S, c)), SINK); }

  // `eat2(x)` eats 2 trailing args (j1, j2) and passes the NEXT arg cleanly to `x`:
  //   eat2(x) j1 j2 arg  ->+  (x arg) ...
  static Node eat2(Node x) {
    Node step1 = app(app(S, app(S, x)), SINK);
    Node step2 = app(app(S, app(S, B1)), step1);
    return app(app(S, app(S, B1)), app(app(S, app(S, B1)), step2));
  }

  // Queue node: pair(eat2(headerPair), eat2(tailQueue))
  //   - `fst(p) = p @@ B0` -> eats 2 junk args, leaving `headerPair` ready for its selector!
  //   - `snd(p) = p @@ B1` -> eats 2 junk args, leaving `tailQueue` ready for its selector!
  static Node qpair(Node a, Node b) { return pair(eat2(a), eat2(b)); }
  static Node fst(Node p) { return app(p, B0); }
  static Node snd(Node p) { return app(p, B1); }

  static final Node NIL_Q = qpair(qpair(kPure(TAGH), qpair(kPure(B0), kPure(B0))), SINK);
  static Node cons0(Node tail) { return qpair(qpair(kPure(TAG0), qpair(kPure(B1), kPure(B0))), tail); }
  static Node cons1(Node tail) { return qpair(qpair(kPure(TAG1), qpair(kPure(B1), kPure(B1))), tail); }

  static Node headTag(Node q)    { return fst(fst(q)); }
  static Node isNonEmpty(Node q) { return fst(snd(fst(q))); }
  static Node tailQ(Node q)      { return snd(q); }

  static boolean hasPrefix(Node t, Node p) {
    while (true) { if (t == p) return true; if (t.l == null) return false; t = t.l; }
  }
  static String obs(Node term, int maxSteps) {
    Node cur = term;
    for (int i = 0; i <= maxSteps; i++) {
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
    Node q = cons1(cons0(cons1(cons0(NIL_Q))));
    System.out.println("1st (expect BIT1): " + obs(headTag(q), 200));
    System.out.println("2nd (expect BIT0): " + obs(headTag(tailQ(q)), 200));
    System.out.println("3rd (expect BIT1): " + obs(headTag(tailQ(tailQ(q))), 200));
    System.out.println("4th (expect BIT0): " + obs(headTag(tailQ(tailQ(tailQ(q)))), 200));
    System.out.println("5th (expect HALT): " + obs(headTag(tailQ(tailQ(tailQ(tailQ(q))))), 200));
  }
}