package cts;

import static org.junit.jupiter.api.Assertions.*;
import java.util.ArrayList;
import java.util.List;
import org.junit.jupiter.api.Test;

class CtsEngineHitsAtTest {
  static final Node S = CtsEngine.S;

  static Node runUntilHead(Node t, Node head, int max) {
    for (int i = 0; i <= max; i++) {
      if (CtsEngine.hasPrefix(t, head)) return t;
      Node nx = CtsEngine.lo(t);
      if (nx == null) return null;
      t = nx;
    }
    return null;
  }
  static List<Node> args(Node t) {
    ArrayList<Node> a = new ArrayList<>();
    while (t.l != null) { a.add(0, t.r); t = t.l; }
    return a;
  }

  @Test void zeroStepsWhenAlreadyHeld() {
    assertEquals(0, CtsEngine.hitsAt(CtsEngine.TAGH, CtsEngine.TAGH, null, 0));
  }
  @Test void neverReachedReturnsMinusOne() {
    assertEquals(-1, CtsEngine.hitsAt(S, CtsEngine.TAG1, null, 10));
  }
  @Test void notWantExcludesMatch() {
    assertEquals(-1, CtsEngine.hitsAt(CtsEngine.TAG1, CtsEngine.TAG1, CtsEngine.TAG1, 5));
  }
  @Test void maxZeroDoesNotStep() {
    Node t = CtsEngine.app(S, S, S, S);
    assertEquals(-1, CtsEngine.hitsAt(t, CtsEngine.app(S, S, CtsEngine.app(S, S)), null, 0));
  }

  @Test void loNormalFormsReturnNull() {
    assertNull(CtsEngine.lo(S));
    assertNull(CtsEngine.lo(CtsEngine.app(S, S)));
    assertNull(CtsEngine.lo(CtsEngine.app(S, S, S)));
  }
  @Test void loSingleStepSSSS() {
    Node r = CtsEngine.lo(CtsEngine.app(S, S, S, S));
    assertSame(CtsEngine.app(S, S, CtsEngine.app(S, S)), r);
  }

  @Test void nilSelectsNilBranchWithoutAbstraction() {
    Node b1 = CtsEngine.app(S, CtsEngine.app(S, S, S));
    Node t = CtsEngine.app(b1, CtsEngine.K_S, CtsEngine.TAGH);
    assertEquals(3, CtsEngine.hitsAt(t, CtsEngine.TAGH, CtsEngine.TAG1, 100));
  }

  @Test void abstractionDeliversRealArgumentFirst() {
    Node a = CtsEngine.sym("a");
    Node f = CtsEngine.abs(a, CtsEngine.app(a, CtsEngine.TAG1));
    Node t = CtsEngine.app(f, CtsEngine.TAG0);
    Node at = runUntilHead(t, CtsEngine.TAG0, 500);
    assertTrue(at == null || args(at).get(0) != CtsEngine.TAG1, "K_S abstraction cannot erase carrier debris");
  }
  @Test void kSIsNotAnErasingK() {
    Node x = CtsEngine.TAG1, y = CtsEngine.TAG0;
    Node at = runUntilHead(CtsEngine.app(CtsEngine.K_S, x, y), x, 500);
    assertNotNull(at);
    assertTrue(args(at).size() >= 2, "documents junk injection: K x y keeps y");
  }

  @Test void appIsHashConsed() {
    assertSame(CtsEngine.app(S, S), CtsEngine.app(S, S));
  }
  @Test void symbolsAreNotInterned() {
    assertNotSame(CtsEngine.sym("h"), CtsEngine.sym("h"));
  }
  @Test void tagsAreDistinctNodes() {
    assertNotSame(CtsEngine.TAG0, CtsEngine.TAG1);
    assertNotSame(CtsEngine.TAG1, CtsEngine.TAGH);
  }
}