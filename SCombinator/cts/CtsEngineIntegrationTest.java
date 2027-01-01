package cts;

import static org.junit.jupiter.api.Assertions.*;
import java.util.*;
import java.util.concurrent.*;
import org.junit.jupiter.api.Test;

class CtsEngineIntegrationTest {
  @Test void allGadgetsAndTracesVerified() {
    Report r = CtsEngine.runAll();
    assertEquals(CtsEngine.GADGET_NAMES,
        r.gadgets().stream().map(Gadget::name).toList());
    assertEquals(6, r.traces().size());
    assertTrue(r.engineSelfTest());
    assertEquals(Verdict.VERIFIED, r.overall());
  }

  @Test void formatReportLines() {
    String out = CtsEngine.formatReport(CtsEngine.runAll());
    String[] lines = out.strip().split("\n");
    assertEquals("RESULT VERIFIED", lines[lines.length - 1]);
    long v = Arrays.stream(lines).filter(l -> l.startsWith("-- VERDICT ")).count();
    assertEquals(8, v);
  }

  @Test void unknownGadgetThrows() {
    assertThrows(IllegalArgumentException.class, () -> CtsEngine.gadget("Nope"));
    assertThrows(IllegalArgumentException.class, () -> CtsEngine.gadget(null));
  }

  @Test void haltedStepThrows() {
    assertThrows(IllegalArgumentException.class,
        () -> CtsEngine.ctsStep(CtsEngine.sampleSystem(), new CtsConfig("", 0)));
  }

  @Test void referenceSimulator() {
    CtsConfig c = CtsEngine.ctsStep(CtsEngine.sampleSystem(), CtsEngine.sampleInit());
    assertEquals("01110", c.data());
    assertEquals(1, c.rulePos());
    assertEquals(Obs.BIT1, CtsEngine.expectedObs(CtsEngine.sampleInit()));
    assertEquals(Obs.HALT, CtsEngine.expectedObs(new CtsConfig("", 0)));
  }

  @Test void concurrentRunAllIsConsistent() throws Exception {
    ExecutorService ex = Executors.newFixedThreadPool(4);
    CyclicBarrier go = new CyclicBarrier(4);
    List<Future<Report>> fs = new ArrayList<>();
    for (int i = 0; i < 4; i++)
      fs.add(ex.submit(() -> { go.await(); return CtsEngine.runAll(); }));
    Report first = fs.get(0).get(120, TimeUnit.SECONDS);
    for (Future<Report> f : fs) assertEquals(first, f.get(120, TimeUnit.SECONDS));
    ex.shutdown();
  }
}