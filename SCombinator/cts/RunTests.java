package cts;

import java.lang.reflect.*;
import java.util.*;
import org.junit.jupiter.api.Test;

public final class RunTests {
  public static void main(String[] args) throws Exception {
    List<Class<?>> suites = List.of(CtsEngineHitsAtTest.class, CtsEngineIntegrationTest.class);
    int passed = 0, failed = 0;
    for (Class<?> cls : suites) {
      System.out.println("=== " + cls.getSimpleName() + " ===");
      Constructor<?> ctor = cls.getDeclaredConstructor();
      ctor.setAccessible(true);
      for (Method m : cls.getDeclaredMethods()) {
        if (!m.isAnnotationPresent(Test.class)) continue;
        m.setAccessible(true);
        Object instance = ctor.newInstance();
        try {
          m.invoke(instance);
          passed++;
          System.out.println("  [PASS] " + m.getName());
        } catch (InvocationTargetException ite) {
          failed++;
          Throwable cause = ite.getCause();
          System.out.println("  [FAIL] " + m.getName() + " -> " + cause);
        }
      }
    }
    System.out.println("SUMMARY: passed=" + passed + ", failed=" + failed);
    if (failed > 0) System.exit(1);
  }
}