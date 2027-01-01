package org.junit.jupiter.api;

import java.util.Objects;

public final class Assertions {
  @FunctionalInterface
  public interface Executable { void execute() throws Throwable; }

  public static void assertEquals(Object expected, Object actual) {
    if (!Objects.equals(expected, actual)) {
      throw new AssertionError("expected: <" + expected + "> but was: <" + actual + ">");
    }
  }
  public static void assertEquals(long expected, long actual) {
    if (expected != actual) {
      throw new AssertionError("expected: <" + expected + "> but was: <" + actual + ">");
    }
  }
  public static void assertSame(Object expected, Object actual, String msg) { if (expected != actual) throw new AssertionError(msg + " (expected: <" + expected + "> but was: <" + actual + ">)"); } public static void assertSame(Object expected, Object actual) {
    if (expected != actual) {
      throw new AssertionError("expected same: <" + expected + "> but was: <" + actual + ">");
    }
  }
  public static void assertNotSame(Object unexpected, Object actual) {
    if (unexpected == actual) {
      throw new AssertionError("expected not same: <" + actual + ">");
    }
  }
  public static void assertTrue(boolean cond) {
    if (!cond) throw new AssertionError("expected: <true> but was: <false>");
  }
  public static void assertTrue(boolean cond, String msg) {
    if (!cond) throw new AssertionError(msg);
  }
  public static void assertNull(Object actual) {
    if (actual != null) throw new AssertionError("expected: <null> but was: <" + actual + ">");
  }
  public static void assertNotNull(Object actual) {
    if (actual == null) throw new AssertionError("expected: not <null>");
  }
  public static void assertNotNull(Object actual, String msg) {
    if (actual == null) throw new AssertionError(msg);
  }
  public static <T extends Throwable> T assertThrows(Class<T> type, Executable exec) {
    try {
      exec.execute();
    } catch (Throwable t) {
      if (type.isInstance(t)) return type.cast(t);
      throw new AssertionError("unexpected exception type: " + t.getClass().getName(), t);
    }
    throw new AssertionError("expected " + type.getSimpleName() + " to be thrown, but nothing was thrown");
  }
}