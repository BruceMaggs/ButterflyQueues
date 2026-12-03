import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

example (a b : ℝ) (h : a ≤ b) : a + 1 ≤ b + 1 := by
  linarith

#eval 2 + 2
