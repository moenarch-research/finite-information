/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FiniteInformation
import Mathlib.Data.Fintype.Prod
import Mathlib.InformationTheory.Coding.PrefixFree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Distributions given by tables of numbers, and lemmas to compute with them. -/

namespace FiniteInformationTest

open FiniteInformation Convexity Real

/-- The distribution with the given weights. -/
noncomputable def table {A : Type*} [Fintype A] (w : A → ℝ) (h0 : ∀ a, 0 ≤ w a)
    (h1 : ∑ a, w a = 1) : StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg := h0
  total := by simpa [Finsupp.sum_fintype] using h1

@[simp]
theorem weights_table {A : Type*} [Fintype A] (w : A → ℝ) (h0 h1) (a : A) :
    (table w h0 h1).weights a = w a := rfl

theorem negMulLog_half : negMulLog (1 / 2) = 1 / 2 * log 2 := by
  rw [negMulLog, one_div, log_inv]; ring

theorem negMulLog_quarter : negMulLog (1 / 4) = 1 / 2 * log 2 := by
  rw [negMulLog, one_div, log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring

theorem negMulLog_eighth : negMulLog (1 / 8) = 3 / 8 * log 2 := by
  rw [negMulLog, one_div, log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; push_cast; ring

theorem negMulLog_sixteenth : negMulLog (1 / 16) = 1 / 4 * log 2 := by
  rw [negMulLog, one_div, log_inv, show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; push_cast; ring

theorem negMulLog_thirtySecond : negMulLog (1 / 32) = 5 / 32 * log 2 := by
  rw [negMulLog, one_div, log_inv, show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]; push_cast; ring

/-- Two fair coins. -/
noncomputable def coins : StdSimplex ℝ (Bool × Bool) := uniform _

end FiniteInformationTest
