/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FiniteInformation.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Relative entropy

* `sum_mul_log_div_nonneg`, `sum_mul_log_div_eq_zero_iff`: Gibbs' inequality for families of
  numbers. The second family may have a smaller sum. All inequalities of the library come from this
  one.
* `relEntropy p q`: the relative entropy, or Kullback–Leibler divergence, `∑ p log (p / q)`.
* `relEntropy_nonneg`, `relEntropy_eq_zero_iff`: Gibbs' inequality for distributions.
* `relEntropy_map_le`: a function of the outcome cannot separate two distributions better than the
  outcome.
* `klDiv_measure`: agreement with Mathlib's `InformationTheory.klDiv`.

In real numbers `log (p / 0) = 0`, so `relEntropy p q` is the usual value only if `p` vanishes where
`q` does. The theorems have this as a hypothesis, and `klDiv_measure` gives the value `∞` in the
other case. Without it the real number `relEntropy p q` has no meaning, and it can be negative.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd edition, Wiley, 2006, chapter
  2
-/

@[expose] public section

namespace FiniteInformation

open Convexity Real

variable {ι Ω A B : Type*}

section Gibbs

/-- One term of Gibbs' inequality. -/
theorem sub_le_mul_log_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y = 0 → x = 0) :
    x - y ≤ x * log (x / y) := by
  obtain rfl | hx := hx.eq_or_lt
  · simpa using hy
  have hy : 0 < y := hy.lt_of_ne fun h0 => hx.ne' (h h0.symm)
  have h1 := log_le_sub_one_of_pos (div_pos hy hx)
  have h2 := mul_le_mul_of_nonneg_left h1 hx.le
  rw [mul_sub, mul_div_cancel₀ _ hx.ne', ← inv_div x y, log_inv] at h2
  linarith

/-- One term of Gibbs' inequality is strict if the two numbers differ. -/
theorem sub_lt_mul_log_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y = 0 → x = 0)
    (hne : x ≠ y) : x - y < x * log (x / y) := by
  obtain rfl | hx := hx.eq_or_lt
  · simpa using hy.lt_of_ne hne
  have hy : 0 < y := hy.lt_of_ne fun h0 => hx.ne' (h h0.symm)
  have h1 := log_lt_sub_one_of_pos (div_pos hy hx) fun h =>
    hne ((div_eq_one_iff_eq hx.ne').mp h).symm
  have h2 := mul_lt_mul_of_pos_left h1 hx
  rw [mul_sub, mul_div_cancel₀ _ hx.ne', ← inv_div x y, log_inv] at h2
  linarith

variable [Fintype ι] {x y : ι → ℝ}

/-- **Gibbs' inequality** for two families of nonnegative numbers, the second with a sum that is not
larger. -/
theorem sum_mul_log_div_nonneg (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ i, y i = 0 → x i = 0) (hs : ∑ i, y i ≤ ∑ i, x i) :
    0 ≤ ∑ i, x i * log (x i / y i) :=
  calc 0 ≤ ∑ i, (x i - y i) := by rw [Finset.sum_sub_distrib]; linarith
    _ ≤ _ := Finset.sum_le_sum fun i _ => sub_le_mul_log_div (hx i) (hy i) (h i)

/-- Equality holds in Gibbs' inequality only for equal families. -/
theorem sum_mul_log_div_eq_zero_iff (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ i, y i = 0 → x i = 0) (hs : ∑ i, y i ≤ ∑ i, x i) :
    ∑ i, x i * log (x i / y i) = 0 ↔ ∀ i, x i = y i := by
  constructor
  · intro h0 i
    by_contra hne
    have : ∑ i, (x i - y i) < ∑ i, x i * log (x i / y i) :=
      Finset.sum_lt_sum (fun i _ => sub_le_mul_log_div (hx i) (hy i) (h i))
        ⟨i, Finset.mem_univ i, sub_lt_mul_log_div (hx i) (hy i) (h i) hne⟩
    rw [Finset.sum_sub_distrib] at this
    linarith
  · intro h
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← h i]
    by_cases h0 : x i = 0 <;> simp [h0]

end Gibbs

section RelEntropy
variable [Fintype A]

/-- The relative entropy of `p` with respect to `q`, in nats. It is the usual one if `p` vanishes
where `q` does. Otherwise the usual value is `∞`, and this real number can even be negative. -/
noncomputable def relEntropy (p q : StdSimplex ℝ A) : ℝ :=
  ∑ a, p.weights a * log (p.weights a / q.weights a)

variable {p q : StdSimplex ℝ A}

/-- A distribution has relative entropy 0 with respect to itself. -/
@[simp]
theorem relEntropy_self (p : StdSimplex ℝ A) : relEntropy p p = 0 :=
  Finset.sum_eq_zero fun a _ => by by_cases h : p.weights a = 0 <;> simp [h]

/-- **Gibbs' inequality**: relative entropy is not negative. -/
theorem relEntropy_nonneg (h : ∀ a, q.weights a = 0 → p.weights a = 0) : 0 ≤ relEntropy p q :=
  sum_mul_log_div_nonneg p.weights_nonneg q.weights_nonneg h (by simp)

/-- Relative entropy is 0 only for equal distributions. -/
theorem relEntropy_eq_zero_iff (h : ∀ a, q.weights a = 0 → p.weights a = 0) :
    relEntropy p q = 0 ↔ p = q := by
  rw [relEntropy, sum_mul_log_div_eq_zero_iff p.weights_nonneg q.weights_nonneg h (by simp),
    ← StdSimplex.weights_inj]
  exact ⟨fun h => Finsupp.ext h, fun h a => by rw [h]⟩

/-- **Data processing** for relative entropy: the laws of a function of the outcome are not further
apart than the distributions of the outcome. -/
theorem relEntropy_map_le [Fintype B] (g : A → B)
    (h : ∀ a, q.weights a = 0 → p.weights a = 0) :
    relEntropy (p.map g) (q.map g) ≤ relEntropy p q := by
  -- `r` has the law of `g` under `p`, and given the value of `g` it is distributed as under `q`
  let r (a : A) : ℝ := q.weights a * (prob p g (g a) / prob q g (g a))
  have hpos {a : A} (ha : p.weights a ≠ 0) :
      0 < p.weights a ∧ 0 < q.weights a ∧ 0 < prob p g (g a) ∧ 0 < prob q g (g a) :=
    have hq : q.weights a ≠ 0 := fun h0 => ha (h a h0)
    ⟨(p.weights_nonneg a).lt_of_ne' ha, (q.weights_nonneg a).lt_of_ne' hq, prob_pos g ha,
      prob_pos g hq⟩
  have hr : ∑ a, r a ≤ ∑ a, p.weights a := by
    rw [← sum_prob_mul q g (fun b => prob p g b / prob q g b), p.total_of_fintype,
      ← sum_prob p g]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : prob q g b = 0
    · simpa [hb] using prob_nonneg p g b
    · rw [mul_div_cancel₀ _ hb]
  have key := sum_mul_log_div_nonneg p.weights_nonneg
    (fun a => mul_nonneg (q.weights_nonneg a) (div_nonneg (prob_nonneg ..) (prob_nonneg ..)))
    (fun a (ha : r a = 0) => by
      by_contra h0
      obtain ⟨-, h1, h2, h3⟩ := hpos h0
      exact (mul_pos h1 (div_pos h2 h3)).ne' ha) hr
  have : relEntropy (p.map g) (q.map g) =
      ∑ a, p.weights a * log (prob p g (g a) / prob q g (g a)) :=
    sum_prob_mul p g fun b => log (prob p g b / prob q g b)
  rw [this, ← sub_nonneg, relEntropy, ← Finset.sum_sub_distrib]
  refine key.trans_eq (Finset.sum_congr rfl fun a _ => ?_)
  by_cases h0 : p.weights a = 0
  · simp [h0]
  obtain ⟨h1, h2, h3, h4⟩ := hpos h0
  rw [← mul_sub, ← log_div (div_pos h1 h2).ne' (div_pos h3 h4).ne', div_div]

end RelEntropy

section Measure
open MeasureTheory InformationTheory
variable [Fintype A] [MeasurableSpace A]

/-- A distribution as a measure. -/
noncomputable def measure (p : StdSimplex ℝ A) : Measure A :=
  Measure.count.withDensity fun a => ENNReal.ofReal (p.weights a)

variable [MeasurableSingletonClass A] (p q : StdSimplex ℝ A)

omit [Fintype A] in
/-- The measure of a point is its weight. -/
@[simp]
theorem measure_singleton (a : A) : measure p {a} = ENNReal.ofReal (p.weights a) := by
  rw [measure, withDensity_apply _ (measurableSet_singleton a), lintegral_singleton]
  simp

instance : IsProbabilityMeasure (measure p) := by
  refine ⟨?_⟩
  rw [measure, withDensity_apply _ .univ, Measure.restrict_univ, lintegral_count, tsum_fintype,
    ← ENNReal.ofReal_sum_of_nonneg fun a _ => p.weights_nonneg a, p.total_of_fintype,
    ENNReal.ofReal_one]

variable {p q} in
/-- Absolute continuity of the measures means that `p` vanishes where `q` does. -/
theorem measure_absolutelyContinuous_iff :
    measure p ≪ measure q ↔ ∀ a, q.weights a = 0 → p.weights a = 0 := by
  constructor
  · intro h a ha
    have h1 : measure p {a} = 0 := h (by simp [ha])
    rw [measure_singleton, ENNReal.ofReal_eq_zero] at h1
    exact le_antisymm h1 (p.weights_nonneg a)
  · intro h s hs
    rw [← s.biUnion_of_singleton, measure_biUnion_null_iff s.to_countable]
    intro a ha
    have h1 := measure_mono_null (Set.singleton_subset_iff.mpr ha) hs
    rw [measure_singleton, ENNReal.ofReal_eq_zero] at h1
    simp [h a (le_antisymm h1 (q.weights_nonneg a))]

/-- Relative entropy is Mathlib's Kullback–Leibler divergence, which is `∞` if the first
distribution gives weight to a point where the second one does not. -/
theorem klDiv_measure [Decidable (∀ a, q.weights a = 0 → p.weights a = 0)] :
    klDiv (measure p) (measure q) =
      if ∀ a, q.weights a = 0 → p.weights a = 0 then ENNReal.ofReal (relEntropy p q)
      else ⊤ := by
  split_ifs with h
  · have hac := measure_absolutelyContinuous_iff.mpr h
    have hw : measure p =
        (measure q).withDensity fun a => ENNReal.ofReal (p.weights a / q.weights a) := by
      refine Measure.ext_of_singleton fun a => ?_
      rw [measure_singleton, withDensity_apply _ (measurableSet_singleton a), lintegral_singleton,
        measure_singleton, ← ENNReal.ofReal_mul (by simp [div_nonneg])]
      by_cases h0 : q.weights a = 0
      · simp [h0, h a h0]
      · rw [div_mul_cancel₀ _ h0]
    have hrn : ∀ᵐ a ∂measure p, llr (measure p) (measure q) a =
        log (p.weights a / q.weights a) := by
      have h1 : (measure p).rnDeriv (measure q) =ᵐ[measure q]
          fun a => ENNReal.ofReal (p.weights a / q.weights a) := by
        conv_lhs => rw [hw]
        exact Measure.rnDeriv_withDensity _ (measurable_of_finite _)
      filter_upwards [hac.ae_le h1] with a ha
      rw [llr, ha, ENNReal.toReal_ofReal (by simp [div_nonneg])]
    rw [klDiv_of_ac_of_integrable hac .of_finite, integral_congr_ae hrn,
      integral_fintype .of_finite]
    simp [relEntropy, Measure.real]
  · exact klDiv_of_not_ac (mt measure_absolutelyContinuous_iff.mp h)

end Measure

end FiniteInformation
