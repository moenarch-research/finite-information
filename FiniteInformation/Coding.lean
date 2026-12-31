/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FiniteInformation.Entropy
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Coding.KraftMcMillan

/-!
# Entropy as a lower bound for the length of codes

A code gives each outcome a word over a finite alphabet `D`. It is uniquely decodable if a sequence
of outcomes can be read off from the words written one after the other.

* `isUniquelyDecodable_range_iff`: this is Mathlib's `InformationTheory.IsUniquelyDecodable` for the
  set of words, together with injectivity.
* `entropy_le_of_kraft`: entropy is at most `log |D|` times the mean of any lengths that satisfy
  Kraft's inequality.
* `entropy_le_log_mul_length`: the source coding bound for uniquely decodable codes, with
  `entropy_eq_log_mul_length_iff` for equality.
* `sum_shannonLength_le`, `length_shannonLength_lt`: the lengths `⌈-log p⌉` satisfy Kraft's
  inequality and come within one letter of the bound.

## References

* C. E. Shannon, *A mathematical theory of communication*, Bell System Technical Journal 27 (1948)
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd edition, Wiley, 2006, chapter
  5
-/

@[expose] public section

namespace FiniteInformation

open Convexity Real InformationTheory

variable {A D : Type*}

/-- A code is injective with a uniquely decodable set of words iff two sequences of outcomes never
give the same text. -/
theorem isUniquelyDecodable_range_iff {c : A → List D} :
    c.Injective ∧ IsUniquelyDecodable (Set.range c) ↔
      Function.Injective fun l : List A => (l.map c).flatten := by
  constructor
  · rintro ⟨hc, hu⟩ l₁ l₂ h
    exact List.map_injective_iff.mpr hc (hu _ _ (by simp) (by simp) h)
  · refine fun h => ⟨fun a b hab => ?_, fun L₁ L₂ h₁ h₂ hL => ?_⟩
    · have := @h [a] [b] (by simpa using hab)
      simpa using this
    · obtain ⟨l₁, rfl⟩ : L₁ ∈ Set.range (List.map c) := by
        rw [Set.range_list_map]; exact h₁
      obtain ⟨l₂, rfl⟩ : L₂ ∈ Set.range (List.map c) := by
        rw [Set.range_list_map]; exact h₂
      rw [h hL]

variable [Fintype A] {p : StdSimplex ℝ A}

section Kraft
variable {d : ℕ} {l : A → ℕ}

/-- The loss of lengths `l` against entropy, as a sum to which Gibbs' inequality applies. -/
private theorem log_mul_sub_entropy (hd : 0 < d) :
    log d * ∑ a, p.weights a * l a - entropy p =
      ∑ a, p.weights a * log (p.weights a / (1 / d : ℝ) ^ l a) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [entropy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : p.weights a = 0
  · simp [h]
  · rw [log_div h (pow_ne_zero _ (one_div_ne_zero hd)), log_pow, one_div, log_inv, negMulLog]
    ring

/-- Lengths that satisfy Kraft's inequality for an alphabet of `d` letters have a mean of at least
`H / log d`. -/
theorem entropy_le_of_kraft (hd : 0 < d) (h : ∑ a, (1 / d : ℝ) ^ l a ≤ 1) :
    entropy p ≤ log d * ∑ a, p.weights a * l a := by
  have hd' : (0 : ℝ) < 1 / d := by positivity
  rw [← sub_nonneg, log_mul_sub_entropy hd]
  exact sum_mul_log_div_nonneg p.weights_nonneg (fun a => (pow_pos hd' _).le)
    (fun a h => absurd h (pow_pos hd' _).ne') (by simpa using h)

/-- Equality holds iff each length is exactly `-log_d` of the probability. -/
theorem entropy_eq_iff_of_kraft (hd : 0 < d) (h : ∑ a, (1 / d : ℝ) ^ l a ≤ 1) :
    entropy p = log d * ∑ a, p.weights a * l a ↔ ∀ a, p.weights a = (1 / d : ℝ) ^ l a := by
  have hd' : (0 : ℝ) < 1 / d := by positivity
  rw [eq_comm, ← sub_eq_zero, log_mul_sub_entropy hd]
  exact sum_mul_log_div_eq_zero_iff p.weights_nonneg (fun a => (pow_pos hd' _).le)
    (fun a h => absurd h (pow_pos hd' _).ne') (by simpa using h)

end Kraft

section Codes
variable [Fintype D] {c : A → List D}

/-- **Kraft–McMillan inequality** for the lengths of a uniquely decodable code. -/
theorem sum_length_le (hc : c.Injective) (hu : IsUniquelyDecodable (Set.range c)) [Nonempty D] :
    ∑ a, (1 / Fintype.card D : ℝ) ^ (c a).length ≤ 1 := by
  have h := IsUniquelyDecodable.finsetSum_one_div_card_pow_length_le_one
    (S := Finset.univ.map ⟨c, hc⟩) (by simpa using hu)
  simpa using h

omit [Fintype A] [Fintype D] in
/-- Over an empty alphabet there is only the empty word, which cannot be decoded. -/
private theorem nonempty_of_isUniquelyDecodable (p : StdSimplex ℝ A)
    (hu : IsUniquelyDecodable (Set.range c)) : Nonempty D := by
  obtain ⟨a⟩ := p.nonempty
  by_contra h
  rw [not_nonempty_iff] at h
  exact hu.epsilon_notMem ⟨a, Subsingleton.elim _ _⟩

/-- **Source coding bound**: in a uniquely decodable code the mean length of a word is at least the
entropy to base `|D|`, that is, the entropy in nats divided by `log |D|`. `IsUniquelyDecodable` is a
property of the set of words, so it is a separate hypothesis that different outcomes have different
words. -/
theorem entropy_le_log_mul_length (hc : c.Injective) (hu : IsUniquelyDecodable (Set.range c)) :
    entropy p ≤ log (Fintype.card D) * ∑ a, p.weights a * (c a).length :=
  have := nonempty_of_isUniquelyDecodable p hu
  entropy_le_of_kraft Fintype.card_pos (sum_length_le hc hu)

/-- The source coding bound is reached iff every word has length `-log p` to base `|D|`. -/
theorem entropy_eq_log_mul_length_iff (hc : c.Injective)
    (hu : IsUniquelyDecodable (Set.range c)) :
    entropy p = log (Fintype.card D) * ∑ a, p.weights a * (c a).length ↔
      ∀ a, p.weights a = (1 / Fintype.card D : ℝ) ^ (c a).length :=
  have := nonempty_of_isUniquelyDecodable p hu
  entropy_eq_iff_of_kraft Fintype.card_pos (sum_length_le hc hu)

end Codes

section Shannon

/-- Shannon's lengths for an alphabet of `d` letters: `-log_d p`, rounded up. -/
noncomputable def shannonLength (d : ℕ) (p : StdSimplex ℝ A) (a : A) : ℕ :=
  ⌈-logb d (p.weights a)⌉₊

variable {d : ℕ} (hd : 1 < d)
include hd

/-- Shannon's lengths satisfy Kraft's inequality if all outcomes have positive probability. -/
theorem sum_shannonLength_le (h : ∀ a, p.weights a ≠ 0) :
    ∑ a, (1 / d : ℝ) ^ shannonLength d p a ≤ 1 := by
  refine (Finset.sum_le_sum fun a _ => ?_).trans_eq p.total_of_fintype
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hp := (p.weights_nonneg a).lt_of_ne' (h a)
  have h1 : -logb d (p.weights a) ≤ shannonLength d p a := Nat.le_ceil _
  rw [one_div, inv_pow, ← rpow_natCast, ← rpow_neg (by positivity),
    ← le_logb_iff_rpow_le hd1 hp]
  linarith

/-- Shannon's lengths are on average less than one letter longer than the source coding bound. -/
theorem length_shannonLength_lt (p : StdSimplex ℝ A) :
    ∑ a, p.weights a * shannonLength d p a < entropy p / log d + 1 := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hterm (a : A) : p.weights a * shannonLength d p a ≤
      negMulLog (p.weights a) / log d + p.weights a ∧ (p.weights a ≠ 0 →
        p.weights a * shannonLength d p a < negMulLog (p.weights a) / log d + p.weights a) := by
    by_cases h : p.weights a = 0
    · simp [h]
    have hp := (p.weights_nonneg a).lt_of_ne' h
    have h1 : (shannonLength d p a : ℝ) < -logb d (p.weights a) + 1 :=
      Nat.ceil_lt_add_one (neg_nonneg.mpr (logb_nonpos hd1 hp.le (p.weights_apply_le_one a)))
    have h2 := mul_lt_mul_of_pos_left h1 hp
    have h3 : p.weights a * (-logb d (p.weights a) + 1) =
        negMulLog (p.weights a) / log d + p.weights a := by
      rw [negMulLog, logb]
      ring
    rw [h3] at h2
    exact ⟨h2.le, fun _ => h2⟩
  obtain ⟨a, ha⟩ := p.support_weights_nonempty
  calc _ < ∑ a, (negMulLog (p.weights a) / log d + p.weights a) :=
        Finset.sum_lt_sum (fun a _ => (hterm a).1)
          ⟨a, Finset.mem_univ a, (hterm a).2 (Finsupp.mem_support_iff.mp ha)⟩
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_div, p.total_of_fintype, entropy]

end Shannon

end FiniteInformation
