module

public import C24.Blocks
public import C24.DefsMore

/-!
# OQM C24: sums of signs over all words, and the bias as a signed sum

For words of any length `n`:

* `sum_sgn_n`, `sum_sgn_mul_sgn_n`, `sum_sgn_mul_sgn_mul_sgn_n`: over all words `y`, the signs of
  one bit, products of the signs of two bits and of three bits add up to `0`, `2^n δ_ik` and `0`;
* `bias_eq_sum`: for a measurement and a state of trace one, the bias `1 - 2 L_{xi}(Q)` is
  `∑ y, sgn (x i) * sgn (y i) * tr(Q_y ρ_x)`;
* `signedBias_eq`: the signed bias of a two-outcome test is `sgn (x i)` times the expectation of the
  observable `M false - M true`.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace C24

variable {n : ℕ}

/-- A function of a word that changes sign when bit `i` is flipped adds up to zero. -/
theorem sum_eq_zero_of_flip_n (i : Fin n) {F : (Fin n → Bool) → ℝ}
    (hF : ∀ y, F (Function.update y i (!y i)) = -F y) : ∑ y, F y = 0 := by
  have hinv : Function.Involutive fun y : Fin n → Bool => Function.update y i (!y i) := fun y => by
    simp
  have h := Equiv.sum_comp hinv.toPerm F
  simp only [Function.Involutive.coe_toPerm, hF, Finset.sum_neg_distrib] at h
  linarith

/-- The signs of one bit cancel over all words. -/
theorem sum_sgn_n (i : Fin n) : ∑ y : Fin n → Bool, sgn (y i) = 0 :=
  sum_eq_zero_of_flip_n i fun y => by simp

/-- The signs of two bits are uncorrelated over all words, unless the bits are the same. -/
theorem sum_sgn_mul_sgn_n (i k : Fin n) :
    ∑ y : Fin n → Bool, sgn (y i) * sgn (y k) = if i = k then 2 ^ n else 0 := by
  split_ifs with h
  · subst h
    simp
  · refine sum_eq_zero_of_flip_n i fun y => ?_
    rw [Function.update_self, Function.update_of_ne (Ne.symm h), sgn_not, neg_mul]

/-- Products of three signs cancel over all words. -/
theorem sum_sgn_mul_sgn_mul_sgn_n (i k l : Fin n) :
    ∑ y : Fin n → Bool, sgn (y i) * sgn (y k) * sgn (y l) = 0 := by
  by_cases hk : k = i <;> by_cases hl : l = i
  · rw [hk, hl]
    exact sum_eq_zero_of_flip_n i fun y => by simp
  · rw [hk]
    exact sum_eq_zero_of_flip_n l fun y => by
      rw [Function.update_self, Function.update_of_ne (Ne.symm hl), sgn_not]; ring
  · rw [hl]
    exact sum_eq_zero_of_flip_n k fun y => by
      rw [Function.update_self, Function.update_of_ne (Ne.symm hk), sgn_not]; ring
  · exact sum_eq_zero_of_flip_n i fun y => by
      rw [Function.update_self, Function.update_of_ne hk, Function.update_of_ne hl, sgn_not]; ring

/-- The number of words of `n` bits. -/
theorem card_words : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

theorem one_sub_two_mul_ite (a b : Bool) :
    1 - 2 * (if b ≠ a then (1 : ℝ) else 0) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num

/-- The outcome probabilities of a measurement on a state of trace one add up to one. -/
theorem sum_trace_mul {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {Q : ι → Matrix d d ℂ} (hQ : ∑ y, Q y = 1) {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) :
    ∑ y, (Q y * ρ).trace.re = 1 := by
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hQ, Matrix.one_mul, hρ, Complex.one_re]

/-- The bias of a word measurement as a signed sum. -/
theorem bias_eq_sum {d : Type*} [Fintype d] [DecidableEq d]
    {Q ρ : (Fin n → Bool) → Matrix d d ℂ} (hQ : ∑ y, Q y = 1) {x : Fin n → Bool}
    (hρ : (ρ x).trace = 1) (i : Fin n) :
    bias Q ρ x i = ∑ y, sgn (x i) * sgn (y i) * (Q y * ρ x).trace.re := by
  have h1 := sum_trace_mul hQ hρ
  have h2 : bitError Q ρ x i =
      ∑ y, (if y i ≠ x i then (1 : ℝ) else 0) * (Q y * ρ x).trace.re := by
    simp only [bitError, ite_mul, one_mul, zero_mul]
  have h3 : ∀ y, sgn (x i) * sgn (y i) * (Q y * ρ x).trace.re = (Q y * ρ x).trace.re -
      2 * ((if y i ≠ x i then (1 : ℝ) else 0) * (Q y * ρ x).trace.re) := fun y => by
    rw [← one_sub_two_mul_ite (x i) (y i)]
    ring
  rw [bias, h2, Finset.sum_congr rfl fun y _ => h3 y, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]

/-- The signed bias of a two-outcome test on `ρ` is `sgn b` times the expectation of the observable
`M false - M true`. -/
theorem signedBias_eq {d : Type*} [Fintype d] (M : Bool → Matrix d d ℂ) (ρ : Matrix d d ℂ)
    (b : Bool) : (M b * ρ).trace.re - (M (!b) * ρ).trace.re =
      sgn b * ((M false - M true) * ρ).trace.re := by
  cases b <;> simp [Matrix.sub_mul, trace_sub]

end C24
