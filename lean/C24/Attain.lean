module

public import C24.Code

/-!
# OQM C24: a measurement that attains the bound

The measurement `best y` works block by block. On the flag `j` it outputs the bits that the flag
reveals and tosses a coin for bit `j`. On the Clifford summand it uses the operators
`(1 + ∑ i, ± gam i / √5) / 32`. On the pair of qubits it uses the same rule for the three Pauli
matrices of the first qubit, with `√3`, and for two of the second qubit, with `√2`. On the unused
summand it guesses.

`best_isPOVM` proves that this is a measurement. `best_error` proves that its error is at most
`1/2 - 1/(4√5)` at every bit of every word. At bit `j` of a word special at `j` the error is
`1/2 - 1/(4√5)`, at the other bits of that word it is `1/4`, and at the bits of the other words it
is `1/2 - 1/(4√3)` or `1/2 - 1/(4√2)`.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace C24

/-- The normalisation of the `i`-th sign on the pair of qubits: `√3` in the group of three bits,
`√2` in the group of two. -/
def scale : Fin 5 → ℝ := ![√3, √3, √3, √2, √2]

/-- The attaining measurement. -/
def best (y : Fin 5 → Bool) : Matrix Ix Ix ℂ :=
  op (fun j => if SpecialAt y j then 1 / 2 else 0) (1 / 32) (fun i => sgn (y i) / √5)
    (1 / 32) (fun i => sgn (y i) / scale i) (1 / 32)

/-- The operators `best y` form a measurement. -/
theorem best_isPOVM : IsPOVM best where
  posSemidef y := by
    refine op_posSemidef (fun j => ?_) (by norm_num) ?_ (by norm_num) ?_ ?_ (by norm_num)
    · split_ifs <;> norm_num
    · simp [div_pow]
    · simp [scale, div_pow]; norm_num
    · simp [scale, div_pow]; norm_num
  sum_eq_one := by
    refine sum_op_eq_one (fun j => ?_) (by simp) (fun k => ?_) (by simp) (fun k => ?_)
      (fun k l hkl => ?_) (by simp)
    · rw [sum_specialAt j fun _ => 1 / 2]
      simp
    · rw [← Finset.sum_div, sum_sgn, zero_div]
    · rw [← Finset.sum_div, sum_sgn, zero_div]
    · simp only [div_mul_div_comm]
      rw [← Finset.sum_div, sum_sgn_mul_sgn, ite_eq_right hkl, zero_div]

/-- The indicator of a wrong bit in terms of signs. -/
theorem wrong_eq (a b : Bool) (r : ℝ) :
    (if a ≠ b then r else 0) = (1 - sgn a * sgn b) / 2 * r := by
  cases a <;> cases b <;> simp

/-- The error at bit `i` of a guess of total weight `1/2` that is uniform except for a bias `r`
towards the right value of bit `j`. -/
theorem sum_wrong (i j : Fin 5) (x : Fin 5 → Bool) (r : ℝ) :
    ∑ y : Fin 5 → Bool, (if y i ≠ x i then (1 + sgn (y j) * sgn (x j) * r) / 64 else 0) =
      1 / 4 - if i = j then r / 4 else 0 := by
  have h : ∀ y : Fin 5 → Bool, (if y i ≠ x i then (1 + sgn (y j) * sgn (x j) * r) / 64 else 0) =
      1 / 128 - sgn (y i) * (sgn (x i) / 128) + sgn (y j) * (sgn (x j) * r / 128) -
        sgn (y i) * sgn (y j) * (sgn (x i) * sgn (x j) * r / 128) := fun y => by
    rw [wrong_eq]; ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, sum_sgn,
    sum_sgn_mul_sgn]
  by_cases hij : i = j
  · subst hij
    simp
    ring
  · simp [hij]
    norm_num

/-- The error at bit `i` for a guess with bias `r` towards each of the first three bits and an
independent guess with bias `t` towards each of the last two. -/
theorem sum_wrong_pair (i : Fin 5) (x : Fin 5 → Bool) (r t : ℝ) :
    ∑ y : Fin 5 → Bool, (if y i ≠ x i then
      (1 + r * (sgn (y 0) * sgn (x 0) + sgn (y 1) * sgn (x 1) + sgn (y 2) * sgn (x 2))) *
        ((1 + t * (sgn (y 3) * sgn (x 3) + sgn (y 4) * sgn (x 4))) / 32) else 0) =
      (1 - (![r, r, r, t, t] : Fin 5 → ℝ) i) / 2 := by
  have hx := fun k => sgn_mul_self (x k)
  let f : Bool → Bool → Bool → ℝ := fun a b c =>
    1 + r * (sgn a * sgn (x 0) + sgn b * sgn (x 1) + sgn c * sgn (x 2))
  let g : Bool → Bool → ℝ := fun d e => (1 + t * (sgn d * sgn (x 3) + sgn e * sgn (x 4))) / 32
  -- Whether bit `i` is wrong depends on one group only: the sum over the other group factors out.
  have first : ∀ u : Bool → Bool → Bool → ℝ, ∑ y : Fin 5 → Bool,
      u (y 0) (y 1) (y 2) * (f (y 0) (y 1) (y 2) * g (y 3) (y 4)) =
        (∑ a, ∑ b, ∑ c, u a b c * f a b c) * (1 / 8) := fun u => by
    have hg : ∑ d, ∑ e, g d e = 1 / 8 := by
      simp only [Fintype.sum_bool, sgn_true, sgn_false, g]; ring
    simp only [← mul_assoc]
    rw [sum_words_mul (fun a b c => u a b c * f a b c) g, hg]
  have last : ∀ u : Bool → Bool → ℝ, ∑ y : Fin 5 → Bool,
      u (y 3) (y 4) * (f (y 0) (y 1) (y 2) * g (y 3) (y 4)) =
        8 * ∑ d, ∑ e, u d e * g d e := fun u => by
    have hf : ∑ a, ∑ b, ∑ c, f a b c = 8 := by
      simp only [Fintype.sum_bool, sgn_true, sgn_false, f]; ring
    simp only [mul_left_comm (u _ _)]
    rw [sum_words_mul f fun d e => u d e * g d e, hf]
  simp only [wrong_eq]
  fin_cases i
  · refine (first fun a _ _ => (1 - sgn a * sgn (x 0)) / 2).trans (?_ : _ = (1 - r) / 2)
    simp only [Fintype.sum_bool, sgn_true, sgn_false, f]
    linear_combination (-r / 2) * hx 0
  · refine (first fun _ b _ => (1 - sgn b * sgn (x 1)) / 2).trans (?_ : _ = (1 - r) / 2)
    simp only [Fintype.sum_bool, sgn_true, sgn_false, f]
    linear_combination (-r / 2) * hx 1
  · refine (first fun _ _ c => (1 - sgn c * sgn (x 2)) / 2).trans (?_ : _ = (1 - r) / 2)
    simp only [Fintype.sum_bool, sgn_true, sgn_false, f]
    linear_combination (-r / 2) * hx 2
  · refine (last fun d _ => (1 - sgn d * sgn (x 3)) / 2).trans (?_ : _ = (1 - t) / 2)
    simp only [Fintype.sum_bool, sgn_true, sgn_false, g]
    linear_combination (-t / 2) * hx 3
  · refine (last fun _ e => (1 - sgn e * sgn (x 4)) / 2).trans (?_ : _ = (1 - t) / 2)
    simp only [Fintype.sum_bool, sgn_true, sgn_false, g]
    linear_combination (-t / 2) * hx 4

/-- For `r ≤ 5` a bias `1 / (2√r)` is at least `1 / (2√5)`. -/
theorem sqrt_bound {r : ℝ} (h0 : 0 < r) (h : r ≤ 5) :
    (1 - 1 / (2 * √r)) / 2 ≤ 1 / 2 - 1 / (4 * √5) := by
  have h1 : √r ≤ √5 := Real.sqrt_le_sqrt h
  have h2 : 0 < √r := Real.sqrt_pos.mpr h0
  have h3 : 1 / (4 * √5) ≤ 1 / (4 * √r) := by gcongr
  have h4 : 1 / (2 * √r) / 2 = 1 / (4 * √r) := by rw [div_div]; ring_nf
  linarith

/-- **Attainment.** The error of `best` is at most `1/2 - 1/(4√5)` at every bit of every word. -/
theorem best_error (x : Fin 5 → Bool) (i : Fin 5) :
    bitError best code x i ≤ 1 / 2 - 1 / (4 * √5) := by
  rcases h : flag x with _ | j
  · have h1 : bitError best code x i = (1 - (![1 / (2 * √3), 1 / (2 * √3), 1 / (2 * √3),
        1 / (2 * √2), 1 / (2 * √2)] : Fin 5 → ℝ) i) / 2 := by
      rw [bitError, ← sum_wrong_pair i x]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [code_of_none h, best, trace_op_mul]
      congr 1
      simp [scale]
      ring
    rw [h1]
    fin_cases i
    · exact sqrt_bound (by norm_num) (by norm_num)
    · exact sqrt_bound (by norm_num) (by norm_num)
    · exact sqrt_bound (by norm_num) (by norm_num)
    · exact sqrt_bound (by norm_num) (by norm_num)
    · exact sqrt_bound (by norm_num) (by norm_num)
  · have h1 : bitError best code x i =
        ∑ y, (if SpecialAt y j then (if y i ≠ x i then 1 / 4 else 0) else 0) +
          ∑ y : Fin 5 → Bool,
            (if y i ≠ x i then (1 + sgn (y j) * sgn (x j) * (1 / √5)) / 64 else 0) := by
      rw [bitError, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [code_of_some h, best, trace_op_mul]
      by_cases h2 : y i = x i
      · simp [h2]
      · simp [h2, Pi.single_apply]
        split_ifs <;> ring
    rw [h1, sum_specialAt j fun y => if y i ≠ x i then 1 / 4 else 0, sum_wrong]
    by_cases hij : i = j
    · subst hij
      have h3 : ∑ s, (if special i s i ≠ x i then (1 / 4 : ℝ) else 0) = 1 / 4 := by
        cases x i <;> simp
      rw [h3, ite_eq_left rfl]
      refine le_of_eq ?_
      rw [div_div, mul_comm]
      ring
    · have h3 : ∀ s, special j s i = x i := fun s => by
        rw [specialAt_special j s i hij, specialAt_of_flag h i hij]
      have h4 : 1 / (4 * √5) ≤ 1 / 4 := by
        have h5 : (1 : ℝ) ≤ √5 := Real.one_le_sqrt.mpr (by norm_num)
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      simp only [h3, ne_eq, not_true_eq_false, ite_false, Finset.sum_const_zero, ite_eq_right hij]
      linarith

end C24
