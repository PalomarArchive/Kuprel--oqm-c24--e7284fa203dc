module

public import C24.Blocks

/-!
# OQM C24: the code and its separate tests

A word is *special* at position `j` when, away from `j`, its only `true` is at the cyclic successor
`j + 1`; there are two such words for each `j`. The state of a word that is special at `j` is an
equal mixture of the flag `|j⟩⟨j|`, which reveals every bit but the `j`-th, and of
`(1 ± gam j) / 4`, which carries the `j`-th bit. The other words are encoded on a pair of qubits.

* `code_density`: every `code x` is a density operator;
* `test_isPOVM`, `test_success`: for each `i` the two-outcome measurement `test i` recovers bit `i`
  of every word with probability exactly `3/4`.
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace C24

/-! ## Special words -/

/-- Away from `j`, the only `true` in the word `x` is at `j + 1` (cyclically). -/
def SpecialAt (x : Fin 5 → Bool) (j : Fin 5) : Prop :=
  ∀ i, i ≠ j → x i = decide (i = j + 1)

instance (x : Fin 5 → Bool) (j : Fin 5) : Decidable (SpecialAt x j) := by
  unfold SpecialAt; infer_instance

/-- The word that is special at `j` and has the bit `s` there. -/
def special (j : Fin 5) (s : Bool) : Fin 5 → Bool :=
  fun i => if i = j then s else decide (i = j + 1)

/-- The position at which a word is special, if there is one. -/
def flag (x : Fin 5 → Bool) : Option (Fin 5) := Fin.find? fun j => decide (SpecialAt x j)

@[simp] theorem special_self (j : Fin 5) (s : Bool) : special j s j = s := ite_eq_left rfl

theorem specialAt_special (j : Fin 5) (s : Bool) : SpecialAt (special j s) j :=
  fun _ hi => ite_eq_right hi

/-- A word that is special at `j` is determined by its bit there. -/
theorem SpecialAt.eq_special {x : Fin 5 → Bool} {j : Fin 5} (h : SpecialAt x j) :
    special j (x j) = x := by
  funext i
  by_cases hi : i = j
  · rw [hi, special_self]
  · rw [h i hi, special, ite_eq_right hi]

/-- The flag of `special j s` is `j`, so the ten special words are distinct. -/
theorem flag_special (j : Fin 5) (s : Bool) : flag (special j s) = some j := by
  revert j s
  decide

/-- A word is special at its flag. -/
theorem specialAt_of_flag {x : Fin 5 → Bool} {j : Fin 5} (h : flag x = some j) : SpecialAt x j := by
  simpa using Fin.eq_true_of_find?_eq_some h

/-- The words that are special at `j` are the two words `special j s`. -/
theorem sum_specialAt (j : Fin 5) (f : (Fin 5 → Bool) → ℝ) :
    ∑ y, (if SpecialAt y j then f y else 0) = ∑ s, f (special j s) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun y => y j) (special j) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp [specialAt_special]
  · intro y hy
    exact (Finset.mem_filter.mp hy).2.eq_special
  · simp
  · intro y hy
    rw [(Finset.mem_filter.mp hy).2.eq_special]

/-! ## The states -/

/-- The counterexample, as a code on the sixteen-dimensional space with basis `Ix`. -/
def code (x : Fin 5 → Bool) : Matrix Ix Ix ℂ :=
  match flag x with
  | some j => op (Pi.single j (1 / 2)) (1 / 8) (Pi.single j (sgn (x j))) 0 0 0
  | none => op 0 0 0 (1 / 4) (fun i => sgn (x i) / 2) 0

theorem code_of_some {x : Fin 5 → Bool} {j : Fin 5} (h : flag x = some j) :
    code x = op (Pi.single j (1 / 2)) (1 / 8) (Pi.single j (sgn (x j))) 0 0 0 := by
  simp only [code, h]

theorem code_of_none {x : Fin 5 → Bool} (h : flag x = none) :
    code x = op 0 0 0 (1 / 4) (fun i => sgn (x i) / 2) 0 := by
  simp only [code, h]

theorem sum_single_sq (j : Fin 5) (r : ℝ) : ∑ i, (Pi.single j r : Fin 5 → ℝ) i ^ 2 = r ^ 2 := by
  simp [Pi.single_apply, ite_pow]

/-- Every state of the code is positive semidefinite and has trace one. -/
theorem code_density (x : Fin 5 → Bool) : (code x).PosSemidef ∧ (code x).trace = 1 := by
  rcases h : flag x with _ | j
  · rw [code_of_none h, trace_op]
    refine ⟨op_posSemidef (fun _ => le_rfl) le_rfl (by simp) (by norm_num) ?_ ?_ le_rfl, ?_⟩
    · simp only [div_pow, sgn_sq]; norm_num
    · simp only [div_pow, sgn_sq]; norm_num
    · simp
  · rw [code_of_some h, trace_op]
    refine ⟨op_posSemidef (fun k => ?_) (by norm_num) ?_ le_rfl (by simp) (by simp) le_rfl, ?_⟩
    · rw [Pi.single_apply]; split_ifs <;> norm_num
    · rw [sum_single_sq, sgn_sq]
    · simp; norm_num

/-! ## Reading one bit -/

/-- What the flag `j` says about bit `i`: the answer `b` for `i ≠ j`, a fair coin for `i = j`. -/
def known (i : Fin 5) (b : Bool) (j : Fin 5) : ℝ :=
  if i = j then 1 / 2 else if b = decide (i = j + 1) then 1 else 0

/-- The measurement that reads bit `i`: use the flag, or measure `gam i`, or measure the `i`-th
Pauli matrix of the pair, or toss a coin. -/
def test (i : Fin 5) (b : Bool) : Matrix Ix Ix ℂ :=
  op (known i b) (1 / 2) (Pi.single i (sgn b)) (1 / 2) (Pi.single i (sgn b)) (1 / 2)

/-- `pair w` written out in products of Pauli matrices. -/
theorem pair_expand (w : Fin 5 → ℝ) :
    pair w = 1 + w 0 • (pauli 0 ⊗ₖ 1) + w 1 • (pauli 1 ⊗ₖ 1) + w 2 • (pauli 2 ⊗ₖ 1) +
      w 3 • (1 ⊗ₖ pauli 0) + w 4 • (1 ⊗ₖ pauli 1) + (w 0 * w 3) • (pauli 0 ⊗ₖ pauli 0) +
      (w 0 * w 4) • (pauli 0 ⊗ₖ pauli 1) + (w 1 * w 3) • (pauli 1 ⊗ₖ pauli 0) +
      (w 1 * w 4) • (pauli 1 ⊗ₖ pauli 1) + (w 2 * w 3) • (pauli 2 ⊗ₖ pauli 0) +
      (w 2 * w 4) • (pauli 2 ⊗ₖ pauli 1) := by
  simp [pair, bloch, Fin.sum_univ_three, add_kronecker, kronecker_add, smul_kronecker,
    kronecker_smul, smul_smul]
  module

/-- A sum of operators `pair w` whose first moments and mixed second moments vanish. -/
theorem sum_pair {Y : Type*} [Fintype Y] {w : Y → Fin 5 → ℝ} (h1 : ∀ i, ∑ y, w y i = 0)
    (h2 : ∀ i j, i ≠ j → ∑ y, w y i * w y j = 0) :
    ∑ y, pair (w y) = (Fintype.card Y : ℝ) • 1 := by
  simp only [pair_expand, Finset.sum_add_distrib, ← Finset.sum_smul, h1,
    h2 0 3 (by decide), h2 0 4 (by decide), h2 1 3 (by decide), h2 1 4 (by decide),
    h2 2 3 (by decide), h2 2 4 (by decide), zero_smul, add_zero, Finset.sum_const,
    Finset.card_univ]
  rw [Nat.cast_smul_eq_nsmul]

/-- When a family of operators `op` adds up to the identity. -/
theorem sum_op_eq_one {Y : Type*} [Fintype Y] {a v w : Y → Fin 5 → ℝ} {b c d : ℝ}
    (ha : ∀ j, ∑ y, a y j = 1) (hb : Fintype.card Y * b = 1) (hv : ∀ i, ∑ y, v y i = 0)
    (hc : Fintype.card Y * c = 1) (hw : ∀ i, ∑ y, w y i = 0)
    (hw2 : ∀ i j, i ≠ j → ∑ y, w y i * w y j = 0) (hd : Fintype.card Y * d = 1) :
    ∑ y, op (a y) b (v y) c (w y) d = 1 := by
  have h1 : ∑ y, diagonal (fun j => (a y j : ℂ)) = (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, one_apply_eq]
      exact_mod_cast ha i
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  simp only [op, sum_fromBlocks, h1, ← Finset.smul_sum, sum_bloch hv, sum_pair hw hw2, smul_smul,
    mul_comm b, mul_comm c, hb, hc, one_smul, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm d, hd, one_smul, fromBlocks_one,
    fromBlocks_one, fromBlocks_one]

/-- The two operators `test i b` form a measurement. -/
theorem test_isPOVM (i : Fin 5) : IsPOVM (test i) where
  posSemidef b := by
    refine op_posSemidef (fun j => ?_) (by norm_num) ?_ (by norm_num) ?_ ?_ (by norm_num)
    · unfold known; split_ifs <;> norm_num
    · rw [sum_single_sq, sgn_sq]
    · fin_cases i <;> simp
    · fin_cases i <;> simp
  sum_eq_one := by
    refine sum_op_eq_one (fun j => ?_) (by simp) (fun k => ?_) (by simp) (fun k => ?_)
      (fun k l hkl => ?_) (by simp)
    · rw [Fintype.sum_bool, known, known]
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left hij]; norm_num
      · rw [ite_eq_right hij, ite_eq_right hij]
        by_cases h : i = j + 1 <;> simp [h]
    · by_cases h : k = i <;> simp [h]
    · by_cases h : k = i <;> simp [h]
    · by_cases h : k = i
      · subst h; simp [hkl.symm]
      · simp [h]

/-- **Separate decoding.** Every bit of every word is read with probability exactly `3/4`. -/
theorem test_success (i : Fin 5) (x : Fin 5 → Bool) :
    (test i (x i) * code x).trace.re = 3 / 4 := by
  rcases h : flag x with _ | j
  · rw [code_of_none h, test, trace_op_mul]
    have hi := fun k => sgn_mul_self (x k)
    fin_cases i <;> simp
    · linear_combination (1 / 4) * hi 0
    · linear_combination (1 / 4) * hi 1
    · linear_combination (1 / 4) * hi 2
    · linear_combination (1 / 4) * hi 3
    · linear_combination (1 / 4) * hi 4
  · rw [code_of_some h, test, trace_op_mul]
    have h1 : ∑ k, known i (x i) k * (Pi.single j (1 / 2) : Fin 5 → ℝ) k = known i (x i) j / 2 := by
      simp [Pi.single_apply]
      ring
    have h2 : ∑ k, (Pi.single i (sgn (x i)) : Fin 5 → ℝ) k *
        (Pi.single j (sgn (x j)) : Fin 5 → ℝ) k = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp [Pi.single_apply]
      · simp [Pi.single_apply, hij, Ne.symm hij]
    rw [h1, h2, known]
    by_cases hij : i = j
    · simp [hij]; norm_num
    · simp [hij, specialAt_of_flag h i hij]; norm_num

end C24
