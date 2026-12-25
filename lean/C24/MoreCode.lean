module

public import C24.MoreClifford
public import C24.MoreOrdinary

/-!
# OQM C24: the flagged code for any number of bits (necessity in Theorem 3.1)

Rødgaard's codes for the necessity part of Theorem 3.1, for `n ≥ 3` bits and separate biases `b`:
"use the same special words on a cycle of length `n`" and "block masses `1 - b_j` on flag `j` and
`b_j` on `(I + sΓ_j)/D`"; the other words are encoded on qubits (`C24.MoreOrdinary`).

* `spec j s` is the word with bit `s` at `j`, `true` at the cyclic successor `nxt j` and `false`
  elsewhere; a word is special at no more than one position (`IsSpecAt.unique`), so the `2n`
  special words are distinct.
* The code lives on `Fin n ⊕ Fin D ⊕ (Fin g → Fin 2)`: flags, a block with `n` anticommuting
  involutions `Γ`, and `g` qubits. Every operator used has the form `blk a X Y`, the direct sum
  of a diagonal `a` on the flags and of `X` and `Y`.
* `codeN_density`: the states are density operators; `testN_isPOVM`, `testN_bias`: the individual
  test of bit `i` (the flag, or a coin on flag `i`; `Γ_i` on the second block; the Pauli matrix of
  bit `i` on the qubits) has signed bias at least `b i` on every word. On a word special at `j` the
  flag gives `1 - b_j ≥ 1/2 ≥ b_i` for `i ≠ j` and the shared block gives `b_j` for `i = j`.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace C24

section Words

variable {n : ℕ}

/-- The cyclic successor of a position. -/
def nxt (j : Fin n) : Fin n := if h : j.val + 1 < n then ⟨j.val + 1, h⟩ else ⟨0, j.pos⟩

theorem nxt_val (j : Fin n) : (nxt j).val = if j.val + 1 < n then j.val + 1 else 0 := by
  unfold nxt
  split_ifs <;> rfl

theorem nxt_ne (hn : 2 ≤ n) (j : Fin n) : nxt j ≠ j := by
  intro h
  have h1 := congrArg Fin.val h
  rw [nxt_val] at h1
  split_ifs at h1 <;> omega

theorem nxt_injective : Function.Injective (nxt (n := n)) := by
  intro a b h
  have h1 := congrArg Fin.val h
  rw [nxt_val, nxt_val] at h1
  have ha := a.isLt
  have hb := b.isLt
  ext
  split_ifs at h1 <;> omega

theorem nxt_nxt_ne (hn : 3 ≤ n) (j : Fin n) : nxt (nxt j) ≠ j := by
  intro h
  have h1 := congrArg Fin.val h
  have hj := j.isLt
  simp only [nxt_val] at h1
  split_ifs at h1 <;> omega

/-- The special word with bit `s` at `j`: `true` at `nxt j`, `false` elsewhere. -/
def spec (j : Fin n) (s : Bool) : Fin n → Bool := fun i => if i = j then s else decide (i = nxt j)

/-- Away from `j`, the only `true` in `x` is at the cyclic successor of `j`. -/
def IsSpecAt (x : Fin n → Bool) (j : Fin n) : Prop := ∀ i, i ≠ j → x i = decide (i = nxt j)

@[simp] theorem spec_self (j : Fin n) (s : Bool) : spec j s j = s := by simp [spec]

theorem isSpecAt_spec (j : Fin n) (s : Bool) : IsSpecAt (spec j s) j := fun i hi => by
  simp [spec, hi]

theorem IsSpecAt.eq_spec {x : Fin n → Bool} {j : Fin n} (h : IsSpecAt x j) : spec j (x j) = x := by
  funext i
  by_cases hi : i = j
  · rw [hi, spec_self]
  · rw [h i hi]
    simp [spec, hi]

/-- For `n ≥ 3` a word is special at no more than one position. -/
theorem IsSpecAt.unique (hn : 3 ≤ n) {x : Fin n → Bool} {j j' : Fin n} (h : IsSpecAt x j)
    (h' : IsSpecAt x j') : j = j' := by
  by_contra hne
  have key : ∀ {a a' : Fin n}, IsSpecAt x a → IsSpecAt x a' → a ≠ a' → nxt a = a' := by
    intro a a' ha ha' hne'
    by_contra h1
    have e1 := ha (nxt a) (nxt_ne (by omega) a)
    have e2 := ha' (nxt a) h1
    rw [e1] at e2
    simp only [decide_true, Bool.true_eq, decide_eq_true_eq] at e2
    exact hne' (nxt_injective e2)
  have h1 := key h h' hne
  have h2 := key h' h (Ne.symm hne)
  exact nxt_nxt_ne hn j (by rw [h1, h2])

end Words

section Blocks

variable {n D g : ℕ}

/-- The index set of the code: flags, the block of `Γ`, and `g` qubits. -/
abbrev IxN (n D g : ℕ) : Type := Fin n ⊕ Fin D ⊕ (Fin g → Fin 2)

/-- The operator `diag a ⊕ X ⊕ Y`. -/
def blk (a : Fin n → ℝ) (X : Matrix (Fin D) (Fin D) ℂ)
    (Y : Matrix (Fin g → Fin 2) (Fin g → Fin 2) ℂ) : Matrix (IxN n D g) (IxN n D g) ℂ :=
  fromBlocks (diagonal fun j => (a j : ℂ)) 0 0 (fromBlocks X 0 0 Y)

theorem blk_posSemidef {a : Fin n → ℝ} {X : Matrix (Fin D) (Fin D) ℂ}
    {Y : Matrix (Fin g → Fin 2) (Fin g → Fin 2) ℂ} (ha : ∀ j, 0 ≤ a j) (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : (blk a X Y).PosSemidef :=
  fromBlocks_posSemidef (posSemidef_diagonal_iff.mpr fun j => by exact_mod_cast ha j)
    (fromBlocks_posSemidef hX hY)

theorem trace_blk (a : Fin n → ℝ) (X : Matrix (Fin D) (Fin D) ℂ)
    (Y : Matrix (Fin g → Fin 2) (Fin g → Fin 2) ℂ) :
    (blk a X Y).trace = ((∑ j, a j : ℝ) : ℂ) + X.trace + Y.trace := by
  simp only [blk, trace_fromBlocks, trace_diagonal]
  push_cast
  ring

theorem trace_blk_mul_re (a a' : Fin n → ℝ) (X X' : Matrix (Fin D) (Fin D) ℂ)
    (Y Y' : Matrix (Fin g → Fin 2) (Fin g → Fin 2) ℂ) :
    (blk a X Y * blk a' X' Y').trace.re =
      ∑ j, a j * a' j + (X * X').trace.re + (Y * Y').trace.re := by
  simp only [blk, fromBlocks_multiply, trace_fromBlocks, diagonal_mul_diagonal, trace_diagonal,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Complex.add_re, Complex.re_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem sum_blk {Y : Type*} [Fintype Y] (a : Y → Fin n → ℝ) (X : Y → Matrix (Fin D) (Fin D) ℂ)
    (Z : Y → Matrix (Fin g → Fin 2) (Fin g → Fin 2) ℂ) :
    ∑ y, blk (a y) (X y) (Z y) = blk (∑ y, a y) (∑ y, X y) (∑ y, Z y) := by
  have h : ∑ y, diagonal (fun j => (a y j : ℂ)) = diagonal fun j => ((∑ y, a y) j : ℂ) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [diagonal_apply_ne _ hij]
  simp only [blk, sum_fromBlocks, h]

theorem blk_one : blk (n := n) (D := D) (g := g) 1 1 1 = 1 := by
  simp only [blk, Pi.one_apply, Complex.ofReal_one]
  rw [show (diagonal fun _ : Fin n => (1 : ℂ)) = 1 from rfl, fromBlocks_one, fromBlocks_one]

/-- The block of an operator on the summand of `Γ`. -/
def clif (M : Matrix (IxN n D g) (IxN n D g) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  M.submatrix (fun i => Sum.inr (Sum.inl i)) fun i => Sum.inr (Sum.inl i)

/-- The probability that an effect assigns to a state without qubit part. -/
theorem trace_mul_blk_re (M : Matrix (IxN n D g) (IxN n D g) ℂ) (a : Fin n → ℝ)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    (M * blk a X 0).trace.re = ∑ j, (M (Sum.inl j) (Sum.inl j)).re * a j +
      (clif M * X).trace.re := by
  have h1 : (M.toBlocks₁₁ * diagonal fun j => (a j : ℂ)).trace.re =
      ∑ j, (M (Sum.inl j) (Sum.inl j)).re * a j := by
    simp [trace, toBlocks₁₁]
  have h2 : M.toBlocks₂₂.toBlocks₁₁ = clif M := rfl
  rw [blk, trace_mul_fromBlocks, trace_mul_fromBlocks, Complex.add_re, h1, h2]
  simp

end Blocks

section Code

variable {n D g : ℕ}

/-- The state of the special word at `j` with bit `s`: mass `1 - b_j` on the flag `j` and
`b_j (1 + s Γ_j)/D` on the second block. -/
def flagSt (b : Fin n → ℝ) (Γ : Fin n → Matrix (Fin D) (Fin D) ℂ) (j : Fin n) (s : Bool) :
    Matrix (IxN n D g) (IxN n D g) ℂ :=
  blk (Pi.single j (1 - b j)) ((b j / D) • bloch Γ (Pi.single j (sgn s))) 0

open scoped Classical in
/-- Rødgaard's code for the necessity part of Theorem 3.1. -/
def codeN (b : Fin n → ℝ) (Γ : Fin n → Matrix (Fin D) (Fin D) ℂ) (g : ℕ) (x : Fin n → Bool) :
    Matrix (IxN n D g) (IxN n D g) ℂ :=
  if h : ∃ j, IsSpecAt x j then flagSt b Γ h.choose (x h.choose) else blk 0 0 (ordState x)

theorem codeN_of_isSpecAt (hn : 3 ≤ n) (b : Fin n → ℝ) (Γ : Fin n → Matrix (Fin D) (Fin D) ℂ)
    {x : Fin n → Bool} {j : Fin n} (hx : IsSpecAt x j) :
    codeN b Γ g x = flagSt b Γ j (x j) := by
  have h : ∃ j, IsSpecAt x j := ⟨j, hx⟩
  rw [codeN, dite_eq_left h, h.choose_spec.unique hn hx]

theorem codeN_spec (hn : 3 ≤ n) (b : Fin n → ℝ) (Γ : Fin n → Matrix (Fin D) (Fin D) ℂ)
    (j : Fin n) (s : Bool) : codeN b Γ g (spec j s) = flagSt b Γ j s := by
  rw [codeN_of_isSpecAt hn b Γ (isSpecAt_spec j s), spec_self]

theorem codeN_of_not (b : Fin n → ℝ) (Γ : Fin n → Matrix (Fin D) (Fin D) ℂ) {x : Fin n → Bool}
    (hx : ¬ ∃ j, IsSpecAt x j) : codeN b Γ g x = blk 0 0 (ordState x) := by
  rw [codeN, dite_eq_right hx]

theorem sum_single_sq_n (j : Fin n) (r : ℝ) : ∑ i, (Pi.single j r : Fin n → ℝ) i ^ 2 = r ^ 2 := by
  simp [Pi.single_apply, ite_pow]

/-- The states of the code are density operators. -/
theorem codeN_density {b : Fin n → ℝ} (hb : ∀ i, 0 < b i ∧ b i ≤ 1 / 2)
    {Γ : Fin n → Matrix (Fin D) (Fin D) ℂ} (hΓ : IsClifford Γ) (hD : 0 < D)
    (x : Fin n → Bool) : (codeN b Γ g x).PosSemidef ∧ (codeN b Γ g x).trace = 1 := by
  unfold codeN
  split_ifs with h
  · set j := h.choose
    refine ⟨blk_posSemidef (fun k => ?_) ((bloch_posSemidef hΓ ?_).smul ?_) PosSemidef.zero, ?_⟩
    · rw [Pi.single_apply]
      split_ifs
      · linarith [(hb j).2]
      · exact le_rfl
    · rw [sum_single_sq_n, sgn_sq]
    · exact div_nonneg (hb j).1.le (Nat.cast_nonneg D)
    · rw [flagSt, trace_blk, trace_smul, trace_bloch hΓ, trace_zero]
      simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true, Fintype.card_fin,
        Complex.real_smul, add_zero]
      have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      push_cast
      field_simp
      ring
  · exact ⟨blk_posSemidef (fun _ => le_rfl) PosSemidef.zero (ordState_density x).1, by
      rw [trace_blk, (ordState_density x).2, trace_zero]; simp⟩

/-- What the flag `j` says about bit `i`: the answer `c` for `i ≠ j`, a fair coin for `i = j`. -/
def knownN (i : Fin n) (c : Bool) (j : Fin n) : ℝ :=
  if i = j then 1 / 2 else if c = decide (i = nxt j) then 1 else 0

/-- The individual test of bit `i`: use the flag, or measure `Γ_i`, or measure the Pauli matrix
of bit `i` on the qubits. -/
def testN (Γ : Fin n → Matrix (Fin D) (Fin D) ℂ) (hg : n ≤ 3 * g) (i : Fin n) (c : Bool) :
    Matrix (IxN n D g) (IxN n D g) ℂ :=
  blk (knownN i c) ((1 / 2 : ℝ) • bloch Γ (Pi.single i (sgn c))) (ordTest hg i c)

/-- The two operators `testN Γ hg i c` form a measurement. -/
theorem testN_isPOVM {Γ : Fin n → Matrix (Fin D) (Fin D) ℂ} (hΓ : IsClifford Γ)
    (hg : n ≤ 3 * g) (i : Fin n) : IsPOVM (testN Γ hg i) where
  posSemidef c := by
    refine blk_posSemidef (fun j => ?_) ((bloch_posSemidef hΓ ?_).smul (by norm_num))
      ((ordTest_isPOVM hg i).posSemidef c)
    · unfold knownN
      split_ifs <;> norm_num
    · rw [sum_single_sq_n, sgn_sq]
  sum_eq_one := by
    have h1 : ∑ c, knownN i c = 1 := by
      funext j
      rw [Finset.sum_apply, Fintype.sum_bool, knownN, knownN, Pi.one_apply]
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left hij]
        norm_num
      · rw [ite_eq_right hij, ite_eq_right hij]
        by_cases h : i = nxt j <;> simp [h]
    have h2 : ∑ c, (1 / 2 : ℝ) • bloch Γ (Pi.single i (sgn c)) = 1 := by
      rw [← Finset.smul_sum, sum_bloch (fun k => by
        rw [Fintype.sum_bool]
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk])]
      simp only [Fintype.card_bool, smul_smul]
      norm_num
    simp only [testN]
    rw [sum_blk, h1, h2, (ordTest_isPOVM hg i).sum_eq_one, blk_one]

/-- **Separate decoding.** The test of bit `i` has signed bias at least `b i` on every word. -/
theorem testN_bias (hn : 3 ≤ n) {b : Fin n → ℝ} (hb : ∀ i, 0 < b i ∧ b i ≤ 1 / 2)
    {Γ : Fin n → Matrix (Fin D) (Fin D) ℂ} (hΓ : IsClifford Γ) (hD : 0 < D) (hg : n ≤ 3 * g)
    (i : Fin n) (x : Fin n → Bool) :
    b i ≤ (testN Γ hg i (x i) * codeN b Γ g x).trace.re -
      (testN Γ hg i (!x i) * codeN b Γ g x).trace.re := by
  by_cases h : ∃ j, IsSpecAt x j
  · obtain ⟨j, hj⟩ := h
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have key : ∀ c, (testN Γ hg i c * codeN b Γ g x).trace.re = knownN i c j * (1 - b j) +
        b j / 2 * (1 + ∑ k, (Pi.single i (sgn c) : Fin n → ℝ) k *
          (Pi.single j (sgn (x j)) : Fin n → ℝ) k) := by
      intro c
      rw [codeN_of_isSpecAt hn b Γ hj, testN, flagSt, trace_blk_mul_re, Matrix.mul_zero,
        trace_zero, Complex.zero_re, add_zero, smul_mul_smul_comm, trace_smul,
        trace_bloch_mul hΓ]
      simp only [Fintype.card_fin, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h1 : ∑ k, knownN i c k * (Pi.single j (1 - b j) : Fin n → ℝ) k =
          knownN i c j * (1 - b j) := by
        simp [Pi.single_apply]
      rw [h1]
      field_simp
    rw [key, key]
    by_cases hij : i = j
    · subst hij
      have h2 : ∀ c, ∑ k, (Pi.single i (sgn c) : Fin n → ℝ) k *
          (Pi.single i (sgn (x i)) : Fin n → ℝ) k = sgn c * sgn (x i) := fun c => by
        simp [Pi.single_apply]
      have hk : ∀ c, knownN i c i = 1 / 2 := fun c => by simp [knownN]
      rw [h2, h2, hk, hk, sgn_not, neg_mul, sgn_mul_self]
      linarith
    · have h2 : ∀ c, ∑ k, (Pi.single i (sgn c) : Fin n → ℝ) k *
          (Pi.single j (sgn (x j)) : Fin n → ℝ) k = 0 := fun c => by
        simp [Pi.single_apply, Ne.symm hij]
      have h3 : knownN i (x i) j = 1 := by
        simp [knownN, hij, hj i hij]
      have h4 : knownN i (!x i) j = 0 := by
        simp [knownN, hij, hj i hij]
      rw [h2, h2, h3, h4]
      linarith [(hb i).2, (hb j).2]
  · rw [codeN_of_not b Γ h, testN, testN, trace_blk_mul_re, trace_blk_mul_re]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, trace_zero, Complex.zero_re,
      zero_add]
    rw [ordTest_bias hg i x]
    linarith [(hb i).2]

end Code

end C24
