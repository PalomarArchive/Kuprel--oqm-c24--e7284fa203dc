module

public import C24.MoreCode

/-!
# OQM C24: the converse for the flagged code, and moving a code to more qubits

**Converse** (necessity in Theorem 3.1). Let `Q` be a measurement of the whole word and `F_y` the
block of `Q_y` on the summand of `Γ`. At position `j`, the biases at bit `j` of the two words
special at `j` add up to `(2 b_j / D) ∑ y, y_j Tr(F_y Γ_j)`: the flags cancel because the two words
have the same flag and opposite bits (`two_biases`). If these biases are at least `t_j`, then with
`α_j = t_j / b_j`,
`∑ j, α_j² ≤ (1/D) ∑ y, Tr(F_y ∑ j, α_j y_j Γ_j) ≤ (1/D) ∑ y, ‖α‖ Tr F_y = ‖α‖`
(`C24.trace_mul_sum_le`), so `∑ j, α_j² ≤ 1` (`converseN`).

**Embedding** (`embed`). A code on a basis `ι` moves to any larger basis `κ`: extend the states by
zero and the tests by a coin. The separate biases stay, and every measurement on `κ` compresses to
one on `ι` with the same errors on the code.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace C24

section Converse

variable {n D g : ℕ}

/-- The diagonal entries of a measurement on one flag add up to one. -/
theorem sum_flag_re {Q : (Fin n → Bool) → Matrix (IxN n D g) (IxN n D g) ℂ} (hQ : IsPOVM Q)
    (j : Fin n) : ∑ y, (Q y (Sum.inl j) (Sum.inl j)).re = 1 := by
  have h := congrFun (congrFun hQ.sum_eq_one (Sum.inl j)) (Sum.inl j)
  rw [Matrix.sum_apply, one_apply_eq] at h
  rw [← Complex.re_sum, h, Complex.one_re]

/-- The blocks of a measurement on the summand of `Γ` add up to the identity. -/
theorem sum_clif_trace_re {Q : (Fin n → Bool) → Matrix (IxN n D g) (IxN n D g) ℂ}
    (hQ : IsPOVM Q) : ∑ y, (clif (Q y)).trace.re = D := by
  have h : ∑ y, clif (Q y) = 1 := by
    have h1 := congrArg clif hQ.sum_eq_one
    rw [show clif (1 : Matrix (IxN n D g) (IxN n D g) ℂ) = 1 from
      submatrix_one _ (Sum.inr_injective.comp Sum.inl_injective)] at h1
    rw [← h1]
    refine Matrix.ext fun i k => ?_
    simp [clif, Matrix.sum_apply]
  rw [← Complex.re_sum, ← trace_sum, h, trace_one]
  simp

/-- The biases at bit `j` of the two words special at `j`, added up. -/
theorem two_biases (hn : 3 ≤ n) {b : Fin n → ℝ} {Γ : Fin n → Matrix (Fin D) (Fin D) ℂ}
    (hD : 0 < D) {Q : (Fin n → Bool) → Matrix (IxN n D g) (IxN n D g) ℂ} (hQ : IsPOVM Q)
    (j : Fin n) : ∑ s, bias Q (codeN b Γ g) (spec j s) j =
      2 * b j / D * ∑ y, sgn (y j) * (clif (Q y) * Γ j).trace.re := by
  have h1 : ∀ s y, (Q y * codeN b Γ g (spec j s)).trace.re =
      (Q y (Sum.inl j) (Sum.inl j)).re * (1 - b j) +
        b j / D * ((clif (Q y)).trace.re + sgn s * (clif (Q y) * Γ j).trace.re) := by
    intro s y
    rw [codeN_spec hn, flagSt, trace_mul_blk_re, Matrix.mul_smul, trace_smul, Complex.smul_re,
      trace_mul_bloch_re, smul_eq_mul]
    simp [Pi.single_apply]
  have h2 : ∑ s, bitError Q (codeN b Γ g) (spec j s) j =
      ∑ y, (Q y * codeN b Γ g (spec j (!y j))).trace.re := by
    simp only [bitError, spec_self]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases y j <;> simp
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have h3 : ∑ s, bias Q (codeN b Γ g) (spec j s) j =
      2 - 2 * ∑ s, bitError Q (codeN b Γ g) (spec j s) j := by
    simp only [bias, Fintype.sum_bool]
    ring
  rw [h3, h2]
  simp only [h1, sgn_not, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_flag_re hQ, sum_clif_trace_re hQ, neg_mul, Finset.sum_neg_distrib]
  field_simp
  ring

/-- **The converse for the flagged code.** If a measurement of the whole word has bias at least
`t i ≥ 0` at every bit `i` of every word, then `∑ i, (t i / b i)² ≤ 1`. -/
theorem converseN (hn : 3 ≤ n) {b : Fin n → ℝ} (hb : ∀ i, 0 < b i)
    {Γ : Fin n → Matrix (Fin D) (Fin D) ℂ} (hΓ : IsClifford Γ) (hD : 0 < D)
    {Q : (Fin n → Bool) → Matrix (IxN n D g) (IxN n D g) ℂ} (hQ : IsPOVM Q) {t : Fin n → ℝ}
    (ht : ∀ i, 0 ≤ t i) (hQt : ∀ x i, t i ≤ bias Q (codeN b Γ g) x i) :
    ∑ i, (t i / b i) ^ 2 ≤ 1 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : ∀ j, t j / b j ≤ (∑ y, sgn (y j) * (clif (Q y) * Γ j).trace.re) / D := by
    intro j
    have h2 := two_biases hn hD hQ j (b := b) (Γ := Γ)
    rw [Fintype.sum_bool] at h2
    have h3 := hQt (spec j true) j
    have h4 := hQt (spec j false) j
    rw [div_le_div_iff₀ (hb j) hD']
    have h5 : 2 * t j * D ≤ 2 * b j * ∑ y, sgn (y j) * (clif (Q y) * Γ j).trace.re := by
      have h6 : 2 * t j ≤ 2 * b j / D * ∑ y, sgn (y j) * (clif (Q y) * Γ j).trace.re := by
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hD'] at h6
      linarith
    linarith
  have hF : ∀ y, (clif (Q y)).PosSemidef := fun y => (hQ.posSemidef y).submatrix _
  set S := ∑ j, (t j / b j) ^ 2 with hS
  have h7 : ∀ y, ∑ j, (t j / b j * sgn (y j)) * (clif (Q y) * Γ j).trace.re ≤
      √S * (clif (Q y)).trace.re := by
    intro y
    have h8 := trace_mul_sum_le hΓ (hF y) fun j => t j / b j * sgn (y j)
    simpa only [mul_pow, sgn_sq, mul_one] using h8
  have h9 : S ≤ √S := by
    calc S = ∑ j, (t j / b j) * (t j / b j) := by simp only [hS, sq]
      _ ≤ ∑ j, (t j / b j) * ((∑ y, sgn (y j) * (clif (Q y) * Γ j).trace.re) / D) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (h1 j) (div_nonneg (ht j) (hb j).le)
      _ = (∑ y, ∑ j, (t j / b j * sgn (y j)) * (clif (Q y) * Γ j).trace.re) / D := by
          simp only [Finset.sum_div, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (∑ y, √S * (clif (Q y)).trace.re) / D :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => h7 y) hD'.le
      _ = √S := by
          rw [← Finset.mul_sum, sum_clif_trace_re hQ]
          field_simp
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq := Real.sq_sqrt hS0
  have hr := Real.sqrt_nonneg S
  nlinarith

end Converse

section Embed

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem submatrix_sum' {Y : Type*} [Fintype Y] (A : Y → Matrix κ κ ℂ) (e : ι → κ) :
    (∑ y, A y).submatrix e e = ∑ y, (A y).submatrix e e := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.sum_apply]

/-- **Moving a code to a larger basis.** -/
theorem embed (hcard : Fintype.card ι ≤ Fintype.card κ) (b : Fin n → ℝ)
    (ρ : (Fin n → Bool) → Matrix ι ι ℂ) (hρ : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1)
    (hM : ∀ i, ∃ M : Bool → Matrix ι ι ℂ, IsPOVM M ∧
      ∀ x, b i ≤ (M (x i) * ρ x).trace.re - (M (!x i) * ρ x).trace.re) :
    ∃ ρ' : (Fin n → Bool) → Matrix κ κ ℂ, (∀ x, (ρ' x).PosSemidef ∧ (ρ' x).trace = 1) ∧
      (∀ i, ∃ M : Bool → Matrix κ κ ℂ, IsPOVM M ∧
        ∀ x, b i ≤ (M (x i) * ρ' x).trace.re - (M (!x i) * ρ' x).trace.re) ∧
      ∀ Q' : (Fin n → Bool) → Matrix κ κ ℂ, IsPOVM Q' →
        ∃ Q : (Fin n → Bool) → Matrix ι ι ℂ, IsPOVM Q ∧
          ∀ x i, bitError Q' ρ' x i = bitError Q ρ x i := by
  obtain ⟨e⟩ : Nonempty (κ ≃ ι ⊕ Fin (Fintype.card κ - Fintype.card ι)) :=
    ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)⟩
  have htr : ∀ (A : Matrix (ι ⊕ Fin (Fintype.card κ - Fintype.card ι))
      (ι ⊕ Fin (Fintype.card κ - Fintype.card ι)) ℂ) (x : Fin n → Bool),
      (A.submatrix e e * (fromBlocks (ρ x) 0 0 0).submatrix e e).trace =
        (A.toBlocks₁₁ * ρ x).trace := by
    intro A x
    rw [trace_submatrix_mul, trace_mul_fromBlocks, Matrix.mul_zero, trace_zero, add_zero]
  refine ⟨fun x => (fromBlocks (ρ x) 0 0 0).submatrix e e, fun x => ⟨?_, ?_⟩, fun i => ?_,
    fun Q' hQ' => ?_⟩
  · exact (fromBlocks_posSemidef (hρ x).1 PosSemidef.zero).submatrix _
  · rw [trace_submatrix, trace_fromBlocks, (hρ x).2, trace_zero, add_zero]
  · obtain ⟨M, hM, hb⟩ := hM i
    refine ⟨fun c => (fromBlocks (M c) 0 0 ((1 / 2 : ℝ) • 1)).submatrix e e,
      ⟨fun c => (fromBlocks_posSemidef (hM.posSemidef c)
        (PosSemidef.one.smul (by norm_num))).submatrix _, ?_⟩, fun x => ?_⟩
    · rw [← submatrix_sum', sum_fromBlocks, hM.sum_eq_one, Fintype.sum_bool, ← add_smul,
        show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, one_smul, fromBlocks_one, submatrix_one_equiv]
    · simp only [htr, toBlocks_fromBlocks₁₁]
      exact hb x
  · refine ⟨fun y => ((Q' y).submatrix e.symm e.symm).toBlocks₁₁,
      ⟨fun y => ((hQ'.posSemidef y).submatrix e.symm).submatrix Sum.inl, ?_⟩, fun x i => ?_⟩
    · refine Matrix.ext fun a a' => ?_
      have h : (∑ y, Q' y) (e.symm (Sum.inl a)) (e.symm (Sum.inl a')) =
          (1 : Matrix κ κ ℂ) (e.symm (Sum.inl a)) (e.symm (Sum.inl a')) := by
        rw [hQ'.sum_eq_one]
      rw [Matrix.sum_apply, Matrix.one_apply] at h
      simp only [Matrix.sum_apply, toBlocks₁₁, submatrix_apply, of_apply, h,
        e.symm.injective.eq_iff, Sum.inl.injEq]
      exact (Matrix.one_apply (α := ℂ) (i := a) (j := a')).symm
    · simp only [bitError]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 : Q' y = ((Q' y).submatrix e.symm e.symm).submatrix e e := by
        simp [submatrix_submatrix]
      rw [h1, htr]
      simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

end Embed

end C24
