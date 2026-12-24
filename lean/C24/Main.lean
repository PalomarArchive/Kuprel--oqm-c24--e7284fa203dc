module

public import C24.Attain
public import C24.Converse

/-!
# OQM C24: the pointwise decoding conjecture is false

`fiveBitCode` proves Theorem 2.1 of R. B. Rødgaard's counterexample (GitHub preprint of
15 December 2026, submitted to the Open Quantum Problems catalogue in its issue #175), as stated in
`C24.Defs`: there is a code of five bits in four qubits, each bit readable with success `3/4`, for
which the best measurement of the whole word has worst error exactly `1/2 - 1/(4√5)`, more than
`3/8`. `pointwiseConjecture_false` concludes that Conjecture 1 of H.-H. Lin and R. de Wolf
(arXiv:2506.01903) fails, at `n = 5`, `m = 4`, `p = 3/4`. Only these two results are formalized:
Theorem 3.1 of the preprint, the exact region of simultaneous biases for `n ≥ 5`, is not.

The code is `qubitCode`: the operators `code` of `C24.Code`, moved from the index set `Ix` to four
qubits by an arbitrary bijection of the two bases. The parts of the theorem are stated for it one by
one: `qubitCode_density`, `qubitCode_decodable` (success exactly `3/4`), `qubitCode_converse` (the
lower bound for every measurement) and `qubitCode_attained` (a measurement that reaches it).
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace C24

/-- A bijection between the four-qubit basis and the basis on which the code is written. -/
def basis : (Fin 4 → Bool) ≃ Ix := Fintype.equivOfCardEq (by simp)

/-- The counterexample, a code of five bits in four qubits. -/
def qubitCode (x : Fin 5 → Bool) : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ :=
  (code x).submatrix basis basis

/-- Every state is a density operator. -/
theorem qubitCode_density (x : Fin 5 → Bool) :
    (qubitCode x).PosSemidef ∧ (qubitCode x).trace = 1 :=
  ⟨(code_density x).1.submatrix _, by rw [qubitCode, trace_submatrix, (code_density x).2]⟩

/-- Each bit of the code can be read with probability exactly `3/4` on every word. -/
theorem qubitCode_decodable (i : Fin 5) :
    ∃ M : Bool → Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ,
      IsPOVM M ∧ ∀ x, (M (x i) * qubitCode x).trace.re = 3 / 4 :=
  ⟨fun b => (test i b).submatrix basis basis, (test_isPOVM i).submatrix basis, fun x => by
    rw [qubitCode, trace_submatrix_mul, test_success]⟩

/-- A measurement on the four qubits has the errors of the matching measurement on `Ix`. -/
theorem bitError_qubitCode (Q : (Fin 5 → Bool) → Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ)
    (x : Fin 5 → Bool) (i : Fin 5) :
    bitError (fun y => (Q y).submatrix basis.symm basis.symm) code x i =
      bitError Q qubitCode x i := by
  rw [← bitError_submatrix _ _ basis]
  simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  rfl

/-- The bound exceeds `2p(1-p)` at `p = 3/4`, because `2 < √5`. -/
theorem bound_gt : 2 * (3 / 4 : ℝ) * (1 - 3 / 4) < 1 / 2 - 1 / (4 * √5) := by
  have h1 : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : 1 / (4 * √5) < 1 / 8 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  linarith

/-- `qubitCode` is a `(5, 4, 3/4)` quantum random access code. -/
theorem qubitCode_isQRAC : IsQRAC 5 4 (3 / 4) qubitCode where
  density := qubitCode_density
  decodable i := by
    obtain ⟨M, hM, h⟩ := qubitCode_decodable i
    exact ⟨M, hM, fun x => (h x).ge⟩

/-- Every measurement of the whole word has error at least `1/2 - 1/(4√5)` at some bit of some
word. -/
theorem qubitCode_converse (Q : (Fin 5 → Bool) → Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ)
    (hQ : IsPOVM Q) : ∃ x i, 1 / 2 - 1 / (4 * √5) ≤ bitError Q qubitCode x i := by
  obtain ⟨x, i, h⟩ := converse (hQ.submatrix basis.symm)
  exact ⟨x, i, h.trans_eq (bitError_qubitCode Q x i)⟩

/-- Some measurement of the whole word has error at most `1/2 - 1/(4√5)` at every bit of every
word. -/
theorem qubitCode_attained :
    ∃ Q : (Fin 5 → Bool) → Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ, IsPOVM Q ∧
      ∀ x i, bitError Q qubitCode x i ≤ 1 / 2 - 1 / (4 * √5) :=
  ⟨fun y => (best y).submatrix basis basis, best_isPOVM.submatrix basis, fun x i =>
    (bitError_submatrix best code basis x i).trans_le (best_error x i)⟩

/-- **Rødgaard's Theorem 2.1.** Some `(5, 4, 3/4)` code has min-max error exactly `1/2 - 1/(4√5)`,
which is more than `3/8`. -/
theorem fiveBitCode : FiveBitCode :=
  ⟨qubitCode, qubitCode_isQRAC, qubitCode_converse, qubitCode_attained, bound_gt⟩

/-- **Conjecture 1 of Lin and de Wolf is false.** -/
theorem pointwiseConjecture_false : ¬ PointwiseConjecture := by
  intro hc
  obtain ⟨ρ, hρ, hlow, -, hlt⟩ := fiveBitCode
  obtain ⟨Q, hQ, hle⟩ := hc 5 4 (3 / 4) (by norm_num) ρ hρ
  obtain ⟨x, i, h⟩ := hlow Q hQ
  exact absurd (h.trans (hle x i)) (not_le.mpr hlt)

end C24
