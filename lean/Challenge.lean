module

public import Mathlib

/-!
# Challenge: the pointwise decoding conjecture for quantum random access codes is false (OQM C24)

H.-H. Lin and R. de Wolf ("Getting almost all the bits from a quantum random access code",
arXiv:2506.01903) conjecture that every `(n, m, p)` quantum random access code has a single
measurement of the whole word whose error is at most `2p(1-p)` at every bit of every word (their
Conjecture 1, `PointwiseConjecture`). Theorem 2.1 of R. B. Rødgaard's counterexample (GitHub
preprint of 15 December 2026, submitted to the Open Quantum Problems catalogue in its issue #175)
gives a `(5, 4, 3/4)` code for which the best such measurement has worst error exactly
`1/2 - 1/(4√5)`, which is more than `3/8 = 2p(1-p)` (`FiveBitCode`). This file states
`C24.fiveBitCode : FiveBitCode` and `C24.pointwiseConjecture_false : ¬ PointwiseConjecture`. Only
Theorem 2.1 and the failure of Conjecture 1 are formalized; Theorem 3.1 of the preprint, the exact
region of simultaneous biases for `n ≥ 5`, is not.

The definitions below are copied without change from `C24/Defs.lean`. The two theorems are stated
with `sorry`: each `sorry` marks a statement to be proved and is not a proof. `Solution.lean`
imports the proofs in `C24/Main.lean`, and Comparator checks that the statements, and the
definitions they use, agree.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace C24

/-- A measurement (POVM) with outcomes in `ι`: positive semidefinite effects that sum to one. -/
structure IsPOVM {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n] (M : ι → Matrix n n ℂ) :
    Prop where
  posSemidef : ∀ y, (M y).PosSemidef
  sum_eq_one : ∑ y, M y = 1

/-- `ρ` is an `(n, m, p)` quantum random access code: each word `x` of `n` bits is encoded in a
density operator `ρ x` on `m` qubits, and for each `i` some two-outcome measurement recovers `x i`
with probability at least `p` on every `x`. -/
structure IsQRAC (n m : ℕ) (p : ℝ)
    (ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ) : Prop where
  density : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1
  decodable : ∀ i, ∃ M : Bool → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
    IsPOVM M ∧ ∀ x, p ≤ (M (x i) * ρ x).trace.re

/-- The probability that the measurement `Q` of a whole word gets bit `i` wrong on input `x`:
the sum of `Tr(Q_y ρ_x)` over the words `y` with `y i ≠ x i`. -/
def bitError {n : ℕ} {d : Type*} [Fintype d] (Q ρ : (Fin n → Bool) → Matrix d d ℂ)
    (x : Fin n → Bool) (i : Fin n) : ℝ :=
  ∑ y, if y i ≠ x i then (Q y * ρ x).trace.re else 0

/-- **Conjecture 1 of Lin and de Wolf.** Every `(n, m, p)` code has a single measurement whose
error is at most `2p(1-p)` on every input `x` and at every position `i`. (Lin and de Wolf assume
`p > 1/2`. The boundary `p = 1/2`, where the claim is trivially true, is included as in DeepMind's
statement.) -/
def PointwiseConjecture : Prop :=
  ∀ (n m : ℕ) (p : ℝ), 1 / 2 ≤ p →
    ∀ ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, IsQRAC n m p ρ →
      ∃ Q : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
        IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ 2 * p * (1 - p)

/-- Rødgaard's Theorem 2.1: some `(5, 4, 3/4)` code has `min_Q max_{x,i}` error exactly
`1/2 - 1/(4√5)`, which exceeds `3/8 = 2p(1-p)`. -/
def FiveBitCode : Prop :=
  ∃ ρ : (Fin 5 → Bool) → Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ, IsQRAC 5 4 (3 / 4) ρ ∧
    (∀ Q : (Fin 5 → Bool) → Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ, IsPOVM Q →
      ∃ x i, 1 / 2 - 1 / (4 * √5) ≤ bitError Q ρ x i) ∧
    (∃ Q : (Fin 5 → Bool) → Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ, IsPOVM Q ∧
      ∀ x i, bitError Q ρ x i ≤ 1 / 2 - 1 / (4 * √5)) ∧
    2 * (3 / 4 : ℝ) * (1 - 3 / 4) < 1 / 2 - 1 / (4 * √5)

/-- **Rødgaard's Theorem 2.1.** Some `(5, 4, 3/4)` code has min-max error exactly `1/2 - 1/(4√5)`,
which is more than `3/8`. The `sorry` marks the statement to be proved; the proof is
`C24.fiveBitCode` in `C24/Main.lean`, which `Solution.lean` imports. -/
theorem fiveBitCode : FiveBitCode := by
  sorry

/-- **Conjecture 1 of Lin and de Wolf is false.** The `sorry` marks the statement to be proved; the
proof is `C24.pointwiseConjecture_false` in `C24/Main.lean`, which `Solution.lean` imports. -/
theorem pointwiseConjecture_false : ¬ PointwiseConjecture := by
  sorry

end C24
