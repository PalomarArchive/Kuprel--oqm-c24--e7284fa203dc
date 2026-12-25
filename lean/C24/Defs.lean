module

public import Mathlib

/-!
# OQM C24: pointwise decoding of quantum random access codes (the statement)

H.-H. Lin and R. de Wolf ("Getting almost all the bits from a quantum random access code",
arXiv:2506.01903) conjecture that every quantum random access code has a single measurement of the
whole word that gets each bit of each word wrong with probability at most `2p(1-p)`. This is their
Conjecture 1, stated here as `PointwiseConjecture`. R. B. Rødgaard gave a counterexample, a code of
five bits in four qubits ("A counterexample to the pointwise decoding conjecture for quantum random
access codes", GitHub preprint of 15 December 2026, submitted to the Open Quantum Problems
catalogue in its issue #175). Its Theorem 2.1 is stated here as `FiveBitCode`.

Theorem 2.1 of the preprint and the failure of Conjecture 1 are proved as `C24.fiveBitCode` and
`C24.pointwiseConjecture_false` in `C24.Main`. Theorem 3.1 of the preprint, the exact region of
simultaneous biases for `n ≥ 5`, and the thresholds for Conjecture 1 that follow from it are stated
in `C24.DefsMore` and proved in `C24.MainMore`.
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

end C24
