module

public import Mathlib

/-!
# Challenge: the pointwise decoding conjecture for quantum random access codes (OQM C24)

H.-H. Lin and R. de Wolf ("Getting almost all the bits from a quantum random access code",
arXiv:2506.01903) conjecture that every `(n, m, p)` quantum random access code has a single
measurement of the whole word whose error is at most `2p(1-p)` at every bit of every word (their
Conjecture 1, `PointwiseConjecture`). Theorem 2.1 of R. B. Rødgaard's counterexample (GitHub
preprint of 15 December 2026, submitted to the Open Quantum Problems catalogue in its issue #175)
gives a `(5, 4, 3/4)` code for which the best such measurement has worst error exactly
`1/2 - 1/(4√5)`, which is more than `3/8 = 2p(1-p)` (`FiveBitCode`). Theorem 3.1 of the preprint
determines, for `n ≥ 5` and separate biases `0 < b i ≤ 1/2`, exactly which simultaneous biases one
word measurement can guarantee on every code (`BiasRegion`), and the catalogue entry derives from it
where Conjecture 1 holds and where it fails (`ConjectureThreshold`).

This file states five theorems: `C24.fiveBitCode : FiveBitCode`,
`C24.pointwiseConjecture_false : ¬ PointwiseConjecture`, `C24.biasRegion : BiasRegion`,
`C24.conjectureThreshold : ConjectureThreshold` and `C24.pointwiseConjecture_iff`, which says that
`PointwiseConjecture` is `PointwiseConjectureAt n m p` for all `n`, `m` and all `p ≥ 1/2`.

The definitions below are copied without change from `C24/Defs.lean`: `IsPOVM` to `FiveBitCode`
from version 1, and `bias` to `ConjectureThreshold` from version 2. The theorems are stated with
`sorry`: each `sorry` marks a statement to be proved and is not a proof. `Solution.lean` imports the
proofs in `C24/Main.lean` and `C24/MainMore.lean`, and Comparator checks that the statements, and
the definitions they use, agree.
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

/-- The bias `b_{xi}(Q) = 1 - 2 L_{xi}(Q)` of the word measurement `Q` at bit `i` of the word `x`,
where `L_{xi}(Q) = bitError Q ρ x i` is the probability of getting that bit wrong (Rødgaard,
Section 1: "Its error and bias are `L_{xi}(Q) = ∑_{y : y_i ≠ x_i} tr(Q_y ρ_x)`,
`b_{xi}(Q) = 1 - 2 L_{xi}(Q)`"). -/
def bias {n : ℕ} {d : Type*} [Fintype d] (Q ρ : (Fin n → Bool) → Matrix d d ℂ)
    (x : Fin n → Bool) (i : Fin n) : ℝ :=
  1 - 2 * bitError Q ρ x i

/-- `ρ` encodes each word `x` of `n` bits in a density operator `ρ x` on `m` qubits, and for each
`i` an individual test, a two-outcome measurement `M`, has signed bias at least `b i` on every word:
`tr(M_{x_i} ρ_x) - tr(M_{¬x_i} ρ_x) ≥ b i` (Rødgaard, Section 3: "suppose the individual tests
have signed bias at least `b_i` everywhere"). -/
structure HasSeparateBiases (n m : ℕ) (b : Fin n → ℝ)
    (ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ) : Prop where
  density : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1
  decodable : ∀ i, ∃ M : Bool → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
    IsPOVM M ∧ ∀ x, b i ≤ (M (x i) * ρ x).trace.re - (M (!x i) * ρ x).trace.re

/-- Among codes on `m` qubits, the simultaneous biases `t` are guaranteed for the separate biases
`b`: every code on `m` qubits with separate biases `b` has one word measurement `Q` whose bias at
bit `i` is at least `t i` on every word. -/
def GuaranteedOn (n m : ℕ) (b t : Fin n → ℝ) : Prop :=
  ∀ ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, HasSeparateBiases n m b ρ →
    ∃ Q : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, IsPOVM Q ∧
      ∀ x i, t i ≤ bias Q ρ x i

/-- The simultaneous biases `t` are guaranteed for the separate biases `b` (Rødgaard, Section 3:
"Call `(t_i)`, `t_i ≥ 0`, guaranteed if every such code has one word measurement with biases at
least `t_i` for all inputs in coordinate `i`"): this holds for codes on any number of qubits. -/
def Guaranteed (n : ℕ) (b t : Fin n → ℝ) : Prop :=
  ∀ m, GuaranteedOn n m b t

/-- **Rødgaard's Theorem 3.1** (Section 3, page 3). "For `0 < b_i ≤ 1/2` [...] For `n ≥ 5` the
guaranteed region is exactly `∑_i (t_i/b_i)² ≤ 1`. It is unchanged if the quantifier over codes is
restricted to encodings in `n - 1` qubits." -/
def BiasRegion : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ b t : Fin n → ℝ, (∀ i, 0 < b i ∧ b i ≤ 1 / 2) → (∀ i, 0 ≤ t i) →
    (Guaranteed n b t ↔ ∑ i, (t i / b i) ^ 2 ≤ 1) ∧
    (GuaranteedOn n (n - 1) b t ↔ ∑ i, (t i / b i) ^ 2 ≤ 1)

/-- Conjecture 1 of Lin and de Wolf at fixed `n`, `m` and `p`: every `(n, m, p)` code has a single
word measurement whose error is at most `2p(1-p)` at every bit of every word. `PointwiseConjecture`
of `C24.Defs` is this statement for all `n`, `m` and all `p ≥ 1/2`
(`C24.pointwiseConjecture_iff`). -/
def PointwiseConjectureAt (n m : ℕ) (p : ℝ) : Prop :=
  ∀ ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, IsQRAC n m p ρ →
    ∃ Q : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
      IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ 2 * p * (1 - p)

/-- **Where Conjecture 1 holds and where it fails**, as the catalogue entry derives from Theorem 3.1
("In particular the conjecture holds whenever `2p - 1 ≤ 1/√n`, and fails for every `n ≥ 5` when
`1/√n < 2p - 1 ≤ 1/2`"; the target error `2p(1-p)` is the bias `(2p-1)²`, Rødgaard, Section 1).
The first part is stated for every `n` (the proof does not use `n ≥ 5`); in the second the failing
codes live on `n - 1` qubits, and on any larger number of qubits. -/
def ConjectureThreshold : Prop :=
  (∀ (n m : ℕ) (p : ℝ), 1 / 2 ≤ p → 2 * p - 1 ≤ 1 / √n → PointwiseConjectureAt n m p) ∧
  (∀ n : ℕ, 5 ≤ n → ∀ p : ℝ, 1 / √n < 2 * p - 1 → 2 * p - 1 ≤ 1 / 2 →
    ∀ m, n - 1 ≤ m → ¬ PointwiseConjectureAt n m p)

/-- **Rødgaard's Theorem 2.1.** Some `(5, 4, 3/4)` code has min-max error exactly `1/2 - 1/(4√5)`,
which is more than `3/8`. The `sorry` marks the statement to be proved; the proof is
`C24.fiveBitCode` in `C24/Main.lean`, which `Solution.lean` imports. -/
theorem fiveBitCode : FiveBitCode := by
  sorry

/-- **Conjecture 1 of Lin and de Wolf is false.** The `sorry` marks the statement to be proved; the
proof is `C24.pointwiseConjecture_false` in `C24/Main.lean`, which `Solution.lean` imports. -/
theorem pointwiseConjecture_false : ¬ PointwiseConjecture := by
  sorry

/-- **Rødgaard's Theorem 3.1.** For `n ≥ 5` and separate biases `0 < b i ≤ 1/2`, the guaranteed
simultaneous biases `t ≥ 0` are exactly those with `∑ i, (t i / b i)² ≤ 1`, also among codes on
`n - 1` qubits. The `sorry` marks the statement to be proved; the proof is `C24.biasRegion` in
`C24/MainMore.lean`, which `Solution.lean` imports. -/
theorem biasRegion : BiasRegion := by
  sorry

/-- **Where Conjecture 1 holds and where it fails.** For `p ≥ 1/2` it holds when `2p - 1 ≤ 1/√n`,
and for `n ≥ 5` it fails when `1/√n < 2p - 1 ≤ 1/2`, on every number `m ≥ n - 1` of qubits. The
`sorry` marks the statement to be proved; the proof is `C24.conjectureThreshold` in
`C24/MainMore.lean`, which `Solution.lean` imports. -/
theorem conjectureThreshold : ConjectureThreshold := by
  sorry

/-- `PointwiseConjecture` is `PointwiseConjectureAt n m p` for all `n`, `m` and `p ≥ 1/2`. The
`sorry` marks the statement to be proved; the proof is `C24.pointwiseConjecture_iff` in
`C24/MainMore.lean`, which `Solution.lean` imports. -/
theorem pointwiseConjecture_iff :
    PointwiseConjecture ↔ ∀ (n m : ℕ) (p : ℝ), 1 / 2 ≤ p → PointwiseConjectureAt n m p := by
  sorry

end C24
