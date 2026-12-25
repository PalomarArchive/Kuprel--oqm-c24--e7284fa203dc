# C24 · The pointwise decoding conjecture for quantum random access codes: Rødgaard's counterexample and bias region, proved in Lean

**Status: proved in Lean 4.37.1 with Mathlib v4.37.1, using Lean's module system.** The proofs are
in sixteen modules of about 2,600 lines in [lean/C24](lean/C24), with the statement file
[Challenge.lean](lean/Challenge.lean) and [Solution.lean](lean/Solution.lean) beside them. There is
no `sorry` outside Challenge.lean, no added axiom and no `native_decide`. The five compared
theorems, and 34 results they rest on, depend only on `propext`, `Classical.choice` and
`Quot.sound` ([output/axioms.txt](output/axioms.txt)), and every module passed a replay in Lean's
kernel with `leanchecker` ([output/replay.txt](output/replay.txt)). The mathematics is not new: it
is Theorems 2.1 and 3.1 of R. B. Rødgaard's preprint of 15 December 2026, and the consequence of
Theorem 3.1 for the conjecture that the Open Quantum Problems catalogue records. This repository
adds machine-checked proofs of them. Anthropic's Claude wrote the statements, the proofs and these
documents under the direction of Brett Kuprel (see [How this was made](#how-this-was-made)); no
human expert has reviewed them.

This is version 2 of the repository. Version 1 proved Theorem 2.1 and the failure of the conjecture
(`fiveBitCode`, `pointwiseConjecture_false`). Version 2 adds Theorem 3.1 and the thresholds for the
conjecture (`biasRegion`, `conjectureThreshold`, `pointwiseConjecture_iff`) in new modules, and
changes no definition or theorem statement of version 1.

## The question

An *(n, m, p) quantum random access code* assigns to each word x ∈ {0,1}ⁿ a density operator ρ_x
on m qubits such that, for each position i, some two-outcome measurement recovers the bit x_i with
probability at least p on every word (Definition 1 of Lin and de Wolf). H.-H. Lin and R. de Wolf
("Getting almost all the bits from a quantum random access code", arXiv:2506.01903) proved that one
measurement of the whole word, with outcomes y ∈ {0,1}ⁿ, has expected Hamming distance at most
2p(1−p)n from x, for every x (their Theorem 3). Their Conjecture 1 asks for the same bound bit by
bit: for every such code, a single measurement {Q_y} with

> ∑_{y : y_i ≠ x_i} Tr(Q_y ρ_x) ≤ 2p(1−p) for every word x and every position i.

Lin and de Wolf write the left side as E_{y∼Tr(Q_y ρ_x)}[Pr[x_i ≠ y_i]], the probability over the
outcome y that y_i ≠ x_i, which is the sum above. Rødgaard calls Conjecture 1 the *pointwise
decoding conjecture*.

**Why the question matters.** Quantum random access codes are a standard tool of quantum
information theory: Lin and de Wolf (Section 1.1) list their uses in lower bounds for one-way
quantum finite automata, one-way quantum communication complexity and classical locally decodable
codes. A measurement that reads one bit of a code may destroy the others, and Lin and de Wolf ask
how far such "obfuscation" can go. Their Theorem 3 shows that no code can hide most of the bits of
x from one measurement, but it allows the errors to concentrate on one position of a word, whereas
reading a classical random access code with error 2p(1−p) once gives every bit of every word with
error at most 2p(1−p). Conjecture 1 asks whether one measurement can always do as well bit by bit;
Lin and de Wolf note that their minimax argument does not extend to it, because the worst bit
error is not linear in the measurement and the prior (Section 7). Rødgaard's counterexample shows
that the averaged guarantee cannot be made pointwise, already for five bits in four qubits at
p = 3/4, and his Theorem 3.1 implies that for n ≥ 5 and 2p − 1 ≤ 1/2 the conjecture holds exactly
when 2p − 1 ≤ 1/√n. Section 4 of the preprint relates the construction to work on post-measurement
information (Gopal and Wehner, Phys. Rev. A 82, 022326, 2010), joint measurability (Bluhm and
Nechita, arXiv:1807.01508) and random access codes and incompatibility of measurements (Carmeli,
Heinosaari and Toigo, arXiv:1911.04360).

The Open Quantum Problems catalogue lists this question as entry
[C24](https://openquantumproblems.com/p/C24), "Pointwise decoding of every bit of a quantum random
access code", with Rødgaard's preprint as a claimed solution (submitted in the catalogue's
[GitHub issue #175](https://github.com/jpbruneton/open_quantum_problems/issues/175) on 21 December
2026).

## The results

All five theorems are stated with `sorry` in [Challenge.lean](lean/Challenge.lean), which imports
only Mathlib, and proved in [C24/Main.lean](lean/C24/Main.lean) (the first two) and
[C24/MainMore.lean](lean/C24/MainMore.lean) (the last three), which Solution.lean imports:

```lean
theorem C24.fiveBitCode : C24.FiveBitCode
theorem C24.pointwiseConjecture_false : ¬ C24.PointwiseConjecture
theorem C24.biasRegion : C24.BiasRegion
theorem C24.conjectureThreshold : C24.ConjectureThreshold
theorem C24.pointwiseConjecture_iff :
    C24.PointwiseConjecture ↔ ∀ (n m : ℕ) (p : ℝ), 1 / 2 ≤ p → C24.PointwiseConjectureAt n m p
```

Together they cover the claim that catalogue entry C24 records: Theorem 2.1, Theorem 3.1 and the
consequence of Theorem 3.1 for Conjecture 1.

### The five-bit counterexample

* `fiveBitCode` is Rødgaard's Theorem 2.1. There is a (5, 4, 3/4) code, five bits in four qubits,
  such that
  * every measurement of the whole word errs with probability at least 1/2 − 1/(4√5) ≈ 0.38820 at
    some bit of some word;
  * some measurement of the whole word errs with probability at most 1/2 − 1/(4√5) at every bit of
    every word;
  * 3/8 = 2 · (3/4) · (1 − 3/4) < 1/2 − 1/(4√5).

  So the least possible worst-case bit error on this code is exactly 1/2 − 1/(4√5), more than the
  3/8 that the conjecture asks for.
* `pointwiseConjecture_false`: Conjecture 1 of Lin and de Wolf is false. It fails at n = 5, m = 4,
  p = 3/4.

### The region of simultaneous biases (Theorem 3.1)

Theorem 3.1 of the preprint measures tests by biases instead of success probabilities and errors.
A two-outcome test M has *signed bias* Tr(M_{x_i} ρ_x) − Tr(M_{¬x_i} ρ_x) on the word x: the
probability of the right answer minus that of the wrong one. A measurement Q of the whole word has
bias 1 − 2L_{xi}(Q) at bit i of x, where L_{xi}(Q) is its error there (`bias`, which is
1 − 2 · `bitError`). Fix separate biases b_1, …, b_n with 0 < b_i ≤ 1/2, and consider the codes
whose separate tests have signed bias at least b_i on every word (`HasSeparateBiases`). A vector
t of simultaneous biases, t_i ≥ 0, is *guaranteed* if every such code has one measurement of the
whole word whose bias at bit i is at least t_i on every word (`Guaranteed n b t`, for codes on any
number of qubits, and `GuaranteedOn n m b t`, for codes on m qubits).

* `biasRegion` is Rødgaard's Theorem 3.1: for n ≥ 5, t is guaranteed exactly when
  ∑_i (t_i/b_i)² ≤ 1, and the same holds when only codes on n − 1 qubits are considered. The
  preprint states it as: "For n≥5 the guaranteed region is exactly ∑_i(t_i/b_i)²≤1. It is unchanged
  if the quantifier over codes is restricted to encodings in n−1 qubits." (Rødgaard, Theorem 3.1).

For example, at n = 5 and b_i = 1/2 the conjecture's target error 3/8 is the bias 1/4 at every bit,
and ∑_i (t_i/b_i)² = 5/4 > 1. The constant bias 1/(2√5), which the measurement attaining the error
1/2 − 1/(4√5) in Theorem 2.1 reaches at every bit, gives ∑_i (t_i/b_i)² = 1, on the boundary of the
region.

### Where the conjecture holds and where it fails

Success probability at least p is signed bias at least 2p − 1, and error at most 2p(1 − p) is bias
at least 1 − 4p(1 − p) = (2p − 1)². With b_i = 2p − 1 and t_i = (2p − 1)², the sum in Theorem 3.1
is n(2p − 1)², which is at most 1 exactly when 2p − 1 ≤ 1/√n. The catalogue entry records the
consequence: the conjecture holds whenever 2p − 1 ≤ 1/√n, and fails for every n ≥ 5 when
1/√n < 2p − 1 ≤ 1/2. `PointwiseConjectureAt n m p` is Conjecture 1 for the (n, m, p) codes only.

* `conjectureThreshold` proves both halves:
  * for all n and m and every p ≥ 1/2 with 2p − 1 ≤ 1/√n, every (n, m, p) code has one
    measurement of the whole word whose error is at most 2p(1 − p) at every bit of every word (this
    half does not need n ≥ 5);
  * for every n ≥ 5, every p with 1/√n < 2p − 1 ≤ 1/2 and every m ≥ n − 1, some (n, m, p) code has
    no such measurement. For n = 5 this is the range 0.7236… < p ≤ 3/4, which contains the p = 3/4
    of the five-bit code.
* `pointwiseConjecture_iff` says that `PointwiseConjecture`, the statement that
  `pointwiseConjecture_false` refutes, is `PointwiseConjectureAt n m p` for all n, m and p ≥ 1/2.
  It holds by definition (the proof is `Iff.rfl`); it ties `conjectureThreshold` to the statement
  of version 1.

### The definitions

The definitions are quoted below from Challenge.lean (inside `namespace C24`, with `open Matrix`
and `open scoped ComplexOrder`). The first five are copied without change from
[C24/Defs.lean](lean/C24/Defs.lean):

```lean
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
```

The other seven, added in version 2 at the end of [C24/Defs.lean](lean/C24/Defs.lean), are copied without change; they
are shown here without their docstrings, which quote the preprint and the catalogue entry:

```lean
def bias {n : ℕ} {d : Type*} [Fintype d] (Q ρ : (Fin n → Bool) → Matrix d d ℂ)
    (x : Fin n → Bool) (i : Fin n) : ℝ :=
  1 - 2 * bitError Q ρ x i

structure HasSeparateBiases (n m : ℕ) (b : Fin n → ℝ)
    (ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ) : Prop where
  density : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1
  decodable : ∀ i, ∃ M : Bool → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
    IsPOVM M ∧ ∀ x, b i ≤ (M (x i) * ρ x).trace.re - (M (!x i) * ρ x).trace.re

def GuaranteedOn (n m : ℕ) (b t : Fin n → ℝ) : Prop :=
  ∀ ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, HasSeparateBiases n m b ρ →
    ∃ Q : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, IsPOVM Q ∧
      ∀ x i, t i ≤ bias Q ρ x i

def Guaranteed (n : ℕ) (b t : Fin n → ℝ) : Prop :=
  ∀ m, GuaranteedOn n m b t

def BiasRegion : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ b t : Fin n → ℝ, (∀ i, 0 < b i ∧ b i ≤ 1 / 2) → (∀ i, 0 ≤ t i) →
    (Guaranteed n b t ↔ ∑ i, (t i / b i) ^ 2 ≤ 1) ∧
    (GuaranteedOn n (n - 1) b t ↔ ∑ i, (t i / b i) ^ 2 ≤ 1)

def PointwiseConjectureAt (n m : ℕ) (p : ℝ) : Prop :=
  ∀ ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, IsQRAC n m p ρ →
    ∃ Q : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
      IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ 2 * p * (1 - p)

def ConjectureThreshold : Prop :=
  (∀ (n m : ℕ) (p : ℝ), 1 / 2 ≤ p → 2 * p - 1 ≤ 1 / √n → PointwiseConjectureAt n m p) ∧
  (∀ n : ℕ, 5 ≤ n → ∀ p : ℝ, 1 / √n < 2 * p - 1 → 2 * p - 1 ≤ 1 / 2 →
    ∀ m, n - 1 ≤ m → ¬ PointwiseConjectureAt n m p)
```

## How the definitions match the question

| Catalogue entry C24 | Lean ([Challenge.lean](lean/Challenge.lean)) |
|---|---|
| words x ∈ {0,1}ⁿ and positions i ∈ [n] | `x : Fin n → Bool` and `i : Fin n`, positions numbered from 0 |
| an m-qubit density operator ρ_x | `ρ x : Matrix (Fin m → Bool) (Fin m → Bool) ℂ`, positive semidefinite with trace 1 (`IsQRAC.density`) |
| for each i, some two-outcome measurement recovers x_i with probability at least p on every x | `IsQRAC.decodable`: a POVM `M : Bool → Matrix …` with `p ≤ (M (x i) * ρ x).trace.re` for every `x` |
| a measurement {Q_y}, y ∈ {0,1}ⁿ, on one copy of ρ_x | `Q : (Fin n → Bool) → Matrix …` with `IsPOVM Q`: positive semidefinite effects that sum to the identity |
| ∑_{y : y_i ≠ x_i} Tr(Q_y ρ_x) | `bitError Q ρ x i`, the real part of that sum |
| at most 2p(1−p) for every x and every i | `∀ x i, bitError Q ρ x i ≤ 2 * p * (1 - p)` |
| every such code | `∀ n m p, 1 / 2 ≤ p → ∀ ρ, IsQRAC n m p ρ → …` (see caveat 3) |

`FiveBitCode` matches Theorem 2.1 of the preprint: "There is a (5,4,3/4) code for which
min_Q max_{x,i} L_{xi}(Q) = 1/2 − 1/(4√5) > 3/8 = 2(3/4)(1−3/4)", where L_{xi}(Q) is the error at
bit i on input x, our `bitError`. The minimum over measurements of the maximum over (x, i) is
expressed by its two middle clauses: a lower bound for every measurement, and a measurement that
attains it.

The definitions behind Theorem 3.1 match Section 3 of the preprint (and its Section 1 for the bias
of a measurement):

| Rødgaard, Sections 1 and 3 | Lean ([Challenge.lean](lean/Challenge.lean), from the end of Defs) |
|---|---|
| the bias of a word measurement, b_{xi}(Q) = 1 − 2L_{xi}(Q) | `bias Q ρ x i = 1 - 2 * bitError Q ρ x i` |
| separate biases 0 < b_i ≤ 1/2 | `b : Fin n → ℝ` with `0 < b i ∧ b i ≤ 1 / 2` (a hypothesis of `BiasRegion`) |
| the test of bit i has signed bias at least b_i on every word | `HasSeparateBiases.decodable`: a POVM `M : Bool → Matrix …` with `b i ≤ (M (x i) * ρ x).trace.re - (M (!x i) * ρ x).trace.re` for every `x`; `HasSeparateBiases.density` as in `IsQRAC` |
| t, with t_i ≥ 0, is guaranteed: every such code has one word measurement with bias at least t_i at bit i of every word | `Guaranteed n b t`: for every m, `GuaranteedOn n m b t`, that is, every ρ on m qubits with `HasSeparateBiases n m b ρ` has a POVM `Q` with `t i ≤ bias Q ρ x i` for all `x` and `i`; `0 ≤ t i` is a hypothesis of `BiasRegion` |
| for n ≥ 5 the guaranteed region is exactly ∑_i (t_i/b_i)² ≤ 1 | `5 ≤ n → … → (Guaranteed n b t ↔ ∑ i, (t i / b i) ^ 2 ≤ 1)` |
| unchanged if only encodings in n − 1 qubits are considered | `GuaranteedOn n (n - 1) b t ↔ ∑ i, (t i / b i) ^ 2 ≤ 1` |

`ConjectureThreshold` states the catalogue entry's consequence with `PointwiseConjectureAt`, which
is the body of `PointwiseConjecture` at fixed (n, m, p). It differs from the entry's sentence in
two ways: the first half assumes p ≥ 1/2 (caveat 3 explains why some such bound is needed), and
the second half gives failing codes on every number m ≥ n − 1 of qubits (the entry notes that the
extremal codes fit in n − 1 qubits). The first half is stated for every n, as the entry's sentence
reads, although Theorem 3.1 itself assumes n ≥ 5.

## Modelling choices and caveats

1. **Scope.** Theorem 2.1 of the preprint with the failure of Conjecture 1, Theorem 3.1 of the
   preprint, and the consequence of Theorem 3.1 for Conjecture 1 are formalized. Not covered,
   here or in the preprint: Conjecture 1 for n ≥ 5 when 2p − 1 > 1/2 (that is, p > 3/4), and for
   2 ≤ n ≤ 4 when 2p − 1 > 1/√n (for n = 1 the first half of `conjectureThreshold` covers every
   p ≥ 1/2); the failure of the conjecture for codes on fewer than n − 1 qubits or for codes of
   pure states; and Theorem 3.1 for n ≤ 4 or for separate biases above 1/2. The catalogue entry
   lists the conjecture for p > 3/4, pure-state codes and codes on fewer than n − 1 qubits as open.
2. **The counterexamples.** `fiveBitCode` is one code, with mixed states, at n = 5, m = 4,
   p = 3/4. The failing half of `conjectureThreshold` uses flagged codes of the same kind, also
   with mixed states, for every n ≥ 5. The Hamming-distance bounds of Lin and de Wolf (their
   Theorems 2 and 3), which average over the bits, are not affected.
3. **The range of p.** `PointwiseConjecture` quantifies over all real p ≥ 1/2, as Google DeepMind's
   statement does. Lin and de Wolf assume p > 1/2 (in the introduction, Section 1.1; Definition 1
   itself states no condition), and the catalogue entry states no condition.
   Including p = 1/2 changes nothing: there the measurement that outputs a uniformly random word
   errs with probability exactly 1/2 = 2p(1−p). Some lower bound on p is needed to keep the
   question from failing for a trivial reason: at p = 0 every assignment of density operators is a
   code and the bound 2p(1−p) is 0, so the conjecture would demand a measurement that never errs,
   which is impossible already for one bit encoded in zero qubits. The counterexample is at
   p = 3/4, so it refutes the conjecture whether p > 1/2 or p ≥ 1/2 is assumed. For the same
   reason the first half of `ConjectureThreshold` assumes p ≥ 1/2: for p < 1/2 the condition
   2p − 1 ≤ 1/√n always holds, but the conjecture fails trivially (for n ≥ 1).
4. **Success at least 3/4.** A (5, 4, 3/4) code in the sense of `IsQRAC` recovers each bit with
   probability at least 3/4, and that is what `fiveBitCode` asserts. For the code constructed here
   the separate tests recover each bit with probability exactly 3/4 on every word, as in the
   preprint; this is the separate theorem `C24.qubitCode_decodable`, which is not part of the
   compared statement (and does not say that no other test does better).
5. **No infimum.** The value min over Q of max over (x, i) appears as the two facts above, and the
   guaranteed region of Theorem 3.1 as an equivalence for each t. No `sInf`, `iSup` or set of
   vectors is used.
6. **Qubits and bases.** Four qubits are 16 × 16 complex matrices indexed by `Fin 4 → Bool`. The
   code is written on ℂ⁵ ⊕ ℂ⁴ ⊕ ℂ⁴ ⊕ ℂ³ (the index type `Ix`) and moved to `Fin 4 → Bool` by a
   bijection obtained from the equal cardinalities (`Fintype.equivOfCardEq`, which uses choice), so
   the code is not written as an explicit matrix in the computational basis. The theorem only
   asserts that a code exists, and relabelling a basis preserves density operators, measurements,
   success probabilities and errors (`IsPOVM.submatrix`, `trace_submatrix_mul`,
   `bitError_submatrix`). The codes for Theorem 3.1 are written on the index type
   `Fin n ⊕ Fin D ⊕ (Fin g → Fin 2)`, with D = 2^⌊n/2⌋ and g = ⌈n/3⌉, and moved into m ≥ n − 1
   qubits by a bijection, again obtained from the cardinalities, between the m-qubit basis and the
   code's basis together with extra basis vectors (`embed`).
7. **Probabilities.** Probabilities are real parts of traces, and signed biases are differences of
   them. For a positive semidefinite effect and a density operator the trace of the product is a
   real number, so taking the real part loses nothing.
8. **Bits and signs.** The preprint writes the bits 0 and 1 as the signs +1 and −1; the Lean files
   use the same convention (`sgn false = 1`, `sgn true = -1`), and `!x i` is the bit x_i flipped.
   Positions are numbered 0 to 4 instead of 1 to 5, and the cyclic successor j + 1 is taken in
   `Fin 5` (in `Fin n` for the general codes, `nxt j`).
9. **What the lemmas give beyond the compared statements.** Sufficiency in Theorem 3.1 is proved
   for every n, every number of qubits and all b_i > 0 (`guaranteedOn_of_sum_le`), and necessity
   on every number m ≥ n − 1 of qubits (`sum_le_of_guaranteedOn`). `BiasRegion` states only the
   cases of the preprint: n ≥ 5, b_i ≤ 1/2, and codes on any number of qubits or on n − 1 qubits.
10. **Google DeepMind's statement.** Google DeepMind's formalization of Lin and de Wolf's paper
    ([formal-papers-2025 at commit 6ef2753](https://github.com/google-deepmind/formal-papers-2025/tree/6ef2753ce1aa0af97ab518e696ca3cd9f6a75421/arxiv/2506.01903))
    states Conjecture 1 as `QRACWorstCaseBitConjecture` (`Defs.lean`, lines 341–346) and proves it
    only for n = 1 (`qracWorstCaseBitConjecture_one`), where it follows at once from Theorem 3,
    which DeepMind's files also prove. Its `QRAC n m p` (lines 81–89) bundles an encoding
    `encode : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ` with
    `IsDensityMatrix (encode x)` for every x and, for every i, a `POVM Bool (Fin m → Bool)` whose
    `densityProb` on `encode x` at the outcome `x i` is at least p. The conjecture asks, for every
    such code with 1/2 ≤ p, for a `POVM (Fin n → Bool) (Fin m → Bool)` whose `densityProb` on
    `encode x`, summed over the outcomes y with y i ≠ x i, is at most 2 * p * (1 - p) for all x
    and i. Reading `IsDensityMatrix` as positive semidefinite with trace one (as the docstring of
    `QRAC.isDensityMatrix` says), `POVM` as positive semidefinite effects that sum to the identity,
    and `densityProb` as the real part of the trace of effect times state, these match `IsQRAC`
    and `PointwiseConjecture` clause by clause, with the same quantifiers and the same boundary
    p ≥ 1/2. The three notions come from DeepMind's CslibFrontier library, which was not available,
    so these readings were not checked against its definitions and nothing here was compiled
    against DeepMind's declaration. That this repository also refutes `QRACWorstCaseBitConjecture`
    therefore rests on this comparison, not on a Lean proof. A search of the Palomar registry on
    24 December 2026 found no entry concerning this problem.

## How the proofs go

### Theorem 2.1

The construction is Rødgaard's. In this subsection positions are numbered 1 to 5, as in the preprint
(0 to 4 in the Lean files), and bits 0 and 1 are the signs +1 and −1. Write X, Y, Z for the Pauli
matrices and Γ = (X⊗1, Y⊗1, Z⊗X, Z⊗Y, Z⊗Z) (`gam`): five Hermitian involutions of trace zero on two
qubits that anticommute in pairs. The sixteen-dimensional space is ℂ⁵ ⊕ ℂ⁴ ⊕ ℂ⁴ ⊕ ℂ³: a classical
flag, the *Clifford block* on which Γ acts, a pair of qubits, and an unused block.

* **The code.** For a position j and a bit s, the word `special j s` has bit s at j, bit 1 at j + 1
  (cyclically) and bit 0 elsewhere; these are the ten words x(j, s) of the preprint. Its state is
  ½|j⟩⟨j| ⊕ (1 ± Γ_j)/8 ⊕ 0 ⊕ 0, with the sign of s. The flag j reveals every bit except the j-th,
  and the Clifford block carries bit j. Each of the other 22 words is encoded on the pair of qubits
  as T(x₁, x₂, x₃) ⊗ T(x₄, x₅, 0), where T(a, b, c) = (2·1 + aX + bY + cZ)/4 with signs a, b, c.
* **Separate tests.** To read bit i: on flag j, answer the revealed bit if i ≠ j and toss a coin if
  i = j; measure Γ_i on the Clifford block; on the pair of qubits measure X, Y or Z on the first
  qubit for i = 1, 2, 3, and X or Y on the second qubit for i = 4, 5; toss a coin on the unused
  block. Every bit of every word is read with probability exactly 3/4.
* **Lower bound.** Take any measurement Q of the whole word, and let F_y be the block of Q_y on the
  Clifford summand. Add the errors at bit j of the two words special at j, over all five j: ten
  (word, bit) pairs. The flags contribute 5/2 whatever Q is, because the two words special at j
  have the same flag and differ at bit j. The Clifford block contributes
  (1/8) ∑_y (5 Tr F_y − Tr(F_y H_y)), where H_y = ∑_j ±Γ_j with the signs of y. The operator
  1 − H_y/√5 is positive semidefinite, because its coefficient vector has length one, so
  Tr(F_y H_y) ≤ √5 Tr F_y; and ∑_y Tr F_y = 4. Hence the ten errors add up to at least 5 − √5/2,
  and one of them is at least a tenth of that, 1/2 − 1/(4√5).
* **Attainment.** The measurement `best` outputs, on flag j, the revealed bits and a coin for bit j.
  Its effect for the outcome y is (1 + ∑_i ±Γ_i/√5)/32 on the Clifford block and
  (1 + (±X ± Y ± Z)/√3) ⊗ (1 + (±X ± Y)/√2)/32 on the pair of qubits, with the signs of y in both,
  and 1/32 on the unused block, a uniform guess. Its error is 1/2 − 1/(4√5) at bit j of a word
  special at j, 1/4 at the other bits of that word, and 1/2 − 1/(4√3) or 1/2 − 1/(4√2) at the bits
  of the other words, so at most 1/2 − 1/(4√5) everywhere.
* **Conclusion.** 3/8 < 1/2 − 1/(4√5) because 2 < √5. A measurement with error at most 3/8
  everywhere would contradict the lower bound, so the conjecture fails.

### Theorem 3.1 and the thresholds

The construction is again Rødgaard's. In this subsection positions are numbered from 1, and in
formulas a bit stands for its sign (+1 for 0, −1 for 1), so that y_i = ±1.

* **Sufficiency** (`C24.MoreSuff`, `guaranteedOn_of_sum_le`). Let M_i be the separate tests and
  A_i = M_i(0) − M_i(1) their observables. 1 − A_i² is positive semidefinite, because
  1 − A² = 4(PTP + TPT) for the effects P = M(0) and T = M(1). With u_i = t_i/b_i and
  ∑_i u_i² ≤ 1, Rødgaard's measurement is
  Q_y = 2^(−n−1) ((1 + H_y)ᴴ(1 + H_y) + 1 − ∑_i u_i² A_i²), where H_y = ∑_i u_i y_i A_i; it is
  positive semidefinite term by term. The sums of signs over all 2ⁿ words (∑_y y_i = 0,
  ∑_y y_i y_k = 2ⁿ δ_ik, ∑_y y_i y_k y_l = 0) give ∑_y Q_y = 1 and ∑_y y_j Q_y = u_j A_j. So the
  bias of Q at bit i of x is u_i times the signed bias of the test M_i on x, at least
  u_i b_i = t_i. This works on any number of qubits.
* **The codes** (`C24.MoreClifford`, `C24.MoreOrdinary`, `C24.MoreCode`). For n ≥ 5 the code
  extends the five-bit code. The 2n special words have bit s at a position j, bit 1 at its cyclic
  successor and bit 0 elsewhere; their states put mass 1 − b_j on flag j and mass b_j on
  (1 ± Γ_j)/D. Here Γ_1, …, Γ_n are Hermitian involutions of trace zero that anticommute in pairs,
  on D = 2^⌊n/2⌋ dimensions, built one qubit at a time: a family A on d dimensions gives the family
  A_i ⊗ Z, 1 ⊗ X, 1 ⊗ Y on 2d dimensions, starting from X, Y, Z, so 2r + 3 involutions on
  2^(r+1) dimensions. The other words are encoded on g = ⌈n/3⌉ qubits, three bits per qubit, as
  tensor products of the states (1 + v·σ)/2 whose Bloch vectors have entries ±1/2 (0 past the end
  of the word). The test of bit i answers the revealed bit on flag j ≠ i and tosses a coin on
  flag i, measures Γ_i on the Clifford block, and measures the matching Pauli matrix on the qubit
  of bit i. Its signed bias is at least b_i on every word: 1 − b_j ≥ 1/2 ≥ b_i on a word special
  at j ≠ i, b_i on a word special at i, and 1/2 on the other words.
* **The converse** (`C24.MoreConverse`, `converseN`). Let Q be a measurement of the whole word
  with bias at least t_j at bit j of every word, and F_y the block of Q_y on the Clifford summand.
  The biases at bit j of the two words special at j add up to (2b_j/D) ∑_y y_j Tr(F_y Γ_j): the
  flags cancel, because the two words have the same flag and opposite bits at j. With
  α_j = t_j/b_j this gives
  ∑_j α_j² ≤ (1/D) ∑_y Tr(F_y ∑_j α_j y_j Γ_j) ≤ (1/D) ∑_y |α| Tr F_y = |α|, where the middle step
  is the positivity of 1 − (v·Γ)/|v| (`trace_mul_sum_le`) and the last uses ∑_y F_y = 1 on D
  dimensions. So |α|² ≤ |α|, that is, ∑_j (t_j/b_j)² ≤ 1.
* **Fitting in n − 1 qubits** (`card_le`, `embed`, `necessity`). The code lives on
  n + 2^⌊n/2⌋ + 2^⌈n/3⌉ ≤ 2^(n−1) dimensions for n ≥ 5. It moves to any m ≥ n − 1 qubits: extend
  each state by zero and each test by a coin on the new basis vectors. The separate biases stay,
  and every measurement on the larger space compresses to one on the code's space with the same
  errors on the code. Hence a guaranteed t satisfies ∑_i (t_i/b_i)² ≤ 1 already when only codes on
  m qubits are considered (`sum_le_of_guaranteedOn`).
* **The thresholds** (`conjecture_holds`, `conjecture_fails`). The first half applies the
  sufficiency measurement with u_i = 2p − 1, for which ∑_i u_i² = n(2p − 1)² ≤ 1: success at
  least p means signed bias at least 2p − 1, so Q has bias at least (2p − 1)² at every bit, which
  is error at most 2p(1 − p). This uses neither n ≥ 5 nor p > 1/2. The second half applies
  necessity with b_i = 2p − 1 ∈ (0, 1/2]: the code is an (n, m, p) code, and a measurement with
  error at most 2p(1 − p) everywhere would have bias at least (2p − 1)² everywhere, so
  n(2p − 1)² ≤ 1, which contradicts 1/√n < 2p − 1.

### Modules

| Module | Content |
|---|---|
| [Defs](lean/C24/Defs.lean) | the statement of version 1: `IsPOVM`, `IsQRAC`, `bitError`, `PointwiseConjecture`, `FiveBitCode` |
| [Clifford](lean/C24/Clifford.lean) | anticommuting Hermitian involutions A: `1 + v·A` is positive semidefinite when \|v\| ≤ 1, its trace, the trace of a product, sums whose vectors cancel; the Pauli matrices and `gam` |
| [Blocks](lean/C24/Blocks.lean) | the index type `Ix`, the operators `op a b v c w d` = diag a ⊕ b(1 + v·gam) ⊕ c·pair w ⊕ d·1, their positivity and traces, sums over the 32 words, relabelling a basis |
| [Code](lean/C24/Code.lean) | special words, the states `code x` (`code_density`), the separate tests (`test_isPOVM`, `test_success`) |
| [Converse](lean/C24/Converse.lean) | the lower bound for every measurement (`signed_sum_le`, `ten_errors`, `converse`) |
| [Attain](lean/C24/Attain.lean) | the measurement `best` (`best_isPOVM`, `best_error`) |
| [Main](lean/C24/Main.lean) | the code on four qubits (`qubitCode`), `fiveBitCode`, `pointwiseConjecture_false` |
| [DefsMore](lean/C24/DefsMore.lean) | re-exports the statements of version 2 (`bias`, `HasSeparateBiases`, `GuaranteedOn`, `Guaranteed`, `BiasRegion`, `PointwiseConjectureAt`, `ConjectureThreshold`), which are at the end of Defs |
| [MoreSigns](lean/C24/MoreSigns.lean) | sums of signs over all words of length n; the bias as a signed sum (`bias_eq_sum`); the signed bias of a test (`signedBias_eq`) |
| [MoreSuff](lean/C24/MoreSuff.lean) | sufficiency: Rødgaard's measurement `joint` (`one_sub_obs_sq`, `joint_posSemidef`, `joint_isPOVM`, `joint_bias`, `sufficiency`) |
| [MoreOrdinary](lean/C24/MoreOrdinary.lean) | tensor products `piKron` of one-qubit matrices (adapted from Brett Kuprel's own library, see [Credits](#credits)); the states of the ordinary words and their tests (`ordState_density`, `ordTest_bias`) |
| [MoreClifford](lean/C24/MoreClifford.lean) | n anticommuting involutions on 2^⌊n/2⌋ dimensions (`exists_clifford_n`); the operator inequality of the converse (`trace_mul_sum_le`) |
| [MoreCode](lean/C24/MoreCode.lean) | special words for n bits, the flagged code (`codeN_density`) and its separate tests (`testN_isPOVM`, `testN_bias`) |
| [MoreConverse](lean/C24/MoreConverse.lean) | the converse for the flagged code (`two_biases`, `converseN`); moving a code to more qubits (`embed`) |
| [MoreAssembly](lean/C24/MoreAssembly.lean) | the dimension count (`card_le`); both directions of Theorem 3.1 (`guaranteedOn_of_sum_le`, `necessity`, `sum_le_of_guaranteedOn`); the thresholds (`conjecture_holds`, `conjecture_fails`) |
| [MainMore](lean/C24/MainMore.lean) | `biasRegion`, `conjectureThreshold`, `pointwiseConjecture_iff` |
| [Challenge](lean/Challenge.lean) | the definitions of Defs and the five theorems with `sorry`; imports only Mathlib |
| [Solution](lean/Solution.lean) | imports Main and MainMore, which prove the five theorems |

### Compared with the preprint

For Theorem 2.1:

* The preprint averages the biases 1 − 2L over the ten pairs and shows that the mean is at most
  1/(2√5) < 1/4. The Lean proof adds the ten errors instead (at least 5 − √5/2), which is the same
  inequality.
* The preprint obtains H_y ≤ √5 from H_y² = 5. The Lean proof uses that 1 + v·Γ is positive
  semidefinite for the unit vector v = −y/√5 (`bloch_posSemidef`), which rests on (v·Γ)² = |v|².
* One positivity lemma (`op_posSemidef`) covers every state and every effect, including the states
  T ⊗ T.
* The preprint splits ℂ¹⁶ into blocks. The Lean files work on the index type `Ix` and move to four
  qubits by a bijection of the bases (caveat 6).

For Theorem 3.1:

* The preprint notes that the observables A_i are Hermitian contractions and that 1 − ∑ u_i² A_i²
  is positive. The Lean proof derives the positivity of 1 − A_i² from 1 − A² = 4(PTP + TPT).
* The preprint writes (I + H_y)². The Lean file writes (1 + H_y)ᴴ(1 + H_y), which is the same
  operator because H_y is Hermitian, and is positive by its form.
* The preprint takes Jordan–Wigner strings (two generators per qubit, and the product of all Z for
  odd n). The Lean proof builds the family recursively (A_i ⊗ Z, 1 ⊗ X, 1 ⊗ Y), with the same
  number of involutions in the same dimension.
* The preprint averages the two biases at each position and bounds the signed sum by squaring it.
  The Lean proof adds the two biases and uses the positivity of 1 − (v·Γ)/|v|, as for Theorem 2.1.
* The preprint notes that the code fits in n − 1 qubits. The Lean proof checks the dimension count
  and moves the code into any m ≥ n − 1 qubits by an explicit embedding (`embed`).

## How to check it

With Lean 4.37.1 (through [elan](https://github.com/leanprover/elan); `lean/lean-toolchain` selects
it), run in `lean/`:

```sh
lake exe cache get   # fetch the prebuilt Mathlib v4.37.1
lake build           # build C24, Challenge and Solution
lake comparator --config comparator.json   # compare Solution with Challenge
```

`lake-manifest.json` pins Mathlib at tag v4.37.1 (commit `58f6e1ab`), the revision of the Palomar
template. `lake comparator` checks that the five theorems of Challenge.lean are proved by
Solution.lean with the same statements, that the definitions they use are the same on both sides,
and that the proofs use no axiom other than `propext`, `Quot.sound` and `Classical.choice`. It needs
bubblewrap (`bwrap`) for its sandbox. The Palomar template's `scripts/verify-comparator.sh` runs it
with the independent kernels that ship with the toolchain (NanoDa and con-ron), as Palomar does.

Without lake, [lean/build.sh](lean/build.sh) compiles every module with plain `lean` against a
prebuilt Mathlib v4.37.1, with warnings as errors (Challenge.lean may only warn about its five
`sorry`). It then prints the axioms of the five compared theorems and of 34 results they rest on,
fails if any axiom other than `propext`, `Classical.choice` and `Quot.sound` appears, and replays
every module in Lean's kernel with `leanchecker`. Set `LEAN` to a Lean 4.37.1 binary and `PKG` to a
directory of built lake packages; the defaults are paths on the machine where the proof was
checked. build.sh itself has so far been run only with stub binaries, to test its control flow;
the records in output/ come from wrapper scripts that run the same steps.

What was run on this version, and recorded in [output/](output):

* [output/build.txt](output/build.txt): every module compiled with Lean 4.37.1 in dependency order,
  with warnings as errors except in Challenge.lean, whose only output is its five warnings
  "declaration uses `sorry`".
* [output/axioms.txt](output/axioms.txt): the axioms of the five compared theorems and of 34
  results they rest on, all `propext`, `Classical.choice` and `Quot.sound`.
* [output/replay.txt](output/replay.txt): the report of the clean-room run that produced both
  records, on fresh copies of the 18 files (identical SHA-256 hashes): a scan for forbidden
  constructs, a strict build of every module, the axioms, and a replay of all 18 modules in Lean's
  kernel with `leanchecker` 4.37.1, which passed.

The run used local wrapper scripts, which call the same `lean` and `leanchecker` binaries, against
the same Mathlib build, with the same options as build.sh. Lake was not used, and
`lake comparator` has not been run locally; Palomar's mechanical verification runs Comparator,
Lean's kernel and the independent kernel con-ron.

Version 1 was first written for Lean 4.33.0, and that version passed an audit by a separate Claude
agent (no human took part): a clean build with warnings as errors, the same axioms, a `leanchecker`
replay of every module, and a review of the statement against the sources. It was then ported to
Lean 4.37.1 and the module system. The port changed no definition and no theorem statement. Outside
proofs it changed only the module headers (`module`, `public import`,
`@[expose] public noncomputable section`) and docstrings; inside proofs it replaced four lemma names
that Lean 4.37.1 deprecates (`if_pos`, `if_neg`, `if_true`, `if_false`) by their successors
(`ite_eq_left`, `ite_eq_right`, `ite_true`, `ite_false`). For version 1, the constants that the two
theorems depend on, printed in the environments of Challenge.lean and of Solution.lean, agreed
apart from the internal names of anonymous instance arguments. Version 2 was written directly for
Lean 4.37.1. Its definitions are at the end of C24/Defs.lean, after those of version 1 and in the same order as
in Challenge.lean, so that Lean gives the auxiliary proofs inside them the same names in both files
(a separate statement file made Palomar's preflight reject the first version-2 commit). A script
checked that the definitions are copied byte for byte, and their fully elaborated forms
(`set_option pp.all true`) were compared and found identical, auxiliary names included. Only
Comparator's check is binding.

The `lean/` directory follows the layout of the [Palomar](https://palomar-registry.org) registry:
Challenge.lean, Solution.lean, [comparator.json](lean/comparator.json) and
[formalization.yaml](lean/formalization.yaml), which records the sources, the authorship and the
AI use.

## Credits

* The question is Conjecture 1 of H.-H. Lin and R. de Wolf, "Getting almost all the bits from a
  quantum random access code", arXiv:2506.01903 (version 1, 2025, licensed CC BY 4.0; on
  24 December 2026 it was the only version on arXiv, and arXiv listed no journal reference).
* The counterexample, Theorem 3.1 and their proofs are due to R. B. Rødgaard (Rico Brinch
  Rødgaard, ORCID 0009-0007-6509-2208), "A counterexample to the pointwise decoding conjecture for
  quantum random access codes", GitHub preprint of 15 December 2026
  ([PDF at commit 0374dd4](https://github.com/FSD-roedgaard/fsd-research/blob/0374dd45f23959222b0469d307cbab23ee851732/papers/pointwise-qrac/main.pdf),
  Theorems 2.1 and 3.1), not peer reviewed. The preprint states that its author directed the
  research and that OpenAI's ChatGPT and Codex contributed extensively, including to the flagged
  encoding and its converse. The codes, the separate tests, the converses and the measurements
  formalized here are taken from the preprint. The preprint's repository also holds the author's
  computational checks of the five-bit example
  ([papers/pointwise-qrac/checks at the same commit](https://github.com/FSD-roedgaard/fsd-research/tree/0374dd45f23959222b0469d307cbab23ee851732/papers/pointwise-qrac/checks)):
  exact integer arithmetic (`qrac_exact.py`), three negative controls (`Controls.py`), a
  floating-point NumPy implementation (`full_matrix.py`) and their expected output. The folder,
  inspected on 24 December 2026, contains no Lean files. This formalization neither uses nor
  depends on these checks.
* Google DeepMind's formal-papers-2025 project stated Conjecture 1 in Lean; `PointwiseConjecture`
  follows its boundary p ≥ 1/2.
* The Open Quantum Problems catalogue lists the question as entry C24, and records the consequence
  of Theorem 3.1 for Conjecture 1 that `ConjectureThreshold` states.
* The tensor-product lemmas of [C24/MoreOrdinary.lean](lean/C24/MoreOrdinary.lean) (`piKron` and
  its algebra) are adapted from `lean/math/ManyBitPauli.lean` in Brett Kuprel's own Lean library
  [Kuprel/quantum](https://github.com/Kuprel/quantum), as comments in that file say.

## How this was made

Anthropic's Claude, working in Claude Code, wrote this repository under the direction of Brett
Kuprel, on 24 and 25 December 2026: the Lean statements, the proofs, the Challenge and Solution
files, build.sh, `.github/workflows/palomar-preflight.yml`, the records in output/, the README and
the metadata (the licence is the standard Apache text).

Version 1 (24 December 2026): a coordinating Claude session wrote the statement (C24/Defs.lean)
before any proof. Separate agents then reviewed the statement against the sources, wrote the proof
against the fixed statement file, audited that version, ported it to Lean 4.37.1 and the module
system, and wrote these documents. The statement, its review, the proof and the audit used the
model claude-opus-5-6; the port and the documents used claude-opus-5-5. Before submission, agents
rebuilt the ported files from scratch and replayed every module with `leanchecker`, and rehearsed
Palomar's editorial review against its published policy; an agent using claude-opus-5-5 then
revised the README, the metadata and output/ in response, without changing any Lean file.

Version 2 (25 December 2026) used the model claude-opus-5-5 throughout. One agent stated the
remaining results (now at the end of C24/Defs.lean) and proved them in new modules, without
changing any definition or statement of version 1. Unlike the statement of version 1, these
statements were written by the agent that proved them; a separate agent then reviewed them against
the preprint, the paper of Lin and de Wolf and the catalogue entry, with compiled sanity checks,
and found them faithful. A packaging agent added them to Challenge.lean, Solution.lean and
comparator.json, corrected the docstrings of version 1 that said Theorem 3.1 was not formalized,
extended build.sh, ran the clean-room build and kernel replay recorded in output/, and revised this
README and the metadata.

The agents compiled only through wrapper scripts, and the rules of the work forbade `sorry`, added
axioms, `native_decide` and any change to a fixed statement. No human expert has reviewed the
statements, the proofs or the documents. Brett Kuprel is the human author and maintainer.
[formalization.yaml](lean/formalization.yaml) records the sources, the authorship and the AI use.

## License

[Apache License 2.0](LICENSE), for this repository. The cited papers keep their own licences.
