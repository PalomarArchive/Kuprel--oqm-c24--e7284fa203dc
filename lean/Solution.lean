module

public import C24.Main

/-!
# Solution: the pointwise decoding conjecture for quantum random access codes is false (OQM C24)

The theorems `C24.fiveBitCode` and `C24.pointwiseConjecture_false` of `Challenge.lean` are proved
in `C24/Main.lean`, from the definitions of `C24/Defs.lean`, which are those of `Challenge.lean`.
Comparator checks that the two statements and the definitions they use agree, and that the proofs
use no axioms other than `propext`, `Quot.sound` and `Classical.choice`.
-/
