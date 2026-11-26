Run polynomials of strictly flattened Fubini rankings
Lean 4.19.0 • Mathlib v4.19.0

BUILD
With elan, Lake and Git installed, open this directory and run

    lake update
    lake exe cache get
    lake build

The package entry point is StrictlyFlattened.lean. To replay the proof files
against an already compiled Mathlib checkout without fetching dependencies,
use Python 3 and the matching Lean executable:

    python check.py --mathlib PATH_TO_MATHLIB --lean PATH_TO_LEAN

The offline command is the replay used for the supplied verification log.
It compiles fresh copies in a temporary directory, treats warnings as errors,
prints source hashes and checks the printed theorem axioms. Its permitted
axioms are propext, Classical.choice and Quot.sound. The repository includes
neither compiled project objects nor Mathlib's dependency cache.

OBJECTS AND CONVENTIONS
The full word starts at the unique minimum 0. A word w in the Lean statements
is the remaining suffix. heads 0 w lists the letters at the weak descents,
so its length k is one less than the number of maximal strict runs.
The list ns encodes the strictly positive suffix multiplicities aᵢ by
ns[i] = aᵢ − 1. The symbol hasContent in RankCount tests the actual counts of
the letters 1,...,ns.length in the suffix.

PROOFS
Blocks       Characterization by run heads, canonical parsing and reconstruction,
             exact support 2*k ≤ d for a positive packed suffix of length d.
Alphabet     Duplicate-free enumeration of the actual words on an ordered
             positive alphabet. An identity in every commutative ring for
             their letter weights and run weights (Lemma 2.1 / Section 3).
Content      Multivariate coefficient extraction via a tower of ordinary
             polynomial rings; the general fixed-content recurrence (4.1).
RankCount    fixed_content_count identifies that recurrence directly with
             the sum over the words having the specified multiplicities.
             worked_polynomial recovers 256*t^3 + 113*t^4 + 3*t^5.
Rows         Every composition of the given length occurs exactly once;
             summing the fixed-content enumerators gives the first recurrence
             in Theorem 6.1. The second, scalar recurrence is a paper result.
Stability    The imaginary-part and factorization argument in Theorem 4.2.
             The Poisson transform, the specialization at x=0, and the full
             real-rootedness theorem have not been mechanized.
Layers       One- and two-addition identities on finite levels, equation (13),
             and the algebraic identity for the three normalization factors.
PartitionModel
             The concrete inverse-descent-weighted set-partition version of
             the signed sum and variance equivalence. The identification of
             that model with packed words by standardization is in the paper.
Peak         The no-return implication from uniform log-ratio error bounds,
             a decreasing comparison function, and a sufficiently deep drop.

The fixed-content endpoint formula, the asymptotic estimates in Section 6,
and the Stirling-permutation results use manuscript proofs. The open
length-row unimodality and log-concavity questions are not Lean theorems.
