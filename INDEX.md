# Statement and evidence index

## Domain and claims

For each n ≥ 0 take a permutation of 1,…,n with no adjacent rise x,y followed in order by z,t with z < x < y < t. Let k count the right-to-left minima. Old nonroot labels go up one. With the root fixed, either adjoin a first leaf 1 or place exactly the j consecutive root branches starting at a under a new vertex 1 in their former place, where 1 ≤ j ≤ k and 1 ≤ a ≤ k−j+1. Theorem 1 recovers precisely the corresponding output under the given bijection and the unique inverse parent and key of every nonempty avoider. Empty input has only leaf growth and no parent.

| Statement | Lean sources and principal checks |
|---|---|
| Pattern, records, minimum split and direct tests | [Split](lean/Split.lean), [Records](lean/Records.lean), [Word](lean/Word.lean). Bad uses list factors with the first two positions adjacent. Word.forward and Word.inverse depend only on these word-side modules. |
| Cut balance and Lemma 2 | [Forest](lean/Forest.lean), [Separation](lean/Separation.lean). cut_length_eq_weight, separation_by_signature. |
| Lemma 3, correction on actual letters | [Correction](lean/Correction.lean), [Transport](lean/Transport.lean), [Parent](lean/Parent.lean), [Branch](lean/Branch.lean), [Pairs](lean/Pairs.lean). Codes and tree operations occur only in proofs and reference checks. |
| Three original branches and inverse | [BranchCases](lean/BranchCases.lean), [BranchExact](lean/BranchExact.lean), [BranchRank](lean/BranchRank.lean), [BranchBridge](lean/BranchBridge.lean). Theta, theta_iff, theta_inverse_iff, rank_otherwise and psi_iff_original. The inverse is characterized relationally with reverseTransport. The final inverse case uses the complement explained on page 4. |
| Labelled split and existence and uniqueness in both directions | [PsiData](lean/PsiData.lean), [PsiForward](lean/PsiForward.lean), [PsiRestore](lean/PsiRestore.lean), [PsiInverse](lean/PsiInverse.lean), [PsiStandard](lean/PsiStandard.lean), [PsiChecks](lean/PsiChecks.lean), [PsiLabel](lean/PsiLabel.lean). standard_forward, standard_inverse, Psi.initial, original_forward and original_onto. Corresponds uses actual root 1 and sentinel n+1, shifting nonroot ranks by one. |
| Lemma 4 including both thresholds | [Marks](lean/Marks.lean), [Bridge](lean/Bridge.lean), [MinCut](lean/MinCut.lean), [Contrib](lean/Contrib.lean), [Weight](lean/Weight.lean), [Interface](lean/Interface.lean), [Align](lean/Align.lean), [Step](lean/Step.lean). P32.Result.position in [Edge](lean/Edge.lean) supplies the induction with no representation hypothesis. |
| Specified operation, inverse, and all legal keys | [Growth](lean/Growth.lean), [Relabel](lean/Relabel.lean), [Signature](lean/Signature.lean), [Shift](lean/Shift.lean), [Edge](lean/Edge.lean). P32.Result.conjugacy, direct_growth, direct_parent, empty_cases. [Claim](lean/Claim.lean) type-checks the operation range and both directions and connects the output to the branch-based Original relation. |
| Label distribution and distinctness | [Multiplicity](lean/Multiplicity.lean). forward_distribution, child_multiplicity, empty_distribution. For i = 1,…,k there are i children with label i, one further child has label k+1. |
| Prefix rejection | [Filters](lean/Filters.lean). forward_survives and inverse_survives apply at every next position of a fully accepted order. |

The full statement [P32.Canonical](lean/Canonical.lean) uses the original recursive relation, a unique forest shared by all keys, and a unique avoiding preimage after every move. The proof is P32.word_rule. The main operations are checked again in Claim.lean. The executable examples cover both rows in the paper, and the four-label calculation checks the inverse branch issue.

## Implementation boundary

The input and trial order are the only words used by [direct.py](tests/direct.py). The initial interval supplies a width and starting minimum. A descending record scan updates this minimum using the local nontops in the following block. Each pair of positions supplies a signed contribution. Matching old marks uses a running difference. The one-sided sum for mark 2 gives the new interval start. [select_word.py](tests/select_word.py) also tracks an unused set, a tentative prefix and the last tried value. Neither implementation reads the reference computation. In particular neither needs a tree, a merge stack, a history, or a rank among avoiders.

[Audit](lean/Audit.lean) queries every explicitly named source definition and theorem of the library. Generated auxiliary constants and anonymous examples are covered by module replay. The allowed transitive axioms are propext, Quot.sound and Classical.choice. Full declaration outputs are compared byte for byte between builds. Independent statement checks target the main results in Claim.lean. The Python loops, resource bounds and bibliographical interpretation are outside the Lean proof.

The [reference examples](tests/reference.log) distinguish last-rank extension, omission of correction at 1243 and 1423, and swapping two keys together with their inverses. The two implementations are checked against the separate oracle on 3,893 edges with child length at most seven, including both directions. This finite check supplements the unrestricted proof.

## References and scope

* [Beaton and Britt, v2](https://arxiv.org/abs/2612.16039v2), equation (3), Definitions 3–7 and §6.1. The individual forward and inverse keys refine the direct succession question. The separate statistics conjecture is outside the claim.
* [He, v1.0](https://github.com/eli3360593302-hue/published-preprints/tree/9f80b1ddcb3cdb6ec0ef52d94fd6ecf01cbf8903/papers/n1212-direct-callan-execution/v1.0), Theorems 1–3. Final ranks at 123 give four extensions. The specified root moves give seven. The actual-letter convention is used for the proof.
* [Six statistics on powered Catalan objects](https://github.com/Kazeshima/solved-problems/tree/66356f42da49b607c03d789658cc5fc80afdb701/problems/lin-fu-powered-catalan), Theorem 2(1). Summing out right maxima and the matching right minima and shifting the least ascent top d to d−1 gives the five-statistic specialization. With no ascent d=n+1, including d=1 for the empty word. Further summation gives the k-distribution. A permutation of the keys within a row preserves every child statistic as a multiset.
