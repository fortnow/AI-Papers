# What Lean verifies about `NC1-elementary.tex`

Seven Lean files extend `NC1.lean` towards the proof of NEXP ⊄ NC¹/poly in `NC1-elementary.tex`. They were written against the 19-page version of 26 December 2026; line numbers refer to it. The 21-page version of the same day adds a section on this formalization and adopts the points listed below. In the repository [fortnow/ai-papers](https://github.com/fortnow/ai-papers) the paper is `nexp-nc1-direct-proof.tex` and this folder is `nexp-nc1-lean`. None of them changes `NC1.lean`. Lemma numbers are the paper's: Section 4 has Definition 4.1, then Lemma 4.2 (short exposing maps), 4.3 (reducing), 4.4 (dividing a function), 4.5 (referee identity).

| File | Lines | Covers |
| --- | --- | --- |
| `NC1Elementary.lean` | 712 | First ingredients of Sections 2, 3, 4, 5, 7 |
| `NC1Summation.lean` | 1629 | Section 3, Lemma 2.2 |
| `NC1Referee4.lean` | 2517 | Section 4 |
| `NC1Splitting.lean` | 2206 | Section 5, Lemma 5.1 |
| `NC1Level.lean` | 2316 | Sections 2.1, 6, 7, Lemma 2.1, Proposition 7.1 |
| `NC1Classical.lean` | 2084 | Lemma 2.5, Section 2.3, appendix |
| `NC1Bridge.lean` | 655 | Joins the files above: Lemma 4.2 ⇒ 4.5 ⇒ 5.1 ⇒ (with the step of 7.1) Lemma 2.1 ⇒ skeleton |

**Theorem 1.1 is not formalized.** No file states it about Turing machines and circuits. What exists is a chain of kernel-checked implications that reduces Sections 3-7 to two unproved statements:

- `Bridge.ShortLemma`: Lemma 4.2 (short exposing maps).
- `Level.LevelStep`: the inductive step of Proposition 7.1.

`Bridge.lemmaA_of_short_and_step` proves Lemma 2.1 from these two. `Bridge.contradiction` then derives a contradiction from them together with three hypotheses about machines (Lemma 2.5, the shallow witnesses of Step 1, and the running time of the machine N), for an abstract machine model. `NC1Bridge.lean` imports the five agent-written files and changes none of their statements.

## Status of each item of the paper

| Item | Status | Main declarations |
| --- | --- | --- |
| Lemma 2.1, protocols for shallow circuits | **Proved from Lemma 4.2 and the inductive step of Proposition 7.1** (`Bridge.lemmaA_of_short_and_step`). Protocol trees, cost and unfolding a shallow formula into a tower are formalized. | `Level.LemmaA`, `Bridge.lemmaA_of_short_and_step`, `Level.lemmaA_of_step`, `trivial_cost` |
| Lemma 2.2, summation | **Proved without the running time.** The recursion with the paper's sizes exists at every level and computes Σ_λ Π_i X_i. Includes existence of the sets W_λ, the selectors and the swap strings, and the invariant for all three families of calls. Cost only as an abstract recurrence (bound 2K³ · local work). | `Summation.lemmaB`, `paper_recursion`, `Solved.correct`, `indexSets`, `selectorFamily`, `swapStrings`, `Node.children_invariant`, `cost_closed` |
| Lemma 2.3, hierarchy | **Lower bound only, abstract machines.** The diagonal language is defined and no machine decides it within the time bound. Membership in NTIME(2^h) is not formalized. | `Classical.Hierarchy.unary_hierarchy`, `interior_time`, `endpoint_time` |
| Lemma 2.4, easy witnesses | **Ingredients only.** Multilinear extension, degree-2 curve, agreement count, design, hybrid step, parameter arithmetic. | `Classical.EasyWitness.*`, `Elementary.majority` |
| Lemma 2.5, local conditions | **Core proved.** The sorting network as described sorts every input and only rearranges records; the memory check on the sorted log is equivalent to correct reads; records passing all checks exist iff an accepting computation exists (one tape). Compilation into templates is not formalized. | `Classical.Sorting.network_sorts`, `network_spec`, `Memory.check_iff`, `records_iff`, `Templates.chain` |
| Section 2.3, proof of Theorem 1.1 | **Skeleton, with Lemma 2.1 plugged in.** A contradiction from Lemma 4.2, the step of Proposition 7.1, Lemma 2.5, the shallow witnesses and the machine's running time. Timing inequalities proved with explicit thresholds. | `Bridge.contradiction`, `Bridge.protocol_of_lemmaA`, `Skeleton.theorem_one`, `Timing.N_time`, `blocks_large`, `blocks_fail` |
| Lemma 4.2, short exposing maps | **Not proved.** Checked: Leibniz identity, Step 2 algebra and parity claims, a one-pair Chernoff count, Step 3 iteration with Step 2 as a black box, the determinant step (in `NC1.lean`). Missing: visibility and degree bounds in Step 1, existence of the families in Step 2, sections, the final induction. | `Referee4.step2_poly`, `family_parity`, `chernoff_pairs`, `step3_iterate` |
| Lemma 4.3, exposing ⇒ reducing | **Proved in full**, including the code (greedy in place of random). | `Referee4.Exposing.reducing`, `code_exists` |
| Lemma 4.4, dividing a function | **Proved in full**, for arbitrary Ω. | `Referee4.divide`, `term_mem`, `divide_products` |
| Lemma 4.5, referee identity | **Proved from Lemma 4.2**, in the asymptotic form that Lemma 5.1 uses: the running maximum of γ, padding of bounded lengths, l = ⌊log₂ n⁴⌋+1, k = 18g²l², and all bounds n^{o(1)}. | `Bridge.refereeLemma_of_short`, `maps_of_short`, `refereeLemma_of_maps`, `refereeIdentity_of_reducing`, `Referee4.referee_of_short` |
| Lemma 5.1, simultaneous splitting | **Proved from Lemma 4.2**, in asymptotic form, and transferred to the form Section 7 uses (cube, variable views, earlier transcript). | `Splitting.simultaneous_splitting`, `Bridge.splitLemma_of_short`, `Bridge.splitLemma_of_splitting` |
| Lemma 6.1, matching identity | **Proved** (`NC1.lean`), and expanded into the form used in Section 7. | `Matching.matching`, `Level.Isolate.exists_G_expanded` |
| Proposition 7.1, level protocol | **Conditional.** Bottom level from Lemma 5.1; every ingredient of the inductive step proved separately (isolating a gate, first sum public, projected teams, sharing outputs); all cost arithmetic proved. The assembled inductive step is the hypothesis `LevelStep`: the label construction and the bookkeeping of all calls are missing. | `Level.PropLevel`, `LevelStep`, `level_bottom`, `level_step`, `Isolate.isolate_expanded`, `first_sum_public`, `gate_shared`, `Cost.*` |

## What stands between this and a formal proof of Theorem 1.1

1. Lemma 4.2 (`Bridge.ShortLemma`).
2. The inductive step of Proposition 7.1 (`Level.LevelStep`): the label construction and the bookkeeping of all calls. Its ingredients are proved separately in `NC1Level.lean`.
3. The three machine hypotheses of `Bridge.contradiction`: `encode` (Lemma 2.5 as a statement about computations), `easy` (Step 1, with Lemma 2.4), `machine` (Steps 2-3). The last one hides one piece of mathematics that is not about machines: the counting identity of Step 2, which turns the guessed protocol trees into a sum Σ_λ Π_i X_i with X_i independent of block i, to which Lemma 2.2 applies. `Summation.lemmaB` is not connected to anything else.

## How the statements were checked against the paper

Second reading, 26 December 2026, by Claude; no human check. Only statements matter here, since the kernel checks the proofs. After the bridges, the statements a reader must trust are few:

| Lean statement | Paper | Reading |
| --- | --- | --- |
| `Bridge.ShortLemma` | Lemma 4.2 | Bilinear map by coefficients on two N-bit inputs, γ ≥ 1 integer; for every ε, γ ≤ N^ε and at most N^{1+ε} outputs for large N. |
| `Referee4.Exposing`, `Reducing`, `Vis`, `Low`, `Det`, `Poly` | Definition 4.1, l. 500-508 | Exact. (1−1/g)\|S\| is taken as its integer part, which is the same condition on an integer degree. |
| `Level.LevelStep`, `LevelAt`, `PropLevel`, `Tower`, `Sees`, `Shared`, `Published` | Proposition 7.1, l. 911-938 | As in the paper, with one generalization: a `Tower` may share arguments between gates (layered circuit). So `LevelStep` asks slightly more than the paper proves in words; the paper's argument does not use that the tower is a tree. |
| `Level.LemmaA`, `Blocks`, `PTree`, `HasCost` | Section 2.1, Lemma 2.1 | Exact, with the circuit unfolded to a formula of the same depth and "depth ≤ a log n" written as 2^D ≤ n^a for integer a. |
| `Summation.lemmaB`, `Node`, `Solved` | Lemma 2.2, Section 3 | The recursion is the paper's (pairing, three families, convolution minus correction). No running time. Any commutative ring. |
| `Bridge.contradiction` | Section 2.3 | Abstract machines. `valid` is an arbitrary predicate on labelings; the three machine hypotheses are stated in terms of it. |

Statements that no longer need to be trusted, because they are now derived and not assumed: `Splitting.RefereeLemma`, `Splitting.SimultaneousSplitting`, `Level.SplitLemma`, `Bridge.ReducingMaps`. The bridges went through without changing any agent's statement. Two small adjustments were needed on the way and are worth knowing:

- Lemma 4.4 needs kλ < 2^l strictly, so the bridge takes l = ⌊log₂ n⁴⌋ + 1 where the paper writes ⌈4 log n⌉. The reducing maps are needed only for lengths λ₀ ≥ 1.
- Lemma 5.1 is applied in Section 7 to players whose views include a transcript published by others. The bridge realizes this by letting the map α_p of the Setting record the player's variables and the transcript values. This confirms that the lemma as stated covers that use.

## Points about the paper found while formalizing

No false statement was found. These need a change of wording or an explicit hypothesis.

- **Section 5, Setting (l. 756-759).** Publishing a polynomial "costs Q bits". With Q ≥ n^δ that contradicts the m·n^{o(1)} bound of Lemma 5.1. The proof has only M_*+1 fixed players publish; the Setting should say so.
- **Lemma 4.5 (l. 722-727).** "For 1 ≤ λ ≤ n² there are k = n^{o(1)}" leaves the dependence of k on λ open. Lemma 5.1 uses it at changing lengths and needs one bound on all k. The proof gives k independent of λ.
- **Lemma 4.2, Step 2, claim (i) (l. 615).** As worded it does not say that different pairs (a, χ) give different sets. That is used twice. It follows from the preceding sentence.
- **Definition 4.1.** γ and g must be integers ≥ 1.
- **Section 7 (l. 1042-1045).** Lemma 5.1 is applied with views that include a transcript published by other players. This is covered because the maps α_p of the Setting are arbitrary, but the text should say it.
- **Proposition 7.1 (l. 931-938).** The statement does not say that the tree, m and H are those of l. 911-917, nor that one list Ψ serves all gates of a level. Exactly q^{1+κR²} players are used and the surplus dropped.
- **Step 2 of Section 2.3 (l. 291, 320).** 1024·k¹⁰·b ≤ M is false at n = 2^64 (`blocks_fail`) and proved from n ≥ 2^96 (`blocks_large`). It is not monotone in n, since k jumps. "Large h" is very large.
- **Minor.** "Fewer than JR" (l. 973) is ≤ J(R−1). Adding Y−b needs R ≥ 2. The bound for row 2 of the cost table via n^{ηR+2ξ/R} (l. 1074, 1079) fails for R = 2 and holds for R ≥ 3. "(set bit n to zero)" in the sorting network (l. 249-251) must be read as: every block of the last merge is ascending.

## Smaller points

From the agents' reports; none affects correctness. The 21-page version adopts these as well. Line numbers are those of the 19-page version.

- **Section 3.** β ≥ 1 is used (l. 417-436) and never stated in "Instances". Splitting off an r-bit prefix needs r ≤ l; this follows from the invariant, which is therefore needed for the recursion to exist, not only for its cost. The bound "≤ 2^{Kl}" in "Pairing" needs K ≥ 2. Indices with zero factors (C₁ = C₂ in the third family, padded indices) have no natural set S_λ; any set works. For the local work to be one polynomial at every level the index length must stay polynomially bounded; it grows by at most 128 per level, to at most K⁷b ≤ M.
- **Lemma 4.4.** Bilinearity is used only for B, in case (3). That case needs |S′| ≥ g|T′|, which follows from |S′| ≥ |S| ≥ 3g|T|.
- **Lemma 4.2, Step 3.** d′+1 = (2N)^{128⌈log q⌉}(d+1) is an upper bound on the iterate of d ↦ 2Nd+1, not an equality. Goodness is monotone in d.
- **Lemma 5.1.** It allows m = 0 while Lemma 4.5 needs λ ≥ 1 (trivial case). The Setting uses silently that atoms are 𝔽₂-valued (so a set of atoms evaluates multiplicatively) and that Ω is finite (for 𝒟(p,Ψ) = 𝒟(p)𝒟(Ψ)).
- **Step 2 of Section 2.3.** b ≤ 4√n needs n > 2^20 (`Timing.b_le`).
- **Lemma 2.3.** T(h) < 1 for some small h; harmless inside O(T(h)).

## Reproducing

```
lake exe cache get
lake build
lake env lean -DwarningAsError=true NC1Summation.lean     (and likewise the other files)
lake env leanchecker -v NC1Summation
```

Toolchain and mathlib revision are those pinned by `lean-toolchain` and `lake-manifest.json`. `lakefile.toml` lists the seven new libraries. The run of 26 December 2026 on Linux is in `NC1Elementary-verification.txt`: all eight modules build, no errors, no warnings, no `sorry`, kernel replay passes for each, and the 136 printed theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## Caveats

All seven files were written by Claude (Fable 5.2), five of them by parallel agents in about an hour each, and none has had human review. A kernel check certifies proofs, not that a Lean statement says what the paper's lemma says; the table above is one AI reading, not a referee's. Each file's header and docstrings list its modelling choices and every deviation from the paper's proof.
