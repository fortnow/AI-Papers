# AI Papers

Papers, expositions and commentary by Lance Fortnow, prepared with AI.

Each `.tex` file is self-contained and compiles with `pdflatex`.

## Proof Explainer

- [Proof Explainer](https://fortnow.github.io/proof-explainer/)

Explanations, written by Claude, of the main proofs in theoretical computer science papers,
with a link to submit a paper of your own.

## Results by year

- [A Sampling of 2026 Results](2026-results.md)
- [A Sampling of 2027 Results](2027-results.md) (placeholder)

Tables of notable results in complexity, algorithms and mathematics, with links to papers
and blog posts.

## Research papers

| Paper | PDF | LaTeX source |
|---|---|---|
| How Many Parallel Rounds Does an Adaptive Random Self-Reduction Need? | [PDF](rsr-parallel-rounds.pdf) | [tex](rsr-parallel-rounds.tex) |

Feigenbaum and Fortnow (1993) showed that the polynomial hierarchy collapses if an NP-complete
set has a nonadaptive random self-reduction, or an adaptive one with O(log n) queries. This
paper counts parallel rounds. If the rounds of an adaptive random self-reduction for an
NP-complete set have widths b_1, ..., b_r with (1+b_1)···(1+b_r) polynomial, then
coNP ⊆ NP/poly, so a constant number of rounds collapses the hierarchy, and the proof
relativizes. In the other direction, for every unbounded polynomial-time computable r(n)
there is a recursive oracle relative to which the hierarchy is infinite and circuit
satisfiability has a zero-error adaptive random self-reduction with r(n) rounds and
n^{1+o(1)} queries. A second oracle brings the query length down to n + O(n/2^{√log n}), and
both oracles can be built so that satisfiability has no program checker. **The proofs have
not been formalized or checked by anyone outside this AI-assisted work.** Proofs by OpenAI
Astra 6.3, checked and written up by Claude; see the paper's AI disclosure (December 2026).

| Paper | PDF | LaTeX source | Lean |
|---|---|---|---|
| Probabilistic Computation and Linear Time Revisited | [PDF](bpp-linear-time-oracle.pdf) | [tex](bpp-linear-time-oracle.tex) | [Lean 4 project](bpp-linear-time-lean/) |

An oracle relative to which BPP equals probabilistic linear time, for fully adaptive oracle
machines, as claimed by Fortnow and Sipser (1989, retracted 1997). Rettinger and Verbeek (2001)
proved the truth-table case and state that Rettinger's 1999 dissertation handles the general case;
this paper gives a self-contained proof. The proof was found
by Claude Fable, verified by Astra, and written up by Claude Opus; the combinatorial core is
formalized in Lean 4 with Mathlib (`lake exe cache get && lake build`, then
`lake env lean Axioms.lean`). See the paper's AI disclosure section for details (December 2026).

| Paper | PDF | LaTeX source | Lean |
|---|---|---|---|
| A Relativized World Where ZPP^NP Is Not Contained in S2P | [PDF](s2p-zppnp-oracle.pdf) | [tex](s2p-zppnp-oracle.tex) | [Lean 4 project](s2p-zppnp-lean/) |

An oracle relative to which AM ∩ coAM is not contained in S2P, so ZPP^NP ⊄ S2P and ZPP^NP ⊄ L2P.
The Lean project machine-checks the paper's combinatorial core, a query lower bound for symmetric
decision tree protocols (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` only).
The oracle construction itself is not formalized (December 2026).

| Paper | PDF | LaTeX source | Lean |
|---|---|---|---|
| The Membership Problem for Circuits over Sets of Natural Numbers Is Undecidable | [PDF](circuits-over-sets-undecidable.pdf) | [tex](circuits-over-sets-undecidable.tex) | [Lean 4 project](circuits-over-sets-lean/) |

A Lean 4 / Mathlib formalization of a reduction from Diophantine equations to the membership
problem for {∪, ∩, complement, +, ×}-circuits over sets of natural numbers. If correct, the
reduction answers the question of McKenzie and Wagner that Fortnow posed in a
[2003 blog post](https://blog.computationalcomplexity.org/2003/01/circuits-over-sets-of-natural-numbers.html).
The explicit, computable reduction `reduce` satisfies `(eval (reduce D)).Nonempty ↔ DSolvable D`.
The only hypotheses are two instances of Ayoub's three-primes theorem in arithmetic
progressions: every large `N ≡ 15 (mod 16)` is a sum of three primes `≡ 5 (mod 16)`, and
every large `N ≡ 5 (mod 16)` is a sum of three primes `≡ 7 (mod 16)`. The direction from
nonempty to solvable needs no hypothesis (no `sorry`; axioms `propext`, `Classical.choice`,
`Quot.sound` only). MRDP, Ayoub's theorem and the polynomial-time bounds are not formalized.
Fortnow has checked the fixed-modulus construction of the paper by hand (December 2026).

| Paper | PDF | LaTeX source | Code |
|---|---|---|---|
| The Gilmer–Koucký–Saks Game Has Subpolynomial Cost | [PDF](gks-game-subpolynomial.pdf) | [tex](gks-game-subpolynomial.tex) | [checks](gks-game-code/) |

The communication game of Gilmer, Koucký and Saks costs at most
exp((3^{2/3}/2 + o(1)) (ln n)^{2/3} (ln ln n)^{1/3}) = n^{o(1)}, so a lower bound of
n^{Ω(1)}, the bound that would have implied the Sensitivity Conjecture, does not hold.
The best published upper bound was O(n^{0.4693}); an online riddle solution credited to
Uoti Urpala reaches n^{1/3+ε}. The paper also gives small explicit
protocols, for example cost 97 on 17,460 positions, from a construction that uses local
bases. Developed with Claude and ChatGPT Astra and checked by computer experiments
(December 2026).

| Paper | PDF | LaTeX source | Code |
|---|---|---|---|
| There Are Exactly Eight Permutable Primes in Base Four | [PDF](permutable-primes-base-four.pdf) | [tex](permutable-primes-base-four.tex) | [check](permutable-primes-code/) |

In base 4 the permutable primes are exactly 2, 3, 5, 7, 13, 23, 29 and 53. This answers,
for b = 4, the question of Gasarch, Gezalyan and Patrick asking for a base with only
finitely many permutable primes. The proof is elementary: congruences modulo 3, 5, 7 and
13 and two algebraic factorizations, with every case checked by computer. The note also
explains why the method cannot reach base 10 (December 2026).

| Paper | PDF | LaTeX source |
|---|---|---|
| A Relativized World Where the Polynomial-Time Hierarchy Looks Like the Arithmetic Hierarchy | [PDF](ph-like-ah-oracle.pdf) | [tex](ph-like-ah-oracle.tex) |

An oracle relative to which, for every k, Σ_{k+1}^P ≠ Π_{k+1}^P and
Σ_{k+1}^P ∩ Π_{k+1}^P = P^{Σ_k^P}: the polynomial-time analogue of Post's theorem holds at
every level and the hierarchy is infinite. This answers a question of Buhrman, Fortnow,
Koucký, Rogers and Vereshchagin and Problem 6.3 of Worlds to Die Harder For. Developed with
ChatGPT Astra and checked by Claude; see the paper's AI disclosure (December 2026).

| Paper | PDF | LaTeX source |
|---|---|---|
| If Two Queries Equal One, the Polynomial Hierarchy Collapses to One Query | [PDF](two-queries-collapse.pdf) | [tex](two-queries-collapse.tex) |

If P^NP[1] = P^NP[2] then PH = P^NP[1], answering the first open question of Buhrman and
Fortnow's "Two Queries" (JCSS 1999). The key new tool is an unconditional win-win lemma: for
any sound but incomplete NP proof system for unsatisfiability, an FP^NP algorithm that tries to
certify that every witness of a Σ₂ statement fails either decides the statement, finds an
unsatisfiable formula the proof system cannot certify, or finds a truth table of high circuit
complexity; the same holds for any polynomial-space decider. The argument does not relativize:
for each fixed a there is an oracle satisfying the hypothesis in which no proof system with
queries of length at most h^a supports the needed decoding, though the collapse itself holds
there. A variant oracle separates the free-access and textbook versions of the relativized
hypothesis. The paper also shows that under the hypothesis every coNP set is the union of
an NP set and a P/1 set (Buhrman–Fortnow Question 3), characterizes the hypothesis by a SAT
search algorithm and an NP proof system that are complementary at every length, and derives
NPMV ⊆_c NPSV. Proofs by OpenAI Astra 6.3, checked by Claude; see the paper's AI disclosure
(December 2026).

| Paper | PDF | LaTeX source |
|---|---|---|
| Resolving the Open Oracle Questions of *Worlds to Die Harder For* | [PDF](oracle-questions-resolved.pdf) | [tex](oracle-questions-resolved.tex) |

A single paper on the twelve problems of the survey Worlds to Die Harder For (SIGACT News,
2021). It collects, with full proofs, the oracles for Problems 5.2, 5.5, 6.1, 6.2, 6.3 and
6.5 from the papers on this page, the proof for Problem 5.5 being a reduction to the correlation
bound of Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola found by an AI system in Kolin
Huang's archive. It states the Two Queries theorem for Problem 5.4, reports on Turturean's
proof of the Aaronson–Ambainis conjecture for Problem 6.4, and lists what remains open
(December 2026).

| Paper | PDF | LaTeX source |
|---|---|---|
| On the Complexity of Finding an Influential Variable | [PDF](finding-influential-variable.pdf) | [tex](finding-influential-variable.tex) |

A short research note prompted by the recent proof of the Aaronson–Ambainis
conjecture. It asks how hard it is to find the influential variable whose
existence the theorem guarantees. Given a quantum circuit, the search problem
is PromiseBQP-complete; given black-box access to the polynomial, it takes
poly(d/Var)·log n queries. Prepared with Claude for Lance Fortnow (November 10,
2026); see the AI disclosure in the note. The arguments have not been
independently verified.

## Expositions

| Exposition | PDF | LaTeX source | Lean |
|---|---|---|---|
| A Direct Proof That NEXP ⊄ NC¹ | [PDF](nexp-nc1-direct-proof.pdf) | [tex](nexp-nc1-direct-proof.tex) | [Lean 4 project](nexp-nc1-lean/) |

An AI-generated reconstruction of a proof that NEXP has no nonuniform circuits of logarithmic
depth, the worst-case form of the lower bound announced by
[Braulov, Chukhin, Kulikov, Levitskii, Levtsov, Mihajlin and Smal](https://hexagonmath.org/2612.07902)
(December 2026); [Kintali](https://hexagonmath.org/2612.08020) posted his own proof within a day. The argument uses deterministic number-on-forehead
protocols whose message tables a nondeterministic machine guesses, and an elementary union
convolution in place of fast matrix multiplication. **The argument has not been verified by a
human, and the theorem is not formalized.** The Lean project proves the protocol lemma
(Lemma 2.1) from two statements it does not prove, Lemma 4.2 (short exposing maps) and the
inductive step of Proposition 7.1. It also proves the summation recursion without its running
time, and a conditional form of the final contradiction for an abstract machine model (no
`sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` only). Written by ChatGPT Astra
and Claude Fable; see the paper's AI disclosure and its Section 8 on what Lean verifies
(December 2026).

| Exposition | PDF | LaTeX source |
|---|---|---|
| Why FP^NP_tt = FP^NP[log n] Implies P = NP | [PDF](six-hypotheses.pdf) | [tex](six-hypotheses.tex) |

An exposition of [Ludwig Leitmeir's](https://doi.org/10.5281/zenodo.24570685) AI-assisted proof
that if every function computable with parallel queries to NP is computable with O(log n)
adaptive queries, then P = NP, the question Naik and Selman posed as Hypothesis B. The proof
uses parity constraints to reduce the dimension of the affine hull of the satisfying
assignments while preserving satisfiability. It follows that five of the six hypotheses of
Buhrman, Fortnow and Torenvliet's Six Hypotheses in Search of a Theorem (1997) are equivalent
to P = NP, leaving only Unique-SAT in P, and that Problems 3, 4 and 6 of that survey are
settled. Maksim Korotkov gave a different proof of the same theorem. The paper also gives an
oracle relative to which UP^NP ≠ Σ_2^P, so Problem 5 of the survey, whether the two
classes are equal, cannot be settled by a relativizing argument. Written by Fortnow with
ChatGPT; Claude prepared the template, reviewed the manuscript, drew the relations figure and
drafted the subsection on the survey's open problems. The oracle proof is by ChatGPT Astra,
checked and written up by Claude. See the paper's AI methodology statement (December 2026).

| Exposition | PDF | LaTeX source | Code |
|---|---|---|---|
| A Second Proof of an Oracle Where UP = NP and the Polynomial Hierarchy Is Infinite | [PDF](np-up-oracle.pdf) | [tex](np-up-oracle.tex) | [checks](np-up-code/) |

Christian Reitwiessner proved first that there is an oracle relative to which UP = NP and the
polynomial hierarchy is infinite, with a Lean formalization in
[cslib-frontier](https://github.com/cslib-community/cslib-frontier) (December 12, 2026). This paper
gives an independent proof by a different method (decoy values and a sensitivity tail bound for
constant-depth circuits), which also gives Π_d^P ⊄ Σ_d^P/poly for every even d. Found by
ChatGPT Astra and checked by Claude; see the paper's AI disclosure (December 2026).

| Exposition | PDF | LaTeX source |
|---|---|---|
| An Oracle Where No #P Function f Has P^f = P^NP | [PDF](sharpp-pnp-oracle.pdf) | [tex](sharpp-pnp-oracle.tex) |

An oracle relative to which P^f ≠ P^NP for every f in GapP, in particular every f in #P,
answering Problem 6.5 of Worlds to Die Harder For. For A = TQBF ⊕ G with G 1-generic, the
paper shows more: P^A ≠ NP^A and GapP^A ∩ FP^{NP^A} = FP^A; and if P = NP, then
GapP^G ∩ FP^{NP^G} = FP^G for every 1-generic G. The theorem and proof were found by an AI
system in Kolin Huang's [open-math-results](https://github.com/kolinhuang0427/open-math-results)
archive; this is an exposition checked by Claude (December 2026).

| Exposition | PDF | LaTeX source |
|---|---|---|
| The Unique Games Theorem: an expository account | [PDF](unique-games-theorem-expository.pdf) | [tex](unique-games-theorem-expository.tex) |
| L = RL = BPL: an expository account | [PDF](L-equals-RL-equals-BPL-expository.pdf) | [tex](L-equals-RL-equals-BPL-expository.tex) |
| Perfect Completeness for 2-to-1 Games: an expository account | [PDF](perfect-completeness-2-to-1-expository.pdf) | [tex](perfect-completeness-2-to-1-expository.tex) |

Expository rewrites, for human readers, of three results in OpenAI's
[openai/math](https://github.com/openai/math) release (September 2026). An unreleased OpenAI
model wrote the original manuscripts; these rewrites were prepared with Claude for Lance
Fortnow. Each explains the architecture of the proof and points back to the original
statements. They do not replace the original manuscripts. All three results have Lean
formalizations in the original repository; these rewrites did not run those checks.

## Commentary

| Document | PDF | LaTeX source |
|---|---|---|
| Mathematicians React to OpenAI's October 6, 2026 Math Release | [PDF](mathematician-reactions-oct6-release.pdf) | [tex](mathematician-reactions-oct6-release.tex) |

A review, with links, of how mathematicians and theoretical computer
scientists responded to the October 6 release, prepared with Claude for
Lance Fortnow (October 18, 2026).
