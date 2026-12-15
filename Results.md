# Results in complexity theory from AI-assisted research

Lance Fortnow, December 2026

This page collects nine results on long-standing questions in computational complexity of specific interest to me. The first seven concern open problems from my survey [Worlds to Die Harder For](https://dl.acm.org/doi/10.1145/3494656.3494663) (SIGACT News, 2021), in the survey's order. Six of them settle Problem 5.2 and Problems 6.1 through 6.5, and item 2 is a non-relativizing theorem that bears on Problem 5.4. The last two answer questions from the [Computational Complexity blog](https://blog.computationalcomplexity.org/).

Six of the results (items 1, 2, 4, 5, 8 and 9) came out of my work with AI models (Anthropic's Claude and OpenAI's Astra, each checking proofs found by the other and, where noted, formalized in Lean). Item 3, an oracle where NP = UP and the polynomial hierarchy is infinite, was first proved by Christian Reitwiessner. Item 6 follows from David Turturean's AI-assisted proof of the Aaronson–Ambainis conjecture. Item 7 was found by an AI system in Kolin Huang's [open-math-results](https://github.com/kolinhuang0427/open-math-results) archive. Papers, Lean projects and check scripts for our results are in [github.com/fortnow/ai-papers](https://github.com/fortnow/ai-papers).

## 1. An oracle where BPP equals probabilistic linear time (Problem 5.2)

There is an oracle $A$ with $\mathrm{BPP}^A=\mathrm{BPTIME}^A(n)$, for fully adaptive probabilistic oracle machines. In particular $\mathrm{BPTIME}^A(n)=\mathrm{BPTIME}^A(n^2)$, as Problem 5.2 of the survey asks, a question going back to Hemaspaandra, Ramachandran and Zimand's *Worlds to Die For* (SIGACT News 26(4), 1995).

Fortnow and Sipser claimed this result in [Probabilistic Computation and Linear Time](https://doi.org/10.1145/73007.73021) (STOC 1989) and [retracted the claim](https://doi.org/10.1145/258533.258677) at STOC 1997. Rettinger and Verbeek, in [Monte-Carlo Polynomial versus Linear Time: The Truth-Table Case](https://doi.org/10.1007/3-540-44669-9_30) (FCT 2001), proved it for truth-table (nonadaptive) oracle machines. They noted that their result also holds for general oracle machines, with a more involved proof in Rettinger's PhD thesis (*Orakelabhängige Zeithierarchiesätze*, FernUniversität Hagen, 1999).

- Paper: [Probabilistic Computation and Linear Time Revisited](https://github.com/fortnow/ai-papers/blob/main/bpp-linear-time-oracle.pdf) ([LaTeX](https://github.com/fortnow/ai-papers/blob/main/bpp-linear-time-oracle.tex))
- Lean 4 formalization of the combinatorial core: [bpp-linear-time-lean](https://github.com/fortnow/ai-papers/tree/main/bpp-linear-time-lean)

## 2. If two queries equal one, the polynomial hierarchy collapses to one query (Problem 5.4, unrelativized)

If $`\mathrm{P}^{\mathrm{NP}[1]}=\mathrm{P}^{\mathrm{NP}[2]}`$ then $`\mathrm{PH}=\mathrm{P}^{\mathrm{NP}[1]}`$. If two queries to SAT are no more powerful than one, the polynomial hierarchy collapses all the way down to one query.

Kadin, in [The Polynomial Time Hierarchy Collapses If the Boolean Hierarchy Collapses](https://doi.org/10.1137/0217080) (SIAM J. Comput. 1988), showed that the hypothesis collapses the hierarchy. Buhrman and Fortnow, in [Two Queries](https://doi.org/10.1006/jcss.1999.1647) (JCSS 1999), showed that it gives $`\mathrm{P}^{\mathrm{NP}}=\mathrm{P}^{\mathrm{NP}[1]}`$, and Fortnow, Pavan and Sengupta, in [Proving SAT Does Not Have Small Circuits with an Application to the Two Queries Problem](https://doi.org/10.1016/j.jcss.2007.06.017) (JCSS 2008), improved the collapse to $\mathrm{S}_2^{\mathrm{P}}$. Buhrman and Fortnow asked, as their first open question, whether the hierarchy collapses to $`\mathrm{P}^{\mathrm{NP}[1]}`$. The theorem answers it. The paper also answers their third question: under the hypothesis every coNP set is the union of an NP set and a set in P/1.

Problem 5.4 of [Worlds to Die Harder For](https://dl.acm.org/doi/10.1145/3494656.3494663) asks for an oracle relative to which the Boolean hierarchy collapses yet differs from the polynomial hierarchy. The theorem shows that in the unrelativized world this cannot happen when two queries collapse to one. The proof does not relativize, so the oracle question stays open. It now amounts to asking whether the theorem needs a non-relativizing proof.

OpenAI's Astra found the proof over three rounds of drafts, each checked by Claude. The new tool is a win-win lemma that holds with no assumption: for any sound NP proof system for unsatisfiability, an $\mathrm{FP}^{\mathrm{NP}}$ algorithm either evaluates a given polynomial-space computation, finds an unsatisfiable circuit that the proof system cannot certify, or finds a truth table of high circuit complexity.

- Paper: [If Two Queries Equal One, the Polynomial Hierarchy Collapses to One Query](https://github.com/fortnow/ai-papers/blob/main/two-queries-collapse.pdf) ([LaTeX](https://github.com/fortnow/ai-papers/blob/main/two-queries-collapse.tex))

## 3. An oracle where NP = UP and the polynomial hierarchy is infinite (Reitwiessner; Problem 6.1)

There is an oracle $A$ with $\mathrm{UP}^A=\mathrm{NP}^A$ relative to which the polynomial hierarchy is infinite: $\Sigma_k^{P,A}\subsetneq\Sigma_{k+1}^{P,A}$ for every $k$.

Hemaspaandra, Naik, Ogihara and Selman, in [Computing Solutions Uniquely Collapses the Polynomial Hierarchy](https://epubs.siam.org/doi/10.1137/S0097539794268315) (SIAM J. Comput. 1996), showed that the hierarchy collapses if NP functions have single-valued refinements. They noted that it was not even known whether UP = NP collapses the hierarchy at any level. The question appears again in the 2003 post [Does NP = UP?](https://blog.computationalcomplexity.org/2003/12/does-npup.html) and as Problem 6.1 of [Worlds to Die Harder For](https://dl.acm.org/doi/10.1145/3494656.3494663).

**Christian Reitwiessner** proved the theorem first and formalized it in Lean 4, in the [cslib-frontier](https://github.com/cslib-community/cslib-frontier) library (December 12, 2026). The main theorem is [`exists_oracle_up_eq_np_infinite_ph`](https://github.com/cslib-community/cslib-frontier/blob/c2ec310ef33a655c42099f3718614fa1262f255f/CslibFrontier/Computability/Complexity/Classes/Oracle/Unambiguous/Separation.lean#L156), and the rest of the proof is in [the same folder](https://github.com/cslib-community/cslib-frontier/tree/c2ec310ef33a655c42099f3718614fa1262f255f/CslibFrontier/Computability/Complexity/Classes/Oracle/Unambiguous). His paper is forthcoming.

OpenAI's Astra found an independent proof shortly afterward, checked by Claude, with a different method: a decoy value for each secret, together with a sensitivity bound for constant-depth circuits. It also gives $\Pi_d^{P,A}\not\subseteq\Sigma_d^{P,A}/\mathrm{poly}$ for every even $d$.

- Paper: [A Second Proof of an Oracle Where UP = NP and the Polynomial Hierarchy Is Infinite](https://github.com/fortnow/ai-papers/blob/main/np-up-oracle.pdf) ([LaTeX](https://github.com/fortnow/ai-papers/blob/main/np-up-oracle.tex))

## 4. An oracle where $\mathrm{ZPP}^{\mathrm{NP}}$ is not contained in $\mathrm{S}_2^{\mathrm{P}}$ (Problem 6.2)

There is an oracle relative to which $\mathrm{AM}\cap\mathrm{coAM}\not\subseteq \mathrm{S}_2^{\mathrm{P}}$. So relative to this oracle:

- $\mathrm{S}_2^{\mathrm{P}}\subsetneq\mathrm{ZPP}^{\mathrm{NP}}$, so Cai's inclusion ([JCSS 2007](https://doi.org/10.1016/j.jcss.2003.07.015)) is strict;
- $\mathrm{L}_2^{\mathrm{P}}\subsetneq\mathrm{ZPP}^{\mathrm{NP}}$.

This answers the question in the 2002 post [Complexity Class of the Week: S2P](https://blog.computationalcomplexity.org/2002/08/complexity-class-of-week-s2p.html), Problem 6.2 of [Worlds to Die Harder For](https://dl.acm.org/doi/10.1145/3494656.3494663). The separating language needs only two nonadaptive NP queries. So the theorem of Cai and Chakaravarthy, [On Zero Error Algorithms Having Oracle Access to One Query](https://doi.org/10.1007/s10878-006-7130-0) (J. Comb. Optim. 2006), which puts one-query zero-error algorithms in $\mathrm{S}_2^{\mathrm{P}}$, cannot be extended to two queries by a relativizing argument.

- Paper: [A Relativized World Where ZPP^NP Is Not Contained in S2P](https://github.com/fortnow/ai-papers/blob/main/s2p-zppnp-oracle.pdf) ([LaTeX](https://github.com/fortnow/ai-papers/blob/main/s2p-zppnp-oracle.tex))
- Lean 4 formalization of the core query lower bound: [s2p-zppnp-lean](https://github.com/fortnow/ai-papers/tree/main/s2p-zppnp-lean)

## 5. An oracle where the polynomial hierarchy looks like the arithmetic hierarchy (Problem 6.3)

There is an oracle $A$ such that for every $k\ge0$,

```math
\Sigma_{k+1}^{P,A}\ne\Pi_{k+1}^{P,A}\qquad\text{and}\qquad\Sigma_{k+1}^{P,A}\cap\Pi_{k+1}^{P,A}=P^{\Sigma_k^{P,A}}.
```

In particular $P^{\Sigma_k^{P,A}}\subsetneq\Sigma_{k+1}^{P,A}$ and $\Sigma_k^{P,A}\subsetneq\Sigma_{k+1}^{P,A}$ for every $k$. This is the polynomial-time analog of Post's theorem, $\Sigma_{k+1}\cap\Pi_{k+1}=\Delta_{k+1}$, at every level.

It answers a question of Buhrman, Fortnow, Koucký, Rogers and Vereshchagin, [Does the Polynomial Hierarchy Collapse if Onto Functions are Invertible?](https://doi.org/10.1007/s00224-008-9160-8) (Theory of Computing Systems, 2010). It is also Problem 6.3 of [Worlds to Die Harder For](https://dl.acm.org/doi/10.1145/3494656.3494663). Generic oracles give $P=NP\cap coNP$ with an infinite hierarchy, but Fortnow and Yamakami, in [Generic Separations](https://doi.org/10.1006/jcss.1996.0015) (JCSS 1996), showed that they separate $\Sigma_{k+1}^P\cap\Pi_{k+1}^P$ from $P^{\Sigma_k^P}$ at the higher levels.

- Paper: [A Relativized World Where the Polynomial-Time Hierarchy Looks Like the Arithmetic Hierarchy](https://github.com/fortnow/ai-papers/blob/main/ph-like-ah-oracle.pdf) ([LaTeX](https://github.com/fortnow/ai-papers/blob/main/ph-like-ah-oracle.tex))

## 6. BQP versus P relative to a random oracle (Turturean; Problem 6.4)

Problem 6.4 of [Worlds to Die Harder For](https://dl.acm.org/doi/10.1145/3494656.3494663) asks whether $\mathrm{P}\ne\mathrm{BQP}$ relative to a random oracle, a question going back to Fortnow and Rogers, [Complexity Limitations on Quantum Computation](https://doi.org/10.1006/jcss.1999.1651) (JCSS 1999). The survey notes that if $\mathrm{P}=\mathrm{PSPACE}$ then $\mathrm{P}=\mathrm{BQP}$ relative to a random oracle, provided a conjecture on low-degree polynomials holds (Conjecture 6.1 there), the conjecture of Aaronson and Ambainis, [The Need for Structure in Quantum Speedups](https://doi.org/10.4086/toc.2014.v010a006) (Theory of Computing 2014).

David Turturean proved the Aaronson–Ambainis conjecture: every degree-$d$ polynomial $`p:\{0,1\}^n\to[0,1]`$ has a variable of influence at least $\mathrm{poly}(\mathrm{Var}(p)/d)$. So quantum query algorithms for decision problems can be simulated classically on most inputs with polynomial overhead, and the status of BPP versus BQP relative to a random oracle is essentially the same as in the unrelativized world. In particular, if $\mathrm{P}=\mathrm{PSPACE}$ then $\mathrm{P}=\mathrm{BQP}$ relative to a random oracle, so no proof that $\mathrm{P}\ne\mathrm{BQP}$ relative to a random oracle can avoid separating P from PSPACE. The proof was found with a research system at Physical Superintelligence using a non-public Anthropic model, and is formalized in Lean.

- Paper: David Turturean, [A Proof of the Aaronson–Ambainis Conjecture](https://arxiv.org/abs/2611.09773) (arXiv 2611.09773, November 2026)
- Lean formalization: [physical-superintelligence/aaronson-ambainis](https://github.com/physical-superintelligence/aaronson-ambainis)
- Exposition: Guy Blanc, Jordan Docter, Carmen Strassle and Li-Yang Tan, [Proof of the Aaronson–Ambainis Conjecture: An Exposition](https://arxiv.org/abs/2611.11626) (arXiv 2611.11626)

## 7. An oracle where no #P function is equivalent to NP (open-math-results; Problem 6.5)

There is an oracle $A$ such that $\mathrm{P}^f\ne\mathrm{P}^{\mathrm{NP}^A}$ for every $f\in\mathrm{GapP}^A$, in particular for every $`f\in\#\mathrm{P}^A`$. Every 1-generic oracle works.

More strongly, let $G$ be 1-generic and $A=\mathrm{TQBF}\oplus G$. Then $\mathrm{P}^A\subsetneq\mathrm{NP}^A$, and every $f\in\mathrm{GapP}^A$ with $\mathrm{P}^f\subseteq\mathrm{P}^{\mathrm{NP}^A}$ is in $\mathrm{FP}^A$; that is, $\mathrm{GapP}^A\cap\mathrm{FP}^{\mathrm{NP}^A}=\mathrm{FP}^A$. Without TQBF, the same proof shows that if $\mathrm{P}=\mathrm{NP}$ then $\mathrm{GapP}^G\cap\mathrm{FP}^{\mathrm{NP}^G}=\mathrm{FP}^G$ for every 1-generic $G$, extending the Blum–Impagliazzo theorem that $\mathrm{P}=\mathrm{NP}$ implies $\mathrm{P}^G=\mathrm{UP}^G$.

By [Toda's theorem](https://doi.org/10.1137/0220053) a single #P function is at least as powerful as the polynomial hierarchy. The 2004 post [Are there #P functions equivalent to SAT?](https://blog.computationalcomplexity.org/2004/04/are-there-p-functions-equivalent-to.html) asked whether some $`f\in\#\mathrm{P}`$ has $\mathrm{P}^f=\mathrm{P}^{\mathrm{NP}}$, and Problem 6.5 of [Worlds to Die Harder For](https://dl.acm.org/doi/10.1145/3494656.3494663) asks for an oracle where none does. The key fact is that a function that is both a low-degree polynomial and a shallow decision tree of narrow DNFs has a shallow deterministic decision tree.

The theorem and its proof were found by an AI system in Kolin Huang's [open-math-results](https://github.com/kolinhuang0427/open-math-results) archive (target `fortnow-2003-sharpp-pnp-oracle`). Claude checked the proof and wrote the exposition linked below.

- Paper: [An Oracle Where No #P Function f Has P^f = P^NP](https://github.com/fortnow/ai-papers/blob/main/sharpp-pnp-oracle.pdf) ([LaTeX](https://github.com/fortnow/ai-papers/blob/main/sharpp-pnp-oracle.tex))

## 8. Membership for circuits over sets of natural numbers is undecidable

Consider circuits that compute sets of natural numbers using union, intersection, complement, elementwise addition and elementwise multiplication. Deciding whether a given number belongs to a circuit's output is undecidable, even for formulas whose inputs are $`\{0\}`$ and $`\{1\}`$. This answers a question of McKenzie and Wagner, [The Complexity of Membership Problems for Circuits over Sets of Natural Numbers](https://doi.org/10.1007/s00037-007-0229-6) (STACS 2003; Computational Complexity 2007), discussed in the 2003 post [Circuits over Sets of Natural Numbers](https://blog.computationalcomplexity.org/2003/01/circuits-over-sets-of-natural-numbers.html).

The proof reduces Diophantine equations to the membership problem in polynomial time. It uses two instances of Ayoub's theorem, [On Rademacher's Extension of the Goldbach–Vinogradoff Theorem](https://doi.org/10.1090/S0002-9947-1953-0053960-0) (Trans. AMS 1953), on sums of three primes in arithmetic progressions. Together with the upper bound of Barth, Beck, Dose, Glaßer, Michler and Technau, [Emptiness Problems for Integer Circuits](https://doi.org/10.1016/j.tcs.2020.03.023) (Theoretical Computer Science 2020), the problem is complete for the sets truth-table reducible to the halting problem.

- Lean 4 formalization of the reduction: [circuits-over-sets-lean](https://github.com/fortnow/ai-papers/tree/main/circuits-over-sets-lean). It proves `(eval (reduce D)).Nonempty ↔ DSolvable D`, assuming the two instances of Ayoub's theorem.
- Paper: [The Membership Problem for Circuits over Sets of Natural Numbers Is Undecidable](https://github.com/fortnow/ai-papers/blob/main/circuits-over-sets-undecidable.pdf) ([LaTeX](https://github.com/fortnow/ai-papers/blob/main/circuits-over-sets-undecidable.tex))

## 9. The Gilmer–Koucký–Saks game has subpolynomial cost

The communication game of Gilmer, Koucký and Saks, [A Communication Game Related to the Sensitivity Conjecture](https://theoryofcomputing.org/articles/v013a007/) (Theory of Computing 2017), on $n$ positions has cost at most

```math
\exp\bigl((3^{2/3}/2+o(1))(\ln n)^{2/3}(\ln\ln n)^{1/3}\bigr)=n^{o(1)}.
```

A lower bound of $n^{\Omega(1)}$ would have implied the Sensitivity Conjecture, so the game could not have proved it. Hao Huang proved the Sensitivity Conjecture directly, without the game, in [Induced Subgraphs of Hypercubes and a Proof of the Sensitivity Conjecture](https://doi.org/10.4007/annals.2019.190.3.6) (Annals of Mathematics, 2019); the question of a polynomial lower bound for the game itself stayed open.

The best published bound was $O(n^{0.4693})$, due to [Petrenko](https://arxiv.org/abs/2001.03924), after work of [Szegedy](https://arxiv.org/abs/1506.06456) and of [Ingram](https://arxiv.org/abs/1712.01149) (see [A Sensitive Game](https://blog.computationalcomplexity.org/2018/01/a-sensitive-game.html)). A comment on that post pointed out that the game appears to be equivalent to an [October 2017 riddle](https://www.brand.site.co.il/riddles/201710q.html) on Michael Brand's site. The [riddle's solution](https://www.brand.site.co.il/riddles/201710a.html) credits Uoti Urpala with a protocol of cost $O(n^{1/3+\varepsilon})$ for every $\varepsilon>0$.

The paper also gives an explicit protocol of cost $O(n^{1/3}\log^{2/3}n)$, and small protocols of cost 97 on 17,460 positions and cost 972 on 6,123,600 positions.

- Paper: [The Gilmer–Koucký–Saks Game Has Subpolynomial Cost](https://github.com/fortnow/ai-papers/blob/main/gks-game-subpolynomial.pdf) ([LaTeX](https://github.com/fortnow/ai-papers/blob/main/gks-game-subpolynomial.tex))
- Check scripts: [gks-game-code](https://github.com/fortnow/ai-papers/tree/main/gks-game-code)
