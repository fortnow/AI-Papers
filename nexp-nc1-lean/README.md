> **Note (26 December 2026).** This file describes `NC1.lean` only. Seven further modules extend it towards the proof in [A direct proof that NEXP ⊄ NC¹](../nexp-nc1-direct-proof.pdf). See [NC1Elementary-README.md](NC1Elementary-README.md) for what they prove and what remains open, and [NC1Elementary-verification.txt](NC1Elementary-verification.txt) for the build log.

# What Lean Verifies About the NC¹ Lower Bound

This is a partial formalization of the December 25, 2026 reconstruction of Braulov et al., *Subexponential Nondeterministic Time Is Average-Case Hard for NC¹*, [Paper 4](https://github.com/jet-complexity/ai-complexity-notes/blob/8467578c10cf03b44f0bcf8422ac368e9c5c219c/papers/04-nsubexp-not-in-nc1/main.tex).

**The unconditional separation remains open in this formalization.** Lean checks a conditional transfer theorem and a number of its mathematical ingredients. The major missing proof is the construction of a uniform, time-bounded instance of the transfer. The full statement of Theorem 4.4 is stronger than the conclusion formalized here.

## Reading the Result

Open `NC1.lean` at `NC1.conditionalSeparation`. All declaration names in this guide are relative to `NC1`. Given a plan $P$ and proofs of `P.Engine` and `P.Inputs`, the theorem proves

$$
(\exists I,\ \mathrm{Common}(P.\mathrm{language},I))
\quad\land\quad \neg\mathrm{NCOne}(P.\mathrm{language}).
$$

The first conjunct means that **one unbounded set of lengths** works for every fixed natural exponent $a$. For all sufficiently large $n$ in that set, every full-binary-basis formula $G$ of at most $n^a$ leaves **or** depth at most $a(\lfloor\log_2 n\rfloor+1)$ satisfies

$$
 n^a\left|\sum_{x\in\{0,1\}^n}(-1)^{P.\mathrm{language}(n,x)+G(x)}\right|\le 2^n.
$$

The source uses exact integer arithmetic. For $n\ge 2$ the natural exponents suffice for the usual real-exponent formulation by rounding up. The second conjunct excludes eventual nonuniform logarithmic depth in the formula model. Binary circuits can be unfolded without increasing depth. That circuit translation is outside the file.

`Plan.language` uses existential acceptance over the coded length, witness and candidate batch. It never asks which parameters are good. A proof that this semantic predicate can be implemented in the claimed time is outstanding. In particular the abstract types of witnesses and batches have no imposed encoding or cost.

## Which Parts Feed the Final Theorem

| Source declarations | Verified content |
| --- | --- |
| `Plan.delayed`, `Engine.exclusion`, `Plan.unbounded` | On an interval the fast machine must have equal answers at both endpoints while the endpoint rule requires opposite answers. The two engine inputs imply arbitrarily large nonempty witness sets on which every witness is hard. |
| `Formula.cut`, `Formula.balance`, `convertDepth` | A formula with at most $2^k$ leaves has an equivalent formula of depth at most $8k$. This accounts for the factor eight in the depth parameter. |
| `Diagonal.short`, `Diagonal.findSpec`, `padding`, `Diagonal.sourceHard` | For every $b\ge2$, a search through all truth tables on $10b$ variables finds one with absolute correlation at most $2^{-b}$ against every depth-$b$ formula. Any complete enumeration works. Fixing the extra input bits preserves the depth and averaging preserves the correlation bound. |
| `Checker.collisions`, `Checker.Game.sound`, `sampled`, `Batch.agree` | Over a finite field of order $q$, with $n$ rounds and degree bound $s$, a wrong initial value has at most $ns/q$ acceptance probability. The separate `exactCount` theorem identifies the recursion with the sum over coin strings. The sampler implication makes every passing batch correct on hard witnesses. |
| `Schedule.unique`, `Plan.suffixChoice`, `exactBranch`, `slice` | Encodings are disjoint under their stated size conditions. Either the full chain is easy or the suffix strictly after the last hard member is easy and its initial member is still hard enough. Every passing branch agrees and an honest one exists at the selected length. |
| `commonSet`, `excludesNCOne` | A single set of lengths works for all fixed exponents, and an exact logarithmic-depth family violates the correlation inequality. |

## Separately Verified Components

These are independent kernel-checked results. They do not discharge the full protocol, simulation or amplification hypotheses. They can be reused when building those proofs.

| Source declarations | What is proved |
| --- | --- |
| `Matching.matching`, `separate`, `recover` | An expression built only from legal disjoint matching terms exists at the required number of positions. The shift identity gives the row-recovery equation after summation. |
| `Teams.glue`, `residual`, `goodPoint`, `missed`, `assemble` | Disjoint coordinate assignments glue, the residual $Y-b$ works, root counts control bad projections, and a surjection onto tuples of projected team names suffices to split any function of the lists. The construction of the full packed labels and the recursive protocol is outstanding. |
| `Referee.determinant`, `entry` | The simultaneous column operations preserve the determinant. The coefficient of degree $N-1$ in $Q(Z+u)$ is $Q_{N-1}+u^N Q_{2N-1}$ when $N$ is a power of two and the degree is at most $2N-1$. The leading coefficient of the matrix polynomial has the required product form. |
| `Transcript.Tree.unique`, `localFactor`, `countOnce` | For arbitrary message tables and simultaneous queries, summing the products of local consistency indicators over the complete transcript domain gives exactly the public violation indicator. |
| `Selector.correct`, `involution`, `correctionOmits`, `slack` | The matrix product with the off-diagonal terms subtracted equals the intended sum. The swap decoding is invertible, the two factors miss the same bit at a differing coordinate, and the rounded omission recurrence preserves the stated margin. |
| `Average.xorBound`, `residual`, `hybridPredict` | A dominated rational hard distribution yields the product bound $\eta+(1-p)^n$. A large hybrid gap gives a position, fixed context and one fixed-bit predictor with the desired correlation, given the one-step hybrid representation. |

## A Different Proof of the Matching Identity

The key simplification is in `Matching.walk`. Write $u^S=\prod_{i\in S}u_i$. Seek a polynomial expression $F_S$ in the matching variables $z_A$ and mask bits $u$ such that replacing every $z_A$ by $z_A+x u^A$ adds exactly $x u^S$ to the answer. A single variable works for $D=1$.

For the doubling step let $|S|=2t+1$, with a solution on every $t$-subset. For disjoint $A,B$ take

$$
 H_{AB}=F_A F_B u^{S\setminus(A\cup B)}.
$$

Its change under the shift is

$$
 x\left(F_A u^{S\setminus A}+F_B u^{S\setminus B}+u^S\right).
$$

The first two terms depend only on the endpoints. Choose disjoint $A,B$. Exchange one element at a time to turn $A$ into $B$. Each exchange can be replaced by two disjointness edges through the complement of the union of the consecutive sets. This gives an even walk. Add the direct edge back to the start. Every endpoint term now occurs an even number of times, while the common term occurs an odd number of times. This doubles the matching size with exactly $2t+1$ positions. The recurrence gives $(r+1)D-1$ positions for every power of two $D$.

The inductive predicate `Packed` enforces the supports syntactically. Its constructors allow a single block, zero, addition, and multiplication on disjoint supports with all leftover positions masked. Expansion into individual monomials is unnecessary for the identity. Bounding the cost of implementing the expression in the full protocol remains a separate step.

## What Would Complete the Formalization

The following items are genuine mathematical or computational obligations. The conditional theorem takes them as explicit arguments.

- **Witness engine.** Instantiate `Plan.Engine.simulation` with the bounded machines, the delayed diagonal schedule, and a machine deciding whether a cheap witness exists. This requires the local tableau, sorting network, counting algorithm, code construction, rectangular multiplication and time analysis. Instantiate `Plan.Engine.protocol` by composing the algebra, derivative and degree reductions, filtering, simultaneous splitting and full recursive communication bound. The abstract predicate `cheap` must be given its actual protocol meaning.
- **Amplification and sampling.** Prove the minimax and majority steps, low-degree recovery, circuit costs, the sampler design and the reconstruction implication in `Batch.Ready`. Prove `Inputs.amplify` for the actual padded XOR targets. The verified product and hybrid estimates are only parts of those arguments.
- **Uniform construction.** Instantiate the polynomial sequence, its self-reduction, honest encodings and the permitted batch relation. Verify `Inputs.terminal`, `adjacent`, `valid` and `describe`. Supply the short search order, padding and size bounds for `Inputs.diagonal`. The search correctness theorem imposes no time or space bound on enumerating tables.
- **Parameters and time.** Instantiate `Fits`, `grows` and all depth inequalities at the paper's scale. Implement the verifier and the total language with a time bound on every branch, including invalid lengths. The file has no formal definition of NTIME or NSUBEXP. Other quantitative tradeoffs and the Circuit Value dichotomy are outside its scope.

## Reproducing the Check

The archive pins Lean and mathlib to v4.33.0 and includes the dependency manifest. With the dependencies available, run these commands from the extracted project.

```sh
lake exe cache get
lake env lean -DwarningAsError=true -o NC1.olean NC1.lean
lake build NC1
lake env leanchecker -v NC1
```

The recorded run used the installed Lean executable and the locally cached mathlib build directly through `LEAN_PATH`. The project contains the source, the pinned configuration and `verification.txt`. The log includes the SHA-256 digest of the checked file, tool versions, exit codes and the output of the axiom queries. Kernel replay uses the same Lean kernel and trusts imported libraries. It checks the compiled declarations again. The axiom audit lists the standard Lean foundations. The hypotheses above are arguments of theorems, so they do not appear in `#print axioms`.

## Provenance

The mathematical constructions come from [the four JetBrains manuscripts](https://github.com/jet-complexity/ai-complexity-notes/tree/8467578c10cf03b44f0bcf8422ac368e9c5c219c/papers), including Paper 4 by Braulov, Chukhin, Kulikov, Levitskii, Levtsov, Mihajlin and Smal, [the referee argument of Note 161](https://github.com/anthropics/crypto-notes/blob/a9d52cd5/notes/000161-shallow-functions-sums-of-products/tex/referee.tex), and [Chen’s polynomial encoding](https://chen-lijie.github.io/documents/Che19-journal-version.pdf). The JetBrains manuscripts are credited under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean formalization uses modified proofs, including the disjointness walk and a rational product potential for the short diagonal.

