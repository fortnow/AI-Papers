# Blueprint: the proof in terms of the Lean definitions

All definitions are in `BPP/Sys.lean` (system, stage data, members, closures, Force, passes,
standing assumptions, the level statements) and `BPP/Params.lean` (size functions). Read them
first. The informal source is `docs/draft-v2.md`; section numbers below refer to it. Where the
Lean development differs from the draft, this file is authoritative.

## 0. Dictionary

| Draft | Lean |
|---|---|
| entry, row, `l(w)` | `S.E`, `S.Row`, `S.len (S.rowOf w)`; `S.ent R` is the finset of entries of `R`, of size `8 ^ S.len R` |
| machine on input | every row `R` has paths `S.P R` and trees `S.tree R p`; depth and query length at most `(S.len R)^2` |
| colouring | `Col S.E = S.E → Bool` |
| value of a row | `Accepts/Rejects/Valued (S.tree R) d`; `S.valB R d : Bool` is `decide (Accepts ..)` |
| `wrong(d,R)` | `S.wrongSet d R` |
| long for `R` | `S.long w R : S.len R ≤ 2 * S.len (S.rowOf w)`; short is `¬ S.long w R` |
| stage data | `D : Data S` with `D.dom`, `D.pi`, `D.m`, `D.r`, `D.sidx i`, `D.thr i` (positions `1..r`) |
| position of a row | `D.pos R` (0 if not obligated); obligated means `1 ≤ D.pos R` |
| active | `D.m < S.len R`; processed at level `t`: `D.proc t R` |
| `rho_i`, `eta_k` | `D.rho i = eta (D.sidx i)`, `eta k = (1/16)^(k+2)`; `D.rhoMin` is `rho r` (1 if `r = 0`) |
| members | `D.Mem t β` |
| `V_d(p)`, `H_d(R)`, `cl^t_d(R)`, `LC^t_d` | `D.V d R p`, `D.Hf d R`, `D.clo d t R`, `D.LC t d` (a set of entries) |
| `G_Z` | `D.G i a Z` |
| Force | `D.forceZ R a`, `D.forceB R a`, specified by `D.ForceSpec` |
| hybrid pass | `D.pass t d c F = outP (D.hybRule t d c F) (D.hybInit t d c F)` |
| normalization | `D.norm t d = outP (D.normRule t) ⟨d, D.dom⟩` |
| (S1)-(S4) | `D.Std` (extends `D.WF`) |
| Lemma A, conflict lemma, Lemma P | `D.LemA i`, `D.Conf i`, `D.PassOK t` (requirements: `D.PassReq t β d c F`) |
| `C(l)` | `Cb l` |

Differences from the draft:
* Rows of equal length are processed at the same step of a pass (`stepP`): first the long
  entries of all their certificate sets are frozen, then the rows are rewritten outside the
  frozen set. There is no tie-breaking order.
* Force is not defined by rounds. `D.forceZ R a` is any set `Z` with `D.ForceSpec R a Z`
  (small, and all members of `D.G (pos R) a Z` give `R` the same value); `D.forceB R a` is the
  value of some member of that class, or `false` if the class is empty.
* Lemma A and the conflict lemma are stated for obligated rows (`D.pos R = i`).
* (S3) is stated with an explicit family `Zs` of source sets; (S4) includes the bound "at most
  a quarter of the frozen bits of the row differ from its value".
* `Cb l = l * 2^(2l+2+l/8)` is a closed formula; `WF.hsq` says `hb i L ^ 2 ≤ 2^(L/16)` beyond the
  threshold of position `i`, and `WF.r_le : r ≤ m`.

Throughout, `i` is a position with `1 ≤ i ≤ D.r`, `rho_i = D.rho i`, and `rho_i ≤ rho_j / 16`
for `j < i` (`rho_lt`).

## 1. `Params.lean`

`gb t l` is defined by well-founded recursion; `vb i l = l^2 * (1 + gb (i-1) (l^2))`,
`hb i l = 12 * (vb i l)^2`. Prove the unfolding lemmas (`gb_zero`, `gb_succ`, by unfolding the
definition with `rw [gb]` or `simp [gb]`), monotonicity in the length and in the level (induct on
the level, and inside on the length by strong induction), `gb_rec`, `hb_le_gb`, the `eta`
arithmetic, `numeric`, `count_arith`.

`exists_thr`: for fixed `i`, `hb i L` is quasi-polynomial in `L`. A convenient route: call
`f : ℕ → ℕ` *tame* if `∃ a k, ∀ L, f L ≤ 2 ^ (a * (Nat.log 2 L + 1) ^ k)`. Show tame functions
are closed under sums, products, constant multiples, `L ↦ f (L^2)` (as
`Nat.log 2 (L^2) + 1 ≤ 2 * (Nat.log 2 L + 1)`), and that if `h` is tame and
`g L ≤ h L * (1 + g ((L-1)/2))` for `L ≥ 1`, `g 0 ≤ h 0`, then `g` is tame (by strong induction
`g L ≤ (2 * h' L)^(Nat.log 2 L + 1)` with `h'` a monotone tame majorant). Then by induction on the
level `gb t` and `hb t` are tame. Finally a tame function is eventually below `2^(L/32)`: one
needs `a * (Nat.log 2 L + 1)^k ≤ L / 32` for large `L`, which follows from
`(n+1)^k * C ≤ 2^n` for large `n` (elementary induction) with `n = Nat.log 2 L`. Any other
correct route is fine.

## 2. `Process.lean`

`stateP ρ σ₀ n` is the state before length `n` is processed; `stepP ρ n σ` freezes the long
entries of the certificate sets `ρ.Z σ R` of the processed rows of length `n`, then rewrites
the rows with `ρ.rw σ R` outside the new frozen set. `outP ρ σ₀ w` is the bit of `w` after its
own row's length has been processed. All lemmas are by induction on `n` and unfolding `stepP`:
an entry `w` can change only at step `n = S.len (S.rowOf w)`, and only if it is not frozen
after the freezing of that step. `outP_Z`: if `w ∈ ρ.Z (state (len R)) R` and `w` is short for
`R` then `len w < len R` and `w` is final; if it is long it is frozen at step `len R` without
being rewritten at that step.

## 3. `Basic.lean`

Routine. `pos` is defined with `Nat.find`; `pos_spec` is `Nat.find_spec`; `pos_eq` uses that
`sidx` is strictly increasing on `[1, r]` (`WF.sidx_lt`), so the witness is unique.
`acc_eq_of_agree` is `DTree.eval_congr` path by path.

## 4. `Closure.lean`

`clo_eq`: unfold `clo` once (`rw [clo]`) and identify the inner heavy set with `D.Hf d R`
(`Hf`, `V`, `heavy_eq_heavySet` unfold to the same expression).

`clo_closed`: by strong induction on `S.len R₀`. Unfold `clo d t R₀` with `clo_eq`. If
`w ∈ D.Hf d R₀`: since `R₀` is processed and `w ∉ LC t d`, `w` is not long for `R₀`, so the term
of `S.rowOf w` occurs in the union. If `w` lies in `clo d t (rowOf w₁)` for a short `w₁ ∈ Hf d R₀`
with processed row, apply the induction hypothesis to `rowOf w₁` (it is processed and shorter).

Fact 1 (`fact1`): `w ∈ D.V d R p`, with `t = pos R - 1`. Either `w` is a query, and then its row
(processed at level `t`, so of position `< pos R`) is expanded in `V` (`clo_sub_V`); or `w` lies in
`clo d t (rowOf w₀)` for a query `w₀` whose row is processed at level `t`, and `clo_closed` applies.

Fact 2 (`fact2`): by Fact 1 every entry of the closure lies in `V d R p` whenever `w` does, so it
is at least as frequent as `w` and is heavy (`not_mem_heavy_iff`, monotonicity of the count).

Sizes. `card_clo_le` by strong induction on the length using `gb_rec`, `hb_mono_pos`,
`gb_mono_len`: `|clo| ≤ |Hf| + Σ_{w ∈ Hf} gb t ((len R - 1)/2)`. `card_V_le`: at most `(len R)^2`
queries (`DTree.card_queries_le`, `S.depth_le`), each contributing a closure at level `pos R - 1`
of a row of length at most `(len R)^2` (`S.qlen`). `card_Hf_le` from `card_heavy_le`.

`count_long`: let `l = len T`. An `R` with `1 ≤ pos R` and `w` long for it, `w ∈ ent T`, has
`len R ≤ 2 l` and index `sidx j` for some `1 ≤ j ≤ r`; these rows form a finset of at most
`r * 2^(2l+1)` elements (`S.rows`, `S.card_rows`). Each `Zs R` has at most
`2 * hb^2 ≤ 2 * 2^(len R / 16) ≤ 2 * 2^(l/8)` elements (`WF.hsq`, as `thr (pos R) < len R`).
Take `U` to be the union; conclude with `count_arith` (`r ≤ m < l`).
`LC_count`: `Zs R = Hf d R`. `dom_count`: the family from (S3); a source row has length `≤ m < l`,
so the entry is long for it.

## 5. `LemmaAt.lean` (section 4)

Fix `R` with `pos R = i`, `c ∈ Mem (i-1) (rho/8)`, `d ∈ Mem (i-1) (rho/3)`, `d = c` on `Hf c R`,
`rho = rho_i`. Both have a value by (S1) (`Std.valued`). Suppose the values differ. Treat the
case "`c` rejects, `d` accepts" with `lemmaA_abstract` applied to `tree = S.tree R`,
`V = fun d' p => D.V d' R p`, `v = vb i (len R)`; for the other case apply it to the flipped
trees `fun p => (S.tree R p).neg` (as in `lemmaA_one`), with the same `V` and the class defined
with "rejects". Note `heavy V v c = D.Hf c R` by definition.

For an active row `R'` of position `≤ i-1` let
`E R' = wrongSet c R' ∪ {w ∈ ent R' | w ∈ LC (i-1) c ∨ w ∈ dom}`; by `LC_count`, `dom_count`
and `Std.cb_le`, `|E R'| ≤ (rho/8 + rho/32) 8^len`. The class `K` consists of the `d'` with:
`d' = pi` on `dom`; `d' = c` on `Hf c R`; `d'` accepts (resp. rejects) `R`; every obligated row
of position `≤ i-1` has a value under `d'`; for every row processed at level `i-1`,
`|wrongSet d' R' \ E R'| ≤ (rho/3) 8^len`. Then `K ⊆ Mem (i-1) (rho/2)` and `d ∈ K`.

Hypotheses of `lemmaA_abstract`: `hVc` is `queries_sub_V`; `hV` is `card_V_le`. The hypothesis
`hyb` asks, for `d' ∈ K` and a finset `S'` of paths, for a hybrid with respect to the finset
`F₀ = heavy V v c ∪ S'.biUnion (V c)`, i.e. `F₀ = Hf c R ∪ ⋃_{p ∈ S'} V c R p`. Take
`e = D.pass (i-1) d' c (dom ∪ F₀)` with `β = rho`. `PassReq`: `rho ≤ rho_j/9` for `j < i`;
`16 Cb ≤ rho 8^l` from `Std.cb_le`; inputs in `Mem (i-1) (rho/2)`; the closure condition for an
entry of `F₀` outside `dom` follows from `fact2` (if it is in `Hf c R`) or `fact1` (if it is in
some `V c R p`), with level `pos R - 1 = i - 1`.

Given the hybrid `e` from `PassOK (i-1)`:
* `e = c` on `F` by (P2).
* A path `p` with `∀ w ∈ V d' R p, w ∈ F → d' w = c w` runs under `e` as under `d'`
  (`DTree.eval_congr`): if a query `w` of the `d'`-run had `e w ≠ d' w`, (P3) gives either
  `w ∈ dom ∪ F` with `d' w ≠ c w` (impossible on `dom`, where both are `pi`; excluded on `F`),
  or a `w'` in `clo d' (i-1) (rowOf w) ⊆ V d' R p` (`clo_sub_V`) with `w' ∈ dom ∪ F` and
  `d' w' ≠ c w'`, excluded likewise.
* `e` has a value on `R`: by (P1) the wrong entries of `e` in a processed row outside `E R'` are
  among those of `d'` (same value) or at most `2 Cb ≤ (rho/32) 8^l` (value changed), so
  `e ∈ Mem (i-1) (rho/2)`; (S1).
* If `e` accepts then `e ∈ K`: the same count.

## 6. `Conflict.lean` (section 5.2)

`conf_of_pass`: `g, h ∈ Mem (i-1) (rho/8)` with different values on `R`, and no entry of
`Hf g R ∩ Hf h R` where they differ. Run `e' = D.pass (i-1) h g (dom ∪ Hf g R)` with
`β = rho/4`. `PassReq`: `rho/4 ≤ rho_j/9`; `16 Cb ≤ (rho/4) 8^l` is `Std.cb_le`; closure condition
by `fact2`. Then `e' ∈ Mem (i-1) (9 rho/32) ⊆ Mem (i-1) (rho/3)`. `LemA i` for `(g, e')` by (P2).
`LemA i` for `(h, e')`: if `e' w ≠ h w` with `w ∈ Hf h R`, (P3) gives `w ∈ dom ∪ Hf g R` with
`h w ≠ g w` (on `dom` impossible), or `w ∉ LC (i-1) h` and a `w'` in
`clo h (i-1) (rowOf w) ⊆ Hf h R` (`fact2`) with `w' ∈ dom ∪ Hf g R`, `h w' ≠ g w'`; both
contradict the assumption. So `valB R g = valB R e' = valB R h`.

`force_exists`: let `h = hb (pos R) (len R)`; every `Hf g R` has at most `h` elements. Suppose
no `Z` satisfies `ForceSpec`. By induction on `n ≤ 2h` build `g : Fin n → Col` with
`g j ∈ G (pos R) a (⋃_{i<j} Hf (g i) R)`: the union has at most `n h ≤ 2h^2` elements, so by
assumption the class over it contains two colourings with different values; pick one. At `n = 2h`
the class still contains both values; `force_rounds_le` (in `BPP/Force.lean`, with `val = S.valB R`,
`H g = D.Hf g R`, the conflict hypothesis from `D.Conf (pos R)`) gives `2h + 2 ≤ 2h`.
`forceZ_spec`, `card_forceZ_le`, `forceB_eq` unfold the definitions (`Classical.choose_spec`).

## 7. `Pass.lean` (Lemma P, section 5.3)

Fix `β d c F` with `PassReq`. Write `ρ = D.hybRule t d c F`, `σ₀ = D.hybInit t d c F`,
`st n = stateP ρ σ₀ n`, `e = D.pass t d c F = outP ρ σ₀`; for a row `R`: `σ_R = st (len R)`,
`b_R = ρ.b σ_R R`, `Z_R = ρ.Z σ_R R`. "Case 1" is `Hf c R ⊆ F`; "case 2" is not case 1 and
`∀ w ∈ Hf d R, σ_R.col w = d w`; "case 3" is neither. `ρ.rw σ_R R` is `b_R ≠ valB R d`.

(a) (P2): `F ⊆ σ₀.fr`, so `e w = σ₀.col w = c w` for `w ∈ F` (`outP_of_frozen`). In particular
`e = pi` on `dom`.

(b) Main claim, by induction on `i` from 0 to `t`:
`e ∈ Mem i (9β/8)` and `valB R e = b_R` for every processed row with `pos R ≤ i`.
Step `i`: by hypothesis `e ∈ Mem (i-1) (9β/8)`, and `9β/8 ≤ rho_i/8`.
* A row of position `i` has a value under `e` by `Std.valued`.
* A processed row `R` of position `i`:
  - case 1: `LemA i` for `(c, e)` (using (a)) gives `valB R e = valB R c = b_R`;
  - case 2: `e = d` on `Hf d R`: a long entry of `Hf d R` is in `LC t d ⊆ σ₀.fr`, so its bit
    never changes (`outP_of_frozen`, `stateP_col_frozen`); a short one is final
    (`outP_short`). `LemA i` for `(d, e)`;
  - case 3: `e ∈ D.G (pos R) σ_R.col Z_R` by `outP_Z`; `forceB_eq`.
* Wrong entries of a processed `R` of position `i` (`l = len R`). Trichotomy: if `w ∈ F ∩ ent R`,
  `w ∉ dom`, `w ∉ LC t c` and `e w ≠ b_R`, then `c w ≠ valB R c`: the closure condition gives
  `clo c t R ⊆ F`, hence `Hf c R ⊆ F` (`Hf_sub_clo`), case 1, `b_R = valB R c`, and `e w = c w`.
  - not rewritten: `e = σ₀.col` on `ent R` (`outP_not_rewritten`), so a wrong entry is wrong for
    `d` (if outside `F`) or falls under the trichotomy;
  - rewritten: a wrong entry is in `(st (l+1)).fr` (`outP_rewritten`), which by `stateP_fr_eq` is
    `F ∪ LC t d ∪ {w | ∃ R' processed, len R' ≤ l, w ∈ Z_{R'} long for R'}`. Take
    `Λ = U₁ ∪ U₂` with `U₁` from `LC_count` for `d` and `U₂` from `count_long` with
    `Zs R' = ρ.Z (st (len R')) R'` (`card_forceZ_le`, or empty).
  Count: `≤ β 8^l + 2 Cb` resp. `≤ (β/2) 8^l + 4 Cb`, both `≤ (9β/8) 8^l` by `PassReq.hC`
  (use `LC_count` for `c` and `dom_count`).
This gives (P1): note `valB R e = valB R d` iff the row was not rewritten.

(c) (P3). First: for every processed `R` with `b_R ≠ valB R d` there is `w' ∈ clo d t R` with
`w' ∈ F` and `d w' ≠ c w'`; by strong induction on `len R`. Such a row is in case 1 or 3, and
some `w' ∈ Hf d R` has `σ_R.col w' ≠ d w'` (case 3: by definition; case 1: otherwise the
argument of case 2 gives `valB R e = valB R d`, but `valB R e = b_R`). If
`σ_R.col w' = σ₀.col w'` then `w' ∈ F` and `c w' ≠ d w'`, and `w' ∈ Hf d R ⊆ clo d t R`.
Otherwise `len (rowOf w') < len R` (`stateP_col_before`), `σ_R.col w' = e w'`
(`stateP_col_after`), and `outP_ne_init` says the row of `w'` is processed, was rewritten, and
`w'` was not frozen, so `w' ∉ LC t d`, so `w'` is short for `R`; induction on `rowOf w'` and
`clo d t (rowOf w') ⊆ clo d t R` (`clo_eq`).
Then: if `e w ≠ d w` and `w ∈ F`, `d w ≠ c w`. If `w ∉ F`, `σ₀.col w = d w`, `outP_ne_init`
gives a rewritten processed row and `w ∉ LC t d`; apply the first part.

## 8. `Norm.lean` (section 6)

`e = D.norm r d`, `ρ = D.normRule r`, `σ₀ = ⟨d, dom⟩`. `e = pi` on `dom` (`outP_of_frozen`).
By induction on `i ≤ r`: `e ∈ Mem i (rhoMin/16)`. Step: `e ∈ Mem (i-1) (rhoMin/16)`,
`rhoMin/16 ≤ rho_i/8`. A row of position `i` has a value (`Std.valued`). A processed one:
`e ∈ G (pos R) σ_R.col (forceZ R σ_R.col)` by `outP_Z`, so `valB R e = forceB R σ_R.col`
(`forceB_eq`); every entry of `R` not in `(st (l+1)).fr` has that bit (`outP_rewritten`); the
frozen entries of `R` are in `dom` or claimed by Force (`stateP_fr_eq`), at most `2 Cb` by
`dom_count` and `count_long`; and `2 Cb ≤ (rhoMin/32) 8^l` by (S2).

## 9. `Grow.lean` (Lemma G)

`D' = D.grow c m'`. Positions are the same (`pos_congr`); `rho`, `rhoMin` too. `D'.pi = c`, and
`c = D.pi` on `D.dom`. Prove by strong induction on `i` (`1 ≤ i ≤ r`):
* `(α_i)`: for `ρ' ≤ γ ≤ rho_i/2`, `D'.Mem (i-1) γ ⊆ D.Mem (i-1) γ`;
* `(β_i)`: for `R` with `pos R = i`, `D.m < len R ≤ m'` and `d' ∈ D'.Mem (i-1) (rho_i/3)`:
  `valB R d' = valB R c`.
`(α_i)`: `d'` extends `D.pi` on `D.dom`. Rows of position `j ≤ i-1`: values as in `D'`. Density
for `D.m < len R'`: if `m' < len R'` it is the density in `D'`; otherwise `d' = c` on `ent R'`
(all in `D'.dom`), `valB R' d' = valB R' c` by `(β_j)` (as `γ ≤ rho_j/3`), so
`wrongSet d' R' = wrongSet c R'`, of size `≤ ρ' 8^len ≤ γ 8^len`.
`(β_i)`: `d' ∈ D.Mem (i-1) (rho_i/3)` by `(α_i)`; `c ∈ D.Mem (i-1) (rho_i/8)`; `d' = c` on
`D.Hf c R ⊆ D'.dom`; `D.LemA i`.
Then: `WF` is immediate; (S1) from `(α)` and (S1) of `D`; (S2) unchanged; (S3) with
`Zs' R = if len R ≤ D.m then Zs R else D.Hf c R` (`card_Hf_le`); (S4): for an old prefix row
use the old `b` and `(α)` (its frozen bits are unchanged since `c = D.pi` on `D.dom`); for a
newly frozen row take `b = valB R c`, `(β_i)`, and
`|{w ∈ ent R | c w ≠ b}| = |wrongSet c R| ≤ ρ' 8^len ≤ 8^len / 16`.

## 10. `Stage.lean`

Define (suggested)
* `Data.init S`: `dom = {w | len (rowOf w) ≤ 40}`, `pi = fun _ => false`, `m = 40`, `r = 0`;
  it is `Std` (`numeric 0`, everything else vacuous).
* `D.addSurv k`: `r := r+1`, `sidx (r+1) := k`, `thr (r+1) := D.m` (use `Function.update`).
  If `D.Std`, all survivor indices are `< k`, `8k+40 ≤ D.m`, `hb (r+1) L ^ 2 ≤ 2^(L/16)` for
  `L > D.m`, and every `d ∈ D.Mem r (eta k)` gives every row of index `k` a value, then
  `(D.addSurv k).Std`. Positions: a row of index `k` and length `> D.m` gets position `r+1`, all
  other rows keep their position (`k` is not among the old indices); `Mem t β` is unchanged for
  `t ≤ r`; `rhoMin` becomes `eta k`.
* One stage `k` from `D` (with `D.Std`, survivor indices `< k`):
  1. `c = D.norm r D.pi` (`norm_mem`, `all_levels`), `D₁ = D.grow c m'` with
     `m' ≥ max D.m (8k+40) L₀`, `L₀` from `exists_thr (r+1)` (`grow_std`).
  2. If some `d ∈ D₁.Mem r (eta k)` and row `R` of index `k` have `¬ Valued (S.tree R) d`:
     `D₂ = D₁.grow d (max D₁.m ((len R)^2))` (`eta k ≤ rhoMin/16`). Then every entry of length
     `≤ (len R)^2` is in `D₂.dom` and `D₂.pi = d`, so any colouring equal to `D₂.pi` on `D₂.dom`
     gives `R` no value (`acc_eq_of_agree`, `S.qlen`).
  3. Otherwise `D₂ = D₁.addSurv k`.
* The sequence `D_0 = init`, `D_{k+1} =` stage `k` of `D_k`, as a recursive function into a
  subtype carrying the invariant: `Std`; survivor indices `< k`; `8k ≤ D_k.m` (so `m → ∞`);
  for every `j < k` either `j` is a survivor (`∃ i, 1 ≤ i ≤ r ∧ sidx i = j`) or `j` is killed
  (`∃ R, idx R = j ∧ (∀ w, len (rowOf w) ≤ (len R)^2 → w ∈ dom) ∧ ¬ Valued (S.tree R) pi`).
  Monotonicity: `D_k.dom ⊆ D_{k+1}.dom`, `D_{k+1}.pi = D_k.pi` on `D_k.dom`, survivors and
  thresholds are kept, `m` does not decrease.
* `c∞ w = (D_{len (rowOf w) + 1}).pi w`; then `c∞ = D_K.pi` on `D_K.dom` for every `K`... more
  precisely for every `K` and `w` with `len (rowOf w) ≤ D_K.m`... prove what you need: for every
  `K`, `c∞` agrees with `D_K.pi` on all entries of length `≤ min(K-1, ...)`; the clean statement
  is: for `w` and `K ≥ len (rowOf w) + 1`, `D_K.pi w = c∞ w` (by monotonicity, since `w` is in
  `D_{len+1}.dom`).
* Conclusion for index `j`. Killed at stage `j`: the witness `R` and all entries of length
  `≤ (len R)^2` are frozen with the bits of a colouring without value on `R`; `c∞` agrees with
  it on them. Survivor at position `i` with threshold `l`: take `n₀ = l + 1`. For `R` of index
  `j` and `len R > l`, pick `K > max(j, (len R)^2)`; in `D_K`: `pos R = i`, `len R ≤ D_K.m`;
  (S4) gives `b`; the member `c_K = D_K.norm r D_K.pi` lies in `Mem (i-1) (rho_i/3)` and has a
  value on `R` (it is in `Mem r _` and `pos R ≤ r`), so `valB R c_K = b`; `c∞ = c_K` on all
  entries of length `≤ (len R)^2` (both equal `D_K.pi` there), so `c∞` has the same value
  (`acc_eq_of_agree`); and `c∞ = D_K.pi` on `ent R`, so at most a quarter of the row differs
  from `b = valB R c∞`.

## 11. `Concrete.lean`

Build `S : Sys` from `M : MachineFamily`: `E = Entry`, `Row = ℕ × List Bool`,
`rowOf w = (w.1, w.2.1)`, `idx = Prod.fst`, `len R = R.2.length`,
`ent R = univ.image (fun u => ⟨R.1, R.2, u⟩)`, `rows i l` = the image of the lists of length
`l` (for instance from `Fin l → Bool` via `List.ofFn`), `P R = M.P R.1 R.2`,
`tree R = M.tree R.1 R.2`. `qlen` from `M.len_le` (queries are in the support). Then
`main_sys S` gives `MainStatement M`: use `b = S.valB R c`; if a row has a value and
`valB = false` then it rejects.
