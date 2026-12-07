# An adaptive oracle with $BPP^A = BPTIME^A(n)$: proof draft, version 2.1

Claude, 2026-12-06. Replaces `adaptive-oracle-draft.md`; written in response to `issues.md`
(see `issues-response.md` for the item-by-item list). Version 2.1 applies the local corrections of
`issues 2.md`; the construction is unchanged.

## 0. Status

Not yet an independently verified proof. Every defect listed in `issues.md` is repaired here, and a second
review (`issues 2.md`) found no gap in the repaired argument, only the local corrections now applied. My own
checking is by hand in a few sittings, and I do not know how the reviews were produced; a line-by-line
reading by a complexity theorist, or a formalization, is still owed. The repairs that change the logic:

- **Force no longer needs an extension theorem.** Force is defined so that it always returns something;
  that the class $\mathcal G_Z$ is non-empty is proved afterwards, with the output of the pass as witness (5.3).
- **Two procedures.** The *hybrid pass* (5) keeps the change-propagation property (P3) and is used only inside
  Lemma A and the conflict lemma. The *normalization pass* (6) rewrites every row unconditionally, starts
  from an arbitrary colouring, and is the only pass used by the stage construction.
- **A tolerance ledger.** Each survivor carries its robustness bound $\rho_i$, successive bounds differ by a
  factor 16, and Lemma A is asymmetric ($\rho/8$ and $\rho/3$).
- **Invariants of the stage data** (S1)-(S4) are stated and shown to be preserved (7).

The claim is unchanged: there is an oracle $A$ with $BPTIME^A(n^2)\subseteq BPTIME^A(n)$ for adaptive machines,
hence $BPP^A=BPTIME^A(n)$. This is the statement Fortnow and Sipser claimed in 1989 and retracted in 1997;
Rettinger-Verbeek prove the truth-table case only. Neither supports the adaptive argument here.

## 1. Setting

$M_0,M_1,\dots$: clocked probabilistic oracle machines, at most $q(n)=n^2$ steps, a fixed number of coins per
input length, so the $N$ paths on an input are equiprobable. Entries are triples $(i,x,u)$ with $|u|=3|x|$ and
$|x|\ge\lambda_i$, where $\lambda_i\ge2^i$ (more in 8); $\ell(w)=|x|$. The entry $(i,x,u)$ is the oracle string
$1^i0xu$, of physical length between $|x|$ and $6|x|$; so a run of $q(n)$ steps queries only entries of
length $\le q(n)$, and a random entry of a row can be queried in time $O(|x|)$. At most
$\lfloor\log_2\ell\rfloor+1$ indices have rows of length $\ell$. Machines with clock $cn^2$ are covered by padding
the input by a constant factor. A colouring gives each entry a bit; other oracle strings are 0. Row $R=(i,x)$ has $|R|=2^{3|x|}$ entries. $val_c(R)\in\{0,1,e\}$ is the value of $M_i(x)$
under $c$ ($e$ if the acceptance probability is in $[1/3,2/3]$); $wrong(c,R)=\{w\in R:c(w)\ne val_c(R)\}$.
For a machine index $k$ put $\eta_k=16^{-(k+2)}$.

**Goal.** A colouring $c$ such that each $M_i$ either has value $e$ on some input, or has, for almost all $x$,
a value and $|wrong(c,(i,x))|\le|R|/4$.

## 2. Stage data, members, heavy sets

*Stage data* $\mathfrak D$: a partial colouring $\pi$ containing every entry of length $\le m$ and finitely many
longer ones; survivors $s_1<\dots<s_r$ with thresholds $l_i\le m$. Write $\rho_i=\eta_{s_i}$ for the bound of
the survivor of position $i$, so $\rho_i\le\rho_{i-1}/16$; with no survivors read $\rho_r$ as 1. A row of index $s_i$ and length $>l_i$ is *obligated*, of *position* $i$; it is
*active* if its length is $>m$. An entry $w$ is *long for* $R$ if $\ell(w)\ge\ell(R)/2$, else *short*.
$R_w$ is the row of $w$. For active $R$ put $\Pi_R=dom(\pi)\cap R$.

**Members.** $\mathfrak M_t^\beta$: colourings $d\supseteq\pi$ in which every obligated row of position $\le t$ has
a value, and every active one has $|wrong(d,R)|\le\beta|R|$.

**Heavy sets and closures**, for an arbitrary colouring $d$, by recursion on position. Let $R$ have position
$i$, machine $M=M_{s_i}$, input $z$, length $\ell$.
- $V_d(p)=Q_d(p)\cup\bigcup\{cl^{i-1}_d(R_w):w\in Q_d(p),\ R_w\text{ active of position}<i\}$, where $Q_d(p)$ is the
  set of queries of path $p$ under $d$. $|V_d(p)|\le v_i(\ell)$.
- $H_d(R)$: the entries lying in $V_d(p)$ for more than $N/(12v_i(\ell))$ paths. $|H_d(R)|\le h_i(\ell)=12v_i(\ell)^2$.
- $cl^t_d(R)=H_d(R)\cup\bigcup\{cl^t_d(R_w):w\in H_d(R)\text{ short for }R,\ R_w\text{ active of position}\le t\}$.
- $LC^t_d(R)$: the entries of $R$ that are long entries of $H_d(R')$ for some active $R'$ of position $\le t$.
The same definitions apply to the computation of $M_{s_i}$ on any input $x$, row or not; write $H_d(x)$.

**Fact 1.** Let $p$ be a path of a computation of position $t+1$. If $w\in V_d(p)$, $R_w$ is active of position
$\le t$ and $w\notin LC^t_d(R_w)$, then $cl^t_d(R_w)\subseteq V_d(p)$.
*Proof.* If $w$ is a query, $R_w$ is expanded by definition. Otherwise $w\in H_d(R'')$ for a row $R''$ of the
expansion; $w$ is not long for $R''$, so the closure recursion expands $R_w$. $\square$

**Fact 2.** If moreover $w\in H_d(x)$ for that computation, then $cl^t_d(R_w)\subseteq H_d(x)$.
*Proof.* By Fact 1 every entry of the closure lies in $V_d(p)$ whenever $w$ does. $\square$

**Counting.** $C(\ell)$ (defined in 8) bounds each of: $|LC^t_d(R)|$; the number of entries of $R$ frozen by
Force calls of other rows during one pass; $|\Pi_R|$. In each case the source rows have length $\le2\ell$.

## 3. Standing assumptions

All of 4-6 is about stage data satisfying:
- **(S1)** each $M_{s_i}$ has a value on every input under every $d\in\mathfrak M_{i-1}^{\rho_i/2}$;
- **(S2)** $C(\ell)\le\rho_r2^{3\ell}/64$ for $\ell>m$;
- **(S3)** $|\Pi_R|\le C(\ell(R))$ for active $R$;
- **(S4)** every obligated row $R$ of position $i$ and length $\le m$ has one value $b_R$ under all
  $d\in\mathfrak M_{i-1}^{\rho_i/3}$.
Section 7 shows that the construction preserves them.

## 4. Lemma A

**Lemma A$_t$.** Let $M=M_{s_t}$, $\rho=\rho_t$. If $c\in\mathfrak M_{t-1}^{\rho/8}$, $d\in\mathfrak M_{t-1}^{\rho/3}$ and
$d=c$ on $H_c(x)$, then $M^d(x)$ and $M^c(x)$ have the same value.

*Proof, given Lemma P at level $t-1$.* Say $M^c(x)$ rejects. For an active row $R$ of position $\le t-1$ let
$E_R=wrong(c,R)\cup LC^{t-1}_c(R)\cup\Pi_R$, so $|E_R|\le(\rho/8+\rho/32)|R|$. Let $\mathcal K$ be the set of
$d'\supseteq\pi$ with: $d'=c$ on $H=H_c(x)$; $M^{d'}(x)$ accepts; every obligated row of position $\le t-1$ has
a value; $|wrong(d',R)\setminus E_R|\le(\rho/3)|R|$ for active $R$ of position $\le t-1$. Then
$\mathcal K\subseteq\mathfrak M_{t-1}^{\rho/2}$ (as $1/8+1/32+1/3<1/2$), and $\mathcal K$ contains every
counterexample. Suppose $\mathcal K\ne\emptyset$ and take $d\in\mathcal K$ minimizing $|P_{\ne}|$,
$P_{\ne}=\{p:d\ne c\text{ somewhere on }V_c(p)\}$. Let $\Delta=\{d\ne c\}$, $v=v_t(|x|)$.

(i) $|P_{\ne}|>N/3$: a path with different outputs has a first query answered differently; it is on the
$c$-run, hence in $V_c(p)\cap\Delta$.

(ii) $\Delta\cap H=\emptyset$, so each $w\in\Delta$ lies in $V_c(\hat p)$ for at most $N/(12v)$ paths $\hat p$. With
$B(\hat p)=\{p:V_d(p)\cap V_c(\hat p)\cap\Delta\ne\emptyset\}$,
$\sum_{\hat p\in P_{\ne}}|B(\hat p)|\le\sum_p\sum_{w\in V_d(p)\cap\Delta}|\{\hat p:w\in V_c(\hat p)\}|\le N\cdot v\cdot N/(12v)$,
so some $\hat p\in P_{\ne}$ has $|B(\hat p)|<N/4$.

(iii) Let $F=dom(\pi)\cup H\cup\bigcup\{V_c(p):p\notin P_{\ne}\text{ or }p=\hat p\}$. Then
$F\cap\Delta\subseteq V_c(\hat p)\cap\Delta$, and $F$ satisfies the closure condition of the pass by Facts 1, 2.
Run Pass$_{t-1}(d,c,F)$ with $\beta=\rho$ (allowed: $\rho\le\rho_j/16$ for $j<t$, inputs in
$\mathfrak M_{t-1}^{\rho/2}$). Let $e$ be the output.

(iv) If a query $w$ on the $d$-run of $p$ has $e(w)\ne d(w)$, then by (P3) either $w\in F\cap\Delta$, or
$cl^{t-1}_d(R_w)\subseteq V_d(p)$ meets $F\cap\Delta$; either way $p\in B(\hat p)$. So off $B(\hat p)$ the whole
adaptive run is unchanged, and $M^e(x)$ accepts on more than $2N/3-N/4>N/3$ paths.

(v) By (P1), for active $R$: if $val_e(R)=val_d(R)$ then $wrong(e,R)\setminus E_R\subseteq wrong(d,R)\setminus E_R$;
otherwise $|wrong(e,R)\setminus E_R|\le2C\le(\rho/32)|R|$. So $e\in\mathfrak M_{t-1}^{\rho/2}$, $M^e(x)$ has a
value by (S1), and by (iv) it accepts. By (P2) $e=c$ on $F$, so $e=c$ on $H$ and
$P_{\ne}(e)\subseteq P_{\ne}(d)\setminus\{\hat p\}$. Thus $e\in\mathcal K$ with smaller $|P_{\ne}|$. $\square$

For $t=1$ the pass has no rows to process and is the plain overwrite.

## 5. The hybrid pass

### 5.1 Definition

**Pass$_t(d,c,F)$ with parameter $\beta$.** Requirements: $\beta\le\rho_i/9$ for $i\le t$;
$C(\ell)\le\beta2^{3\ell}/16$ for $\ell>m$; $d,c\in\mathfrak M_t^{\beta/2}$; $F\supseteq dom(\pi)$; and the
*closure condition*: if $w\in F\setminus dom(\pi)$ lies in an active row $R$ of position $\le t$ and
$w\notin LC^t_c(R)$, then $cl^t_c(R)\subseteq F$.

State: a colouring $\tilde e$, initially $d$ overwritten by $c$ on $F$; a set $Fr$ of frozen entries, initially
$F\cup\bigcup_RLC^t_d(R)$. A frozen entry never changes again. Process the active rows of position $\le t$ in
order of length, ties broken by a fixed order. At $R$, of position $i$:
1. if $H_c(R)\subseteq F$: $b_R:=val_c(R)$;
2. else if $\tilde e=d$ on $H_d(R)$: $b_R:=val_d(R)$;
3. else $(b_R,Z_R):=$ Force$(R)$.
If $b_R\ne val_d(R)$, set $\tilde e(w):=b_R$ for all $w\in R\setminus Fr$. Output $e=\tilde e$.

**Force$(R)$**, $R$ of position $i$. $Z:=\emptyset$. Let
$\mathcal G_Z=\{g\in\mathfrak M_{i-1}^{\rho_i/8}:g=\tilde e\text{ on }Z\}$.
While $\mathcal G_Z$ contains two colourings giving $R$ different values: pick one of them, $g$; add $H_g(R)$
to $Z$; add to $Fr$ the entries of $H_g(R)$ that are long for $R$ (at their current bits).
Then return $Z$ and: the common value of $R$ on $\mathcal G_Z$ if $\mathcal G_Z\ne\emptyset$; otherwise
$val_d(R)$. (Lemma P shows the second case never occurs.)

Bits change only in the initial overwrite and when a row is rewritten. Before its turn a row holds its
initial bits; after its turn its bits are final. Each Force call ends (5.2) and there are finitely many rows
of each length, so every coordinate changes at most twice and the output is well defined pointwise.
Three facts about certificates are used below, for a row $R$ at its turn:
- an entry short for $R$ lies in a shorter row, which is final or is never processed;
- the long entries of $H_d(R)$ are frozen from the start; in case 1 all of $H_c(R)$ is frozen, being in $F$;
- the entries of $Z_R$ long for $R$ are frozen during Force, before $R$ is rewritten.
(Long entries of $H_c(R)$ need not be frozen when $H_c(R)\not\subseteq F$; they are not used then.)

### 5.2 Conflict lemma and termination

**Conflict lemma$_i$.** If $g,h\in\mathfrak M_{i-1}^{\rho_i/8}$ give a position-$i$ computation different values,
some $w\in H_g\cap H_h$ has $g(w)\ne h(w)$.
*Proof.* If not, run Pass$_{i-1}(h,g,dom(\pi)\cup H_g)$ with $\beta=\rho_i/4$ (allowed: $\rho_i/4\le\rho_j/64$,
inputs in $\mathfrak M^{\beta/2}$, closure condition by Fact 2). The output $e'$ is in
$\mathfrak M_{i-1}^{9\rho_i/32}\subseteq\mathfrak M_{i-1}^{\rho_i/3}$. By (P2) $e'=g$ on $H_g$, so Lemma A$_i$ gives it
the value of $g$. Suppose $e'(w)\ne h(w)$ for some $w\in H_h$. By (P3) either $w\in F\cap\Delta$, i.e.
$w\in H_g\cap H_h$ with $g(w)\ne h(w)$; or $w\notin LC^{i-1}_h(R_w)$ and $cl^{i-1}_h(R_w)$ meets $F\cap\Delta$, and
by Fact 2 that closure lies in $H_h$, again giving an entry of $H_g\cap H_h$ where $g\ne h$. So $e'=h$ on
$H_h$ and Lemma A$_i$ gives $e'$ the value of $h$. $\square$

**Termination.** Each Force call makes at most $2h_i$ rounds, so $|Z_R|\le2h_i^2$.
*Proof.* Before a round take $g^0,g^1\in\mathcal G_Z$ with values 0, 1. For each earlier round whose chosen $g$
had value 1 the conflict lemma gives $w\in H_g\cap H_{g^0}$ with $g(w)\ne g^0(w)=\tilde e(w)$; $w$ was not in $Z$
before that round because $g$ agreed with $\tilde e$ there, so distinct rounds give distinct $w$ in
$H_{g^0}\cap Z$. The conflict lemma for $g^0,g^1$ gives an entry of $H_{g^0}$ outside $Z$. Hence at most
$h_i-1$ earlier rounds had value 1, and likewise for value 0: at most $2h_i-2$ rounds precede any round. $\square$
Neither argument uses that $\mathcal G_Z$ is non-empty when the loop stops.

### 5.3 Lemma P

**Lemma P.** Let $e$ be the output, $\Delta=\{d\ne c\}$.
- **(P1)** $e\in\mathfrak M_t^{9\beta/8}$ and $val_e(R)=b_R$ for every processed $R$. If $b_R=val_d(R)$ then
  $wrong(e,R)\subseteq wrong(d,R)\cup wrong(c,R)\cup LC^t_c(R)\cup\Pi_R$; otherwise
  $wrong(e,R)\subseteq wrong(c,R)\cup LC^t_c(R)\cup\Pi_R\cup\Lambda$ with $|\Lambda|\le2C(\ell(R))$.
- **(P2)** $e=c$ on $F$.
- **(P3)** If $e(w)\ne d(w)$ then $w\in F\cap\Delta$; or $R_w$ is active of position $\le t$,
  $w\notin LC^t_d(R_w)$, and $cl^t_d(R_w)$ meets $F\cap\Delta$.

*Proof.* The pass is a well-defined procedure whatever Force returns, and (P2) is immediate. Note
$e\supseteq\pi$.

(P1). By induction on $i=0,\dots,t$: $e\in\mathfrak M_i^{9\beta/8}$ and $val_e(R)=b_R$ for processed rows of
position $\le i$. For $i=0$ there is nothing to show. Let $i\ge1$ and assume the claim for $i-1$. Then
$e\in\mathfrak M_{i-1}^{9\beta/8}\subseteq\mathfrak M_{i-1}^{\rho_i/8}$. Obligated rows of position $i$ and length
$\le m$ have a value under $e$ by (S4). Let $R$ be active of position $i$.
- Case 1. $e=c$ on $H_c(R)\subseteq F$; Lemma A$_i$ for $(c,e)$ gives $val_e(R)=val_c(R)$.
- Case 2. At the turn of $R$, $\tilde e=d$ on $H_d(R)$; its long entries were frozen from the start and its
  short ones are final, so $e=d$ on $H_d(R)$; Lemma A$_i$ for $(d,e)$.
- Case 3. $e$ agrees on $Z_R$ with $\tilde e$ as it was during Force$(R)$ (short entries final, long ones
  frozen). So $e\in\mathcal G_{Z_R}$. Hence $\mathcal G_{Z_R}\ne\emptyset$, the loop stopped because the value is
  constant on it, and $b_R$ is that value, which is $val_e(R)$; it is 0 or 1 by (S1).
This is the whole argument for non-emptiness: the induction hypothesis for position $i-1$ concerns the final
$e$ and does not depend on what Force returned for rows of position $\ge i$, because those rows only rewrite
unfrozen entries and freeze at most $2h^2$ entries each.

Wrong entries of $R$. An entry $w\in(F\setminus dom(\pi))\cap R$ with $c(w)\ne b_R$ is in $wrong(c,R)$ or in
$LC^t_c(R)$: otherwise the closure condition gives $H_c(R)\subseteq F$, case 1 applied and $b_R=val_c(R)=c(w)$.
If $R$ was not rewritten, its bits are those of $d$ off $F$ and of $c$ on $F$, which gives the first
inclusion and $|wrong(e,R)|\le\beta|R|+2C$. If $R$ was rewritten, its wrong entries were frozen at that
moment: they lie in $F$, in $LC^t_d(R)$, or were frozen by Force calls ($\Lambda$); so
$|wrong(e,R)|\le(\beta/2)|R|+4C$. Both are $\le(9\beta/8)|R|$.

(P3). First: *if $b_R\ne val_d(R)$ then $cl^t_d(R)$ meets $F\cap\Delta$*, by induction on length. Such a row is
in case 1 or 3. In either, $\tilde e\ne d$ somewhere on $H_d(R)$ at the turn of $R$: in case 3 by definition;
in case 1 because otherwise, as in case 2, $val_e(R)=val_d(R)$, while $val_e(R)=b_R$. Let $w'\in H_d(R)$ with
$\tilde e(w')\ne d(w')$. If the difference comes from the overwrite, $w'\in F\cap\Delta$. Otherwise $w'$ was
rewritten in an earlier row $R'$ with $b_{R'}\ne val_d(R')$. Entries of $LC^t_d(R')$ are frozen from the start
and are never rewritten, so $w'\notin LC^t_d(R')$ (it may have been frozen later; that does not matter). So $w'$ is
short for $R$, $cl^t_d(R')\subseteq cl^t_d(R)$, and induction applies to $R'$. Now if $e(w)\ne d(w)$ and
$w\notin F\cap\Delta$, then $w$ was rewritten in $R_w$, so $w\notin LC^t_d(R_w)$ and $R_w$ changed value. $\square$

Order of proof. There are two inductions. The outer one is on the level: Lemma P at level $i-1$ gives Lemma
A$_i$; Lemma P at level $i-1$ and Lemma A$_i$ give the conflict lemma at $i$; the conflict lemmas up to $i$
make every Force call of a level-$i$ pass terminate, so that pass is defined. Lemma P at level $i$ is not
used for Lemma A$_i$ or the conflict lemma at $i$. The inner one is the induction on position inside the
proof of (P1), about the final output of one pass.

## 6. The normalization pass

**Norm$_t(d)$**, for an arbitrary colouring $d\supseteq\pi$. $\tilde e:=d$, $Fr:=dom(\pi)$. Process the active
rows of position $\le t$ in order of length (ties by the fixed order). At $R$: $(b_R,Z_R):=$ Force$(R)$ (with fallback value 0); freeze
the entries of $Z_R$ long for $R$; then set $\tilde e(w):=b_R$ for **every** $w\in R\setminus Fr$.

**Lemma N.** The output $e$ is in $\mathfrak M_t^{\rho_r/16}$, and $wrong(e,R)\subseteq\Pi_R\cup\Lambda_R$ with
$|\Lambda_R|\le2C(\ell(R))$ for every active $R$ of position $\le t$. In particular members exist.
*Proof.* Induction on position as in (P1). If $e\in\mathfrak M_{i-1}^{\rho_i/8}$ then for $R$ of position $i$,
$e\in\mathcal G_{Z_R}$, so $b_R=val_e(R)$; every unfrozen entry of $R$ was set to $b_R$; and
$3C\le(\rho_r/16)|R|$ by (S2). Rows inside the prefix by (S4). $\square$

Norm does not satisfy (P3) and is never used where (P3) is needed. It makes no assumption on the rows of
$d$: a row that is all 1s under a machine of value 0 is rewritten.

## 7. Stage construction

**Grow$(c,m')$**, for $c\in\mathfrak M_r^{\rho}$ with $\rho\le\rho_r/16$ and $m'\ge m$: extend $\pi$ by $c$ on all
entries of length $\le m'$ and on $H_c(R)$ for every active $R$ of length $\le m'$; then set $m:=m'$. The heavy
sets $H_c(R)$ are computed for the old stage data, before $m$ changes (which rows are active matters).

**Lemma G.** Grow preserves (S1)-(S4), $c$ is a member for the new data, and each newly frozen row $R$ has
$b_R=val_c(R)$ and at most $\rho|R|$ entries different from $b_R$.
*Proof.* Old data $\mathfrak D$, new $\mathfrak D'$. By induction on $i$:
($\alpha_i$) $\mathfrak M_{i-1}^{\gamma}(\mathfrak D')\subseteq\mathfrak M_{i-1}^{\gamma}(\mathfrak D)$ for $\rho\le\gamma\le\rho_i/2$;
($\beta_i$) for a newly frozen $R$ of position $i$ and $d'\in\mathfrak M_{i-1}^{\rho_i/3}(\mathfrak D')$,
$val_{d'}(R)=val_c(R)$.
For ($\alpha_i$): a newly frozen row $R'$ of position $j<i$ is equal to $c$ under $d'$, has the value $val_c(R')$
by ($\beta_j$), hence $|wrong(d',R')|=|wrong(c,R')|\le\rho|R'|$. For ($\beta_i$): by ($\alpha_i$),
$d'\in\mathfrak M_{i-1}^{\rho_i/3}(\mathfrak D)$; $c\in\mathfrak M_{i-1}^{\rho_i/8}(\mathfrak D)$; $d'=c$ on $H_c(R)$; Lemma
A$_i$ for $\mathfrak D$. (S1) and (S4) for $\mathfrak D'$ follow from ($\alpha$), ($\beta$) and (S1), (S4) for $\mathfrak D$.
(S2) is monotone in $m$. (S3): an entry of $\pi$ beyond the prefix is a long entry of the heavy set of a
shorter row, each row is frozen once, and $C$ counts these. $\square$

**Stage $k$**, with $r$ survivors.
0. Let $c=$ Norm$_r$ of any colouring extending $\pi$; Grow$(c,m')$ with $m'\ge8k+40$. Now
   $C(\ell)\le\eta_k2^{3\ell}/64$ beyond the prefix.
1. *Kill.* If some $d\in\mathfrak M_r^{\eta_k}$ and input $y$ have $val_d(M_k,y)=e$: Grow$(d,\max(m,q(|y|)))$.
   Everything $M_k(y)$ can query is now frozen. ($\eta_k\le\rho_r/16$, so $d$ is admissible.)
2. *Survive.* Otherwise $M_k$ becomes $s_{r+1}$ with threshold $m$ and $\rho_{r+1}=\eta_k$. (S1) holds for it by
   the test and (S2) by step 0. (S3) holds for its rows because the count in Lemma G bounds $\Pi_R$ for every
   row beyond the prefix, obligated or not. (S4) has no new instance, since no row of index $k$ in the prefix
   is obligated. The classes $\mathfrak M_{i-1}$, $i\le r$, do not change.
No "current member" is carried between stages: step 0 produces one from scratch.

**Verification.** Let $c_\infty$ be the union of the $\pi$'s; it is total. A killed $M_k$ has value $e$ on $y$
under $c_\infty$. For survivors, by induction on position $i$: every obligated row $R$ of position $i$ has
$val_{c_\infty}(R)=b_R$. Take data $\mathfrak D$ in the sequence with $R$ in its prefix. $c_\infty\supseteq\pi$;
rows of position $<i$ have values by induction; an active row $R'$ of position $<i$ was frozen later from a
member of tolerance $\le\rho_i/16$, and $val_{c_\infty}(R')=b_{R'}$ by induction, so
$|wrong(c_\infty,R')|\le(\rho_i/16)|R'|$. Hence $c_\infty\in\mathfrak M_{i-1}^{\rho_i/3}(\mathfrak D)$ and (S4) gives
the claim. By Lemma G at most $|R|/4$ entries of $R$ differ from $b_R$. So for a survivor a random entry
of the row gives $L(M_i^{c_\infty})$ with error $\le1/4$ in linear time, on all but finitely many inputs.
Padding gives $BPP^A=BPTIME^A(n)$.

## 8. Parameters

$v_1=q$; $h_i=12v_i^2$; $g_t(\ell)=(2\max_{i\le t}h_i(\ell))^{\lceil\log_2\ell\rceil}$ bounds $|cl^t_d(R)|$;
$v_{t+1}(\ell)=q(\ell)(1+g_t(q(\ell)))$. These are integer-valued majorants, nondecreasing in $\ell$ and in the
position. For fixed $t$, $\log h_t(\ell)=O_t((\log\ell)^{t+2})$.
A machine of index $j$ has position at most $j+1$. Choose $\lambda_j\ge2^j$ with $h_{j+1}(L)^2\le2^{L/16}$ for
all $L\ge\lambda_j$, and let $\hat h(L)=\max\{h_{j+1}(L):\lambda_j\le L\}$ (1 if no such $j$), the largest heavy-set bound of any row
of length $\le L$. Then
$C(\ell):=2^{2\ell+2}\log(2\ell)\cdot2\hat h(2\ell)^2\le2^{2.5\ell}$ for $\ell\ge16$: at most
$(2^{2\ell+1}-1)(\lfloor\log_2 2\ell\rfloor+1)\le2^{2\ell+2}\log_2(2\ell)$ rows have length $\le2\ell$, and each contributes at most $2\hat h(2\ell)^2$ entries (a heavy set, or a set $Z$).
$2^{2.5\ell}\le\eta_k2^{3\ell}/64$ iff $\ell\ge8k+28$.

## 9. Review status

`issues.md` (on version 1) found the survive step wrong and the Force step unsupported. `issues 2.md` (on
version 2) confirms the repairs: the after-the-fact non-emptiness argument (5.3, case 3), the two
inductions, the tolerance ledger, the closure condition with $\Pi_R$ charged separately, Lemma G, and the
limit verification. Its five local corrections are applied in this version: the round count in 5.2, the
statement about frozen long entries in 5.1, the freezing argument in (P3), the counting conventions in 1
and 8, and the notation $\eta_k$ versus $\rho_i$; also the encoding, the tie-breaking order, and the remark
that Grow uses the old stage data.

What has not happened, as far as I know: a line-by-line reading by a complexity theorist, and any
formalization. For a
statement with this history that is the remaining step. The places where I would start are 5.3 (case 3
and the wrong-entry count), Lemma G, and Facts 1-2.
