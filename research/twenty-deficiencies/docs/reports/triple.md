# A bound on shared differences of three colours

Let $A,B,C$ be three distinct [good colour classes](residues.md) of a proper six-colouring through 546. Retain the residue 91 if it is good. For any subset $S$ of the cycle of order 182 put $r_S(d)=|\{x\in S:x+d\in S\}|$.

**For every shift $u$**, put $Y=A\cap(B-u)$. Then

$$
\sum_{d\ne0}r_Y(d)r_C(d)\le 3|Y||C|.
$$

Summing over all $u$ gives a constraint that can be applied before choosing an intersection,

$$
\boxed{\displaystyle\sum_{d\ne0} r_A(d)r_B(d)r_C(d)\le 3|A||B||C|.}
$$

Both hold for any number of deficient labels, with no assumption about the colours at 182 or 364. The [Lean proof](../../lean/Residues/Triple.lean) needs no external search.

## Proof

For fixed $u$ let $Z_v=Y\cap(C-v)$. Every difference in $Z_v$ avoids three colours in the lifted word, so [three_left](../../lean/Residues/Lifts.lean) gives $|Z_v|\le4$. Thus

$$
\sum_v |Z_v|^2 \le 4 \sum_v |Z_v| = 4|Y||C|.
$$

By the [second moment identity](energy.md) the left side equals $\sum_d r_Y(d)r_C(d)$. The zero difference contributes $|Y||C|$. Removing it proves the first inequality. Summing over $u$ uses $\sum_u r_{A\cap(B-u)}(d)=r_A(d)r_B(d)$ and $\sum_u |A\cap(B-u)|=|A||B|$.

## Use in a search

For any partial list of known differences the left side can only increase as further starts are found. Count both directions of every noncentral label and count 91 once. On the right use the prescribed final sizes, or sound upper bounds on them. A partial set's current size can be too small for a safe rejection. Each triple of distinct colours gives a separate test. This upper bound complements the [lower bounds on pair products](energy.md).

## Replay

Run `./scripts/check_triple.sh --replay` with Lean 4.37.0 and the optional proof checkers. [AuditTriple.lean](../../lean/AuditTriple.lean) states the final inequality with the start counts and the word hypothesis written out. The script checks the axiom lists for six declarations and runs leanchecker, leanchecker-paranoid and Nanoda.
