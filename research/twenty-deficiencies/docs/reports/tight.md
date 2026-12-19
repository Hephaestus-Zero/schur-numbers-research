# Two missing translates force a period at equality

Let A, B and C be pairwise disjoint subsets of the cycle of order 182. Assume A and B are symmetric under negation. Suppose that whenever all differences of a set are common to the difference sets of A, B and C, that set has at most four elements. This last property follows from the lifted word in [the residue argument](residues.md). It is also enough to assume that all intersections of one translate of each class have size at most four.

For $X=A\cap(B-s)$ we have

$$
 |X|\,|C|\le720,\qquad |X|\,|C|=720\ \Longrightarrow\ s=91.
$$

The result is independent of the total size of the three classes. [Tight.intersections](../../lean/Residues/Tight.lean) proves both statements. [AuditTight](../../lean/AuditTight.lean) spells out the hypotheses on predicates on the 182 residues. Run `./scripts/check_tight.sh --replay` from the project root. All six axiom reports, leanchecker and leanchecker-paranoid passed. Nanoda checked 1,825 declarations.

## The missing translates

At zero shift X is empty. Otherwise let $f_X(t)$ count the points $x\in X$ with $x+t\in C$. Every count is at most four. The counts at 0 and s vanish by disjointness. Summing over t gives the claimed bound $4(182-2)=720$. Both empty positions matter. The older bound of 728 still applies to an arbitrary set of points whose differences occur in A and B. Such a set need not be an intersection.

## Why the only possible equality shift is 91

Let $Y=B\cap(A-s)$. Reflection $x\mapsto -s-x$ sends X bijectively to Y. They are disjoint. At equality both counting functions equal four everywhere except at 0 and s, where both vanish.

Fix z. Count pairs $x\in X,y\in Y$ with $x+y-z\in C$. Summing first over x or first over y gives

$$
 \sum_{x\in X} f_Y(x-z)=\sum_{y\in Y} f_X(y-z).
$$

Both sides start from the same total and lose four for each occurrence of z or z+s. Thus

$$
 1_X(z)+1_X(z+s)=1_Y(z)+1_Y(z+s).
$$

Since X and Y are disjoint, membership alternates along s. In particular $X+2s=X$. Summing the coordinates modulo 182 gives $2s|X|=0$. Multiply by $|C|$ to get $1440s=0$ modulo 182. The gcd is two, so the only nonzero possibility is 91.

## A use at the next threshold

Suppose the three classes have 138 points in total, with $|B|,|C|\le40$. At a nonzero shift other than 91, write $q=|(A-s)\cap C|$. Then $q\le21$ by the four-colour bound and $q|B|\le719$ by the result above. This gives $q+|B|\le57$. At 91 the weaker sum bound is 58. Interchange B and C for the other intersection.

Put $Z=G\setminus(A-A)$ and let H be the 44 unused points. If $s\in Z$, the translate $A-s$ avoids A. It must hit H at least $138-2\cdot57=24$ times, or at least 22 times at 91. Two distinct shifts from Z cannot both be 91. Their two translates overlap in at least $24+22-44=2$ points. Thus $Z-Z=A-A$.

Now use $A\subseteq Z$ and $91\notin A$, as in the trimmed word problem. Every difference outside Z has witnesses in A itself, so both witnesses avoid 91. Applying the overlap count to those witnesses gives at least $24+24-44=4$ representations. The same catalogue of thick sets is available at the lower threshold. This handles the small-second-class reduction. The balanced case still requires a separate calculation.
