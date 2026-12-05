# Quadratic patch complexity and infinite first cohomology

**Problem (AMR-065-0013).** Does patch complexity $p(n)=O(n^d)$ force the rational Čech cohomology of a repetitive aperiodic $d$-dimensional tiling hull to have finite rank? [Julien, Problem 2.5.1](https://arxiv.org/pdf/1604.06280#page=8)

**Counterexample.** Color the unit square at $(i,j)\in\mathbb Z^2$ by $\mathbf 1_{p_{y_j}\mid i}$, where

$$
\ell(j)=\max\{k\ge 0:4^k\mid 3j+1\},\qquad
g(k)=\nu_2(k+1),\qquad y_j=g(\ell(j)),\qquad p_a=2^{a+1}.
$$

Here $\nu_2$ is the exponent of $2$ in a positive integer. Each level $\ell(j)=k$ occurs, since $\ell(j)\ge k$ specifies one residue class modulo $4^k$ and $\ell(j)\ge k+1$ specifies just one of its four refinements. Each value of $g$ occurs at arbitrarily large arguments, and $g(k)\le k$.

A finite patch whose rows have maximum level $M$ recurs under shifts by $4^{M+1}$ vertically and $2^{M+1}$ horizontally. This proves repetitivity. A translation preserving the tiling preserves the square grid, so its vector $(u,v)$ is integral. If $v\ne0$, let $b$ be the largest exponent with $4^b\mid v$. Choose a row $j$ with $\ell(j)>b$ and $g(\ell(j))\ne g(b)$. Then $\ell(j+v)=b$, so the two rows have different least horizontal periods. If $v=0$, then $u$ is divisible by every $p_a$. Hence the only period is zero. Repetitivity makes the hull minimal, so the closed invariant set of tilings with any given nonzero integer period is empty.

**Complexity.** For a square of $N$ rows and columns take the least $k$ with $N\le4^k$. There are $4^k<4N$ vertical starting residues. For each fixed residue, the rows of level less than $k$ are fixed and their periods divide $B=2^k$. At most one row has level at least $k$. Without that row there are at most $B$ horizontal phases. For each possible exceptional period $p_a\le N$, at most $\max(B,p_a)$ phases occur. Summing over these powers of two gives at most $2N+B\log_2 N$ phases. If $p_a>N$, the exceptional row contains either no $1$, leaving at most $B$ phases, or a single $1$. Its column then determines the phase modulo $B$, since $B\le N<p_a$ implies $B\mid p_a$. This adds at most $N$ patterns. Because $B<2\sqrt N$, the number per vertical residue is $O(N)$, giving $O(N^2)$ square patches. Radius-$n$ patches at tile centers are restrictions of square patches of side $O(n)$.

**Cohomology.** In any grid-aligned limit, each row is periodic of some type $a$ or has at most one $1$. This follows by taking a subsequence of approximating rows with fixed period or periods tending to infinity. Finite type $a$ is detectable in a window of length $2p_a+1$ by two consecutive occurrences of $1$ at distance $p_a$. Define a cellular cochain $c_a$ by giving an upward edge starting at height $j$ the indicator of type $a$ for row $j$, reversing the sign on downward edges and assigning zero on horizontal edges. These cochains depend on finite neighborhoods. They are closed because the two vertical edges of each unit square start in the same row and have opposite orientations in its boundary. Cellular pattern-equivariant cohomology with rational coefficients computes the rational Čech cohomology of this hull. [Sadun, §3](https://arxiv.org/pdf/math/0602066#page=5)

For each finite type $a$, translate vertically through rows $j_m$ with $\ell(j_m)\to\infty$ and $g(\ell(j_m))=a$, keeping horizontal phase zero. For every fixed $i\ne0$, the level at the shifted height $i$ is eventually the largest exponent $b$ with $4^b\mid 3i$, because $3(j_m+i)+1=(3j_m+1)+3i$. These translations therefore converge to a tiling $T_a$ whose middle row has type $a$ and whose other rows are independent of $a$.

If a finite linear combination $\sum_a\lambda_a c_a$ were the coboundary of a local vertex cochain, the coboundary identity would hold on the entire hull by locality. Its integral along a vertical segment would be the difference of two local endpoint values. Compare the same segment through height zero in $T_a$ and $T_b$, with endpoints farther from that row than the locality radius. The endpoint differences agree, while the integrals differ by $\lambda_a-\lambda_b$. Thus all coefficients are equal, and finite support forces them to vanish. The classes $[c_a]$ are linearly independent, so $\check H^1$ has infinite rank. $\square$

**Lean.** The module proves the exact divisibility relation for translated rows and the endpoint obstruction for local primitives, including the vanishing of finitely supported coefficients. The hull construction, its patch bound, and the cohomological identification appear in the proof above. [JulienTilings.lean](JulienTilings.lean)

Run `lake exe cache get` and `lake build` with Lean 4.19.0.
