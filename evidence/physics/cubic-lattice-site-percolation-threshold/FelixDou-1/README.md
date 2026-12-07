# An upper bound of 0.43625 for site percolation on the simple cubic lattice

For independent nearest-neighbour site percolation on the infinite simple cubic lattice, the enclosure is

$$
12613/50000 = 0.25226 < p_c \leq 349/800 = 0.43625.
$$

The upper endpoint comes from a comparison between $3\times3\times3$ blocks and independent sites on another copy of the cubic lattice. Caleb Ashton previously reported $p_c\leq 0.4427$ using a designated component of at least six sites. We let the minimum size depend on which sites of the incoming face the parent can reach. All block probabilities are rebuilt from site configurations. The lower endpoint is an exact evaluation of a published inequality. [Ashton's argument](https://kaust-a-laut.github.io/pdfs/z3-site-upper-bound-0.4427-proof.pdf) · [Archived prior work](https://doi.org/10.5281/zenodo.23489793)

## Block rule

Tile the lattice by translates of $B=\{0,1,2\}^3$ on the grid $3\mathbb Z^3$. In each block let $C$ be its unique largest open nearest-neighbour component. Set $C=\varnothing$ if the maximum is tied or the block is empty. Two opposing faces use the same two tangential coordinates. Their sites at matching coordinates are nearest neighbours.

Suppose an active parent offers a set $U$ on a fresh block's entry face. The new block succeeds exactly when $C$ meets $U$ and $|C|\geq t(U)$. Its outgoing footprint on a face is the entire trace of $C$. Encode a face by bits $3y+z$, and replace an offered mask by the least integer obtained under the eight symmetries of the square. The default threshold is three. The dictionary `MIN_SIZE` gives every exception, with thresholds four, five or six. For example, an offer consisting of one corner requires six sites. The rule is the same on all six faces.

## Why the finite test implies percolation

Condition on the origin block being all open, an event of probability $p^{27}>0$. Explore active blocks in breadth-first order. When processing a block, assign all its previously unassigned neighbours success or failure. Each block is tested once. Every successful block has an open connection to the origin through its parent.

Write $r(U)$ for the success probability of a fresh block with offer $U$, and $A_U$ for its success event. Keep the internals of a successful block hidden until processing it. The history may include the full configurations of already processed blocks, their test results, and the offered masks for their children. Conditional on this history, an unprocessed successful block with offer $U$ has the original block law conditioned on $A_U$. It has been tested only by its parent. Given its configuration, the tests on its fresh neighbours are independent because they use separate, previously untouched blocks.

For a nonroot block put the incoming face at $x=0$. Let $T_i$ be the trace on each of the other five faces. Conditional on $A_U$, the vector of five potential child indicators has the mixture of product laws with success probabilities $r(T_i)$. Taking a subset of coordinates gives the law for the actual fresh neighbours. The program checks, for every nonempty $U$ and every increasing event $E\subseteq\{0,1\}^5$,

$$
\Pr_p(A_U,\; \text{child vector}\in E) \geq r(U)\,\Pr\{\operatorname{Bernoulli}(q)^{\otimes5}\in E\}.
$$

The root check is $r(\text{full face})\geq q$ for each of its six independent tests. By the finite stochastic domination theorem these inequalities give a coupling with independent Bernoulli-$q$ labels below the block indicators. At each step use a coupling of the **joint** child vector given the history before revealing the active block. Given the observed vector, generate the comparison labels from that coupling with fresh randomness. Then reveal the active block. Those labels supply no further information about the hidden configurations of its children once their indicators and parent configuration are known. This preserves the conditional law used at the next step. The comparison labels on each new batch have product law given the past. Equivalently, they can be read from an independent field by deferred decisions. Take an independent comparison label at the root and complete unexamined sites with independent labels. [Strassen's theorem](https://doi.org/10.1214/aoms/1177700153)

If the exploration stops, every neighbour of its finite active set has been tested, so any comparison-open path from the root stays in that set. If it continues forever, infinitely many distinct blocks connect to the origin in the original lattice. Consequently $\theta(q)>0$ implies $\theta(p)>0$. Campanino and Russo proved $p_c<1/2$, giving $\theta(1/2)>0$. Each row below uses the preceding percolating density as its input. The last column bounds the smallest conditional probability difference over all nontrivial increasing events and nonempty entry masks, rounded down. [Campanino and Russo, 1985](https://doi.org/10.1214/aop/1176993004)

| Known percolating $q$ | Verified percolating $p$ | Minimum margin, at least |
|---:|---:|---:|
| 0.5 | 0.464 | 0.002310 |
| 0.464 | 0.45 | 0.003514 |
| 0.45 | 0.443 | 0.002386 |
| 0.443 | 0.439 | 0.000624 |
| 0.439 | 0.4375 | 0.000687 |
| 0.4375 | 0.4368 | 0.000371 |
| 0.4368 | 0.4364 | 0.000038 |
| 0.4364 | 0.43625 | 0.000045 |

## Enumeration and error bounds

Run `python -I run.py` using Python 3.12 and NumPy 2.2.6. The final stdout line gives the rational enclosure. The margins go to stderr.

* A configuration is three nine-bit $x$-planes. For the first two planes take one representative of each orbit under the common face symmetry group. Enumerate all 512 third planes. Weight by the orbit size of the pair, then average each histogram over the eight simultaneous transformations of the entry mask and exit directions. This restores the full labelled distribution because, for each transformation, the third plane still runs over every possibility. As a check, the total multiplicity with $k$ open sites must equal $\binom{27}{k}$.
* Repeated nearest-neighbour expansion inside the cube enumerates its components. The exact census records occupied-site count, component size bucket and entry trace. For $p=a/b$ each configuration with $k$ open sites has numerator $a^k(b-a)^{27-k}$ over denominator $b^{27}$. Summing over eligible buckets and traces intersecting $U$ gives $r(U)$ exactly.
* For the outgoing calculation use rates $\lfloor 2^{18}r(T_i)\rfloor/2^{18}$. Independent uniform variables couple these to the true child indicators coordinatewise from below. For each representative, round its orbit-weighted mass down to units of $2^{-49}$, then round down both branches at every one of the five Bernoulli splits. The resulting atom masses lower-bound the atoms of the product law with rounded rates. Summing them on an increasing event therefore lower-bounds its true probability. The conditioning denominator $r(U)$ remains exact.
* Histogram arithmetic is integral. Before symmetrization the total is at most $2^{49}$ units, and afterwards it is at most $8\cdot2^{49}$. The code checks the largest individual multiplication before doing it in signed 64-bit arithmetic. Summing disjoint atoms or disjoint masks stays within those total mass bounds. Final rational products use Python integers.
* There are 101 symmetry classes among the 511 nonempty incoming masks. Every increasing event in dimension $n+1$ is uniquely a pair of increasing events in dimension $n$, with the zero-coordinate slice contained in the one-coordinate slice. This generates all 7,579 nontrivial events for five children. Both omitted events satisfy the comparison by equality.

During development a second implementation traversed the adjacency lists for all 134,217,728 labelled configurations. Its 57,344 counts agreed exactly with the symmetry-reduced census. It also checked the last link directly at all 511 incoming masks, using a separate enumeration of increasing events and different dyadic rounding precisions. Its smallest conditional margin exceeded 0.000031.

## Published lower bound

Georgakopoulos and Panagiotis give $f(r(p_c))<9.3835=18767/2000$, where $r(p)=(1-p)/p$ and $f(r)=(1+r)^{1+r}/r^r$. This follows from their site-animal inequality and Barequet and Shalah's upper bound on the polycube growth constant. The composition is strictly decreasing. At $p=a/b=12613/50000$, raising $f(r(a/b))>18767/2000$ to the power $a$ gives the integer check $b^b 2000^a>a^a(b-a)^{b-a}18767^a$, performed by the program. [Georgakopoulos and Panagiotis, eq. (16)](https://arxiv.org/html/2107.06272) · [Barequet and Shalah](https://doi.org/10.1007/s00453-022-00948-6)
