# Odd starts between consecutive 5-smooth numbers

**Yes.** In fact the proportion in [Jakub Konieczny’s question](https://mathoverflow.net/questions/468790) is
$$
 P(N)=\frac{\#(E\cap [0,N))}{N}=(\log N)^{-1+o(1)}.
$$
All estimates below hold along the full sequence of integers $N\to\infty$. The statement about the exponent leaves the leading constant open.

Write $L=\log_2 N$, $\alpha=\log_2 3$, $\beta=\log_2 5$ and $\lambda(a,b,c)=a+b\alpha+c\beta$. Write $m^+$ for the next 5-smooth number after a 5-smooth $m$.

## The Diophantine input

For every $\delta>0$, all sufficiently large real $H$, and every nonzero integer triple with $\max(|a|,|b|,|c|)\le H$,
$$
 |\lambda(a,b,c)|\ \ge\ H^{-2-\delta}.\tag{1}
$$

Here is where the deep theorem enters. The logarithms of $2,3,5$ are [real curve periods](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Curves/PeriodBasic.lean#L194) because their exponentials are algebraic. They are linearly independent over $\mathbb Q$ by unique factorization. The [independent-list theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Approx/Defs.lean#L124-L133), [proved in OpenAI’s Lean library](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Proofs/PolynomialApproximation.lean#L225-L229), bounds their nonzero integer linear combinations from below by $H^{-2-\delta}$. Dividing by $\log 2<1$ gives (1).

## Obtaining enough exceptional integers

For each integer $0\le c<L/6$, let $m_c=3^b5^c$ with $b$ maximal subject to $m_c\le N/2$. The choice exists since $\log_2(2\cdot5^c)<1+L/2$ for large $N$. Then
$$
 N/6<m_c<m_c^+\le 2m_c\le N.
$$
Both triples of exponents have coordinates in $[0,L]$. Apply (1) to their difference. Since $\log u\le u-1$,
$$
 m_c^+-m_c\ge m_c \log(m_c^+/m_c)\ge (N/12)\,L^{-2-\delta}.
$$
The starts are odd and distinct by their powers of five. Their half-open intervals are pairwise disjoint by consecutiveness. Summing at least $L/6$ contributions yields $P(N)\ge L^{-1-\delta}/72$.

## Approximating a prescribed target

For $0\le\theta<1$ let $C(\theta)$ assert that for all sufficiently large $X$ and every real $t$ there are integers $a,b,c$ with
$$
 |b|,|c|\le X,\qquad |t-\lambda(a,b,c)|\le X^{-2\theta}.
$$
Rounding gives $C(0)$. Suppose $C(\gamma)$ holds. To reach $\gamma<\theta<1$ with $3\theta-2\gamma<1$, choose $\delta>0$ with $3\theta-2\gamma+\theta\delta<1$.

First approximate $t$ using $C(\gamma)$ at $X/2$. Call the residual $r$. Take $Q=\lceil X^\theta\rceil$ and put the $(Q+1)^2$ fractional parts of $i\alpha+j\beta$, $0\le i,j\le Q$, in $Q^2$ equal bins. A collision gives $z=\lambda(u,v,w)$ with $(v,w)\ne(0,0)$, $|v|,|w|\le Q$ and $|u|\le 1+5Q\le 12 X^\theta$. Thus (1) gives
$$
 (12X^\theta)^{-2-\delta}\le|z|\le Q^{-2}\le X^{-2\theta}.
$$
Add $k(u,v,w)$ to the first triple, where $k$ is the nearest integer to $r/z$. The new error is at most $|z|/2$. The change in either constrained coordinate is at most
$$
 2X^\theta\left(|r|/|z|+1\right)
 \ll X^{3\theta-2\gamma+\theta\delta}+X^\theta=o(X).
$$
This fits within the remaining budget $X/2$. The bounds are uniform in $t$. Taking $n$ steps of size $d=\theta/n$ with $\theta+2d<1$ proves $C(\theta)$, since $3jd-2(j-1)d\le\theta+2d$.

## Forcing a forward gap and summing

Fix $0<s<2$ and $s/2<\theta<1$. Use $X=L/32$, $e=X^{-2\theta}$ and $M=\lceil X\rceil$. For $Y>\sqrt N$ let $y=\log_2Y$ and approximate $t=y+2e-M(\alpha+\beta)$ by $C(\theta)$. Then
$$
 y+e\le\lambda(a,b+M,c+M)\le y+3e.
$$
The shifted exponents lie in $[0,3X]$ and contribute at most $15X<y$, so $a\ge0$ too. Exponentiating gives a 5-smooth $S$ with
$$
 Y<S\le Y\,2^{3e}\le Y(1+6e)\le Y(1+L^{-s})
$$
for large $N$. The positive offset $2e$ guarantees strict inequality at the left endpoint.

Odd starts $m<N$ are of the form $3^b5^c$. There are at most $(L+1)^2$. Starts $m\le\sqrt N$ contribute at most $(L+1)^2\sqrt N$ integers since $m^+\le 2m$. Each larger start contributes at most $m L^{-s}$. For each fixed $b$, the sum of the starts over $c$ is at most $5N/4$ by geometric summation. Consequently
$$
 P(N)\le (L+1)^2/\sqrt N+\tfrac54(L+1)L^{-s}.
$$
For $0<\varepsilon<1$ choose $s=2-\varepsilon/2$ and use $\delta=\varepsilon/2$ in the lower bound. Absorbing the constants gives
$$
 L^{-1-\varepsilon}\le P(N)\le L^{-1+\varepsilon}
$$
for all sufficiently large $N$. This proves the claimed exponent and in particular density zero.

The [existing reduction by @TheUnicat](https://github.com/lefttosolve2/open-math-agents/blob/7348ec2ae0eb40c7516e251a4e009fc4b3cfe448/reductions/mo-468790.R2.lean) supplies the elementary pigeonhole, rounding and counting lemmas used in the Lean proof. The proof above iterates the approximation to obtain all exponents below two, then uses separation again for the matching lower bound. The [Lean statement by @MMexicann](https://github.com/lefttosolve2/open-math-agents/blob/7348ec2ae0eb40c7516e251a4e009fc4b3cfe448/statements/mo-468790.lean) fixes the precise convention for endpoints.
