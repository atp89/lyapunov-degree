# Minimum global Lyapunov degree for a family of damped planar centers

**Amos Poznanski · Informal research note · 16 December 2026**

This note gives a proposed exact degree formula and an argument for it. The Lean files prove only the two algebraic statements in the [README](README.md). In particular, the reduction from dynamics to a logarithmic derivative, the uniform asymptotics, the general many-factor argument and the coordinate comparison below have not been formalized. Historical priority and independent review remain open.

## A cubic example

Put $A=x^2+y^2$, $B=x^2+2y^2$ and let $J(u,v)=(-v,u)$. Consider

$$
\dot z=\theta B J\nabla A+(1-\theta)A J\nabla B-3z,\qquad 0<\theta<1.
$$

Every system in this family has the same decay law for $I=A^\theta B^{1-\theta}$, namely $\dot I=-6I$. For $\theta=2/5$, the candidate $A^2B^3$ has degree ten. Why can a polynomial with unrelated coefficients, or a rational function with a large denominator, fail to do better? The motion at large radius forces a common leading growth rate in every direction. This imposes integer multiplicities on the two factors. The argument below predicts minimum degree ten, and nonexistence of a polynomial certificate for irrational $\theta$.

## Family and statement

Take positive integers $p,q,k$, distinct positive $\lambda_i$, positive real $\rho_i$ summing to one, and constants $\omega,a>0$. Write

$$
A_i=x^{2p}+\lambda_i y^{2q},\qquad
I=\prod_i A_i^{\rho_i},\qquad
G=\sum_i \rho_i\left(\prod_{j\ne i} A_j\right) J\nabla A_i .
$$

Use the polynomial vector field $f=\omega G-a(qx,py)$ and assume $s=2pqk-p-q>0$. Let $S$ be a polynomial automorphism of the real plane fixing zero, with polynomial inverse and component degrees $d_x,d_y$. In the new coordinates $z=S(v)$ the dynamics are $\dot v=DS(v)^{-1}f(S(v))$, where the inverse acts on the Jacobian matrix.

Consider continuous certificates vanishing at zero, positive and differentiable off zero, with strictly negative derivative along the vector field at every nonzero point. The polynomial cost is total degree. For rational certificates require additionally that the function tend to positive infinity at infinity and have a reduced denominator nonzero off zero. Charge the reduced numerator's total degree. All conditions are global.

**Claim.** Let $N$ be the least positive integer for which every $N\rho_i$ is integral, or infinity if none exists. The minimum cost in either class is

$$
D(S)=2N\max\{p d_x,q d_y\}.
$$

Infinity means the class is empty. The optimum over polynomial automorphisms is $2N\max(p,q)$, attained in the original coordinates.

## Decay and construction

Under $D_R(x,y)=(R^q x,R^p y)$, $I$ has weight $2pq$ and $G(D_R u)=R^sD_R G(u)$. Off zero, $G=(\prod_i A_i)J\nabla\log I$. Thus $\dot I=-2pqa I$. The function $I$ is proper and positive off zero, so forward solutions are bounded, exist globally and converge to zero. Its sublevels also give Lyapunov stability.

The oval $M=\{I=1\}$ is compact. It is connected because the continuous map $u\mapsto D_{I(u)^{-1/(2pq)}}u$ sends the Euclidean unit circle onto it. Each weighted ray crosses that circle exactly once. The weighted Euler identity makes $M$ regular and $G$ never vanishes there. Its flow $\psi_\tau$ therefore traverses $M$ periodically with some period $T_0>0$.

For finite $N$, $(I\circ S)^N$ is a polynomial with derivative $-2pqaN(I\circ S)^N$. Its degree is the displayed value. In a factor of equal component degrees the leading even powers with positive coefficients cannot cancel over the reals. Degrees add under multiplication.

## A uniform comparison at infinity

Pull any admissible certificate back to $z$ by $S^{-1}$ and write it as $L=P/Q$, using $Q=1$ for polynomials. A polynomial automorphism and its inverse preserve escape to infinity. Give $x,y$ weights $q,p$ and write $P_*,Q_*$ for the leading weighted parts. Put $m=\mathrm{wt}(P)-\mathrm{wt}(Q)$. For a polynomial $m>0$ by nonconstancy. For a proper rational function $m>0$ by evaluating on a weighted ray where $P_*Q_*\ne0$. Such a ray exists because the product is a nonzero polynomial. Normalize a point on it to $u_0\in M$. Then

$$
L(D_Ru_0)=c R^m(1+o(1)),\qquad c=P_*(u_0)/Q_*(u_0)>0.
$$

The exact solution from $D_Ru$ for $u\in M$ is

$$
z(t)=D_{R e^{-at}}\psi_{\omega R^s(1-e^{-ast})/(as)}(u).
$$

Differentiating uses precisely the homogeneity of $G$. In going from radius $r_1$ to $r_2\le r_1$ the angular time is $\omega(r_1^s-r_2^s)/(as)$.

For any $u\in M$ choose angular times $\tau_+,\tau_-\in[0,T_0]$ going from $u_0$ to $u$ and from $u$ to $u_0$, respectively. Set $r_\pm^s=R^s\pm as\tau_\pm/\omega$ for sufficiently large $R$. Forward motion and monotonicity give

$$
L(D_{r_-}u_0)\le L(D_Ru)\le L(D_{r_+}u_0).
$$

Both $r_\pm/R$ tend uniformly to one since $s>0$. Hence $L(D_Ru)/R^m\to c$ uniformly on $M$. This also controls exceptional directions where the leading denominator vanishes. No division in those directions was necessary.

## The arithmetic step

By homogeneity, wherever $P_*Q_*\ne0$ we have

$$
P_*/Q_*=c I^{m/(2pq)}.
$$

Specialize at $y=1$. Both leading parts remain nonzero polynomials in $X=x$ since distinct weighted monomials have distinct $x$ powers. Set $U=P_*(X,1)$, $V=Q_*(X,1)$ and $B_i=X^{2p}+\lambda_i$. Logarithmic differentiation on an open real interval gives the rational identity

$$
\frac{U'V-UV'}{UV}=\sum_i \frac{m\rho_i}{2pq}\frac{B_i'}{B_i}.
$$

Clearing denominators gives a polynomial identity, so it remains valid over the complex numbers. Each $B_i$ has simple roots since its roots are nonzero. Distinct factors share none. At any root of $B_i$ the difference of the orders of $U,V$ is therefore $m\rho_i/(2pq)$, an integer. This uses the identity in `LyapunovDegree.residue` after removing one linear factor. Summing shows that $m/(2pq)$ is a positive integer clearing all weights. Consequently $N$ must be finite and divide $m/(2pq)$.

In the two-factor case with weights $i/(i+j)$ and $j/(i+j)$ in lowest terms, the cleared equation is exactly the one in `LyapunovDegree.two_factor` with $T=2pq(i+j)$, $n=m$ and factors $B_1,B_2$ over the complex numbers. This identifies the precise interface with Lean. For irrational weights the preceding individual order argument applies directly.

## Recovering ordinary degree

Choose a real direction $v_0$ where both leading components of $S$ are nonzero. On $v=t v_0$, as $t\to+\infty$ the radius $R=I(S(v))^{1/(2pq)}$ is asymptotic to a positive constant times $t^K$, with $K=\max(d_x/q,d_y/p)$. This follows by taking the highest powers in every positive factor. Uniform comparison gives growth of $L(S(tv_0))$ as a positive constant times $t^{mK}$. A chart numerator of degree $d$ grows at most as $O(t^d)$ and a nonzero polynomial denominator along this line is bounded away from zero eventually. Thus $d\ge mK\ge 2N\max(p d_x,q d_y)$. This matches the construction.

## Scope and attempts to break the argument

- A common zero in the leading numerator and denominator invalidates direct division in that direction. The comparison uses one regular ray and times bounded by a full period.
- Repeated factors must be combined. If two identical factors have weights $1/2,1/2$, the product reduces to a single factor and the uncombined denominator would overestimate degree.
- The separate-root condition matters even for the formal statement. For $A=B=X$, $i=j=1$, $T=2$, $n=1$, $P=X$, $Q=1$ satisfy the equation while $2$ does not divide $1$.
- Properness matters for the growth step. Applying $V\mapsto V/(1+V)$ to a positive decreasing polynomial gives a bounded decreasing rational certificate with weight difference zero. This defeats that step without disproving any claim about minimal numerator degree in a wider class.
- Without $s>0$ the two comparison radii need not have ratio approaching one. Free smooth coordinate changes and arbitrary nonlinear fields are outside the claim.

## Relation to earlier work

[Ahmadi and El Khadir, Lemma 5.2 and Proposition 5.1](https://arxiv.org/abs/1803.01877) use a planar center, periodic orbits and a rational first-integral obstruction from an irrational exponent. [Their discussion of Bacciotti and Rosier](https://arxiv.org/abs/1803.06087) explains a related obstruction and the rational-power construction. [Giné, Grau and Llibre](https://doi.org/10.3934/dcds.2013.33.4531) treat polynomial and rational first integrability of quasi-homogeneous planar systems. [Ahmadi and Parrilo](https://arxiv.org/abs/1308.6833) establish unbounded Lyapunov degree in fixed dimension and field degree.

[Theorem 9 in the Giné, Grau and Llibre preprint](https://ddd.uab.cat/pub/artpub/2013/gsduab_3524/discondynsys_a2013v33p4531preprint.pdf#page=17) characterizes first integrability via partial fractions, including a rationality test and the corresponding denominator-clearing construction. This is a direct precedent for the arithmetic mechanism. The global decay and uniform comparison used here concern the damped flow.

**Direct precedent for the cubic case.** [Zhao, Zhao and Gan, Remark 2, page 8](https://arxiv.org/pdf/2612.03890#page=8) explicitly add linear damping to the Bacciotti–Rosier center and use the highest homogeneous part and periodicity to rule out global polynomial certificates at an irrational exponent. For the cubic example above, a quarter-turn exchanges the coefficients in the second quadratic form. Taking $\alpha=(1-\theta)/\theta$ gives the same first integral up to a power, and a constant rescaling of angular speed can be absorbed into the time scale and the damping parameter. The damped cubic nonexistence example is therefore prior work. That remark does not state the full chart-dependent formula or the proper rational numerator bound considered here.

These precedents preclude a broad claim that the irrationality mechanism or the difficulty of low-degree certification is new. The narrower question for specialist review is whether the uniform global estimate and the resulting exact chart-by-chart minimum for this damped family, including proper rational numerator cost, already follow in this form from known results. The literature search was selective. No independent originality determination is claimed.
