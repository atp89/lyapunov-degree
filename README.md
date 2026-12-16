# Minimum polynomial Lyapunov degree for colliding angular profiles

**Amos Poznanski** · AI-assisted research · Lean 4.36.0 · Apache-2.0

[Theorem statements](Challenge.lean) · [Proof entry point](Solution.lean) · [Mathematical guide](Degree_Guide.pdf) · [Provenance](formalization.yaml)

A rotating planar field can have several angular features that approach one another as damping decreases. How does their relative position affect the least total degree of a polynomial that certifies strict decrease? We prove two-sided bounds for a class in which these features are encoded by shifted chord factors.

## Uniform degree law

Let $m\ge1$ and $p,M,w>0$ be fixed. Take angles $a_i$, lifts $0\le b_i\le1$ and a generator $Y$ holomorphic on a neighborhood of the closed disk of radius $\exp(w)$. For real $t$ set

$$
J(t)=e^{it}Y'(e^{it}),\qquad q(t)=-\operatorname{Im}J(t).
$$

Assume the identity

$$
U(t)=1+\operatorname{Re}J(t)=A(t)\prod_i [b_i^2+2(1-b_i)(1-\cos(t-a_i))].
$$

Here $p\le A\le M$. Its Lipschitz constant in shortest arc distance is at most $M/(1+\pi)$. It has an extension bounded by $M$ on the closed strip of half-width $w$ and holomorphic inside. The identity forces $U$ to have mean one. The positions can repeat, and individual lifts can be zero.

For $0<d\le1$, let $(F,H)$ satisfy the polar relations $\dot\theta>0$ and $\dot r/(r\dot\theta)=q(2\theta)-d$ at every point away from the origin. In Cartesian coordinates these are

$$
xH-yF>0,\qquad xF+yH=(q(2\theta)-d)(xH-yF).
$$

A certificate is a real polynomial $V$ that vanishes at zero and satisfies $V>0$ and $F V_x + H V_y<0$ everywhere else. Mixed degrees are allowed. Its top homogeneous part must be nonzero. Put

$$
\rho=\min_i b_i\prod_j(b_i+\operatorname{dist}(a_i,a_j)+b_j)^2,
\qquad
S(\rho,d)=
\begin{cases}
\log(1+\rho/d)/\rho & \rho>0,\\
1/d & \rho=0 .
\end{cases}
$$

The product includes the factor with $j=i$. Distance is shortest arc distance in radians.

**CollisionDegree.minimum_degree** gives constants $\tau>0$ and $B\ge1$ depending only on $m,p,M,w$. Whenever $\rho\le\tau$, the least certificate degree $D$ exists and satisfies

$$
S(\rho,d)/B\le D\le(4B+4)S(\rho,d).
$$

For a fixed sufficiently small positive mass the growth is logarithmic in inverse damping. A zero lift forces inverse-damping growth. All intermediate rates of approach are covered by the same comparison. The conclusion concerns certificates. It assumes no flow regularity or equilibrium condition at the origin and gives no numerical cutoff or exact formula for the integer minimum.

## Two-site quintic

**CollisionDegree.quintic_degree** proves the same bounds, with absolute constants, for the explicit homogeneous polynomial field below. For a common lift $b\in[0,1]$ set

$$
u=1-b,\quad N=1+u^4+4u^2\cos^2 a,\quad
L=-4(1+u^2)u\cos(a)/N,\quad C=u^2/N.
$$

Put $R=x^2+y^2$ and $T=-2LxyR-8Cxy(x^2-y^2)-dR^2$. The system is

$$
\dot x=Tx-R^2y,\qquad \dot y=Ty+R^2x.
$$

The generator $Y(z)=Lz+Cz^2$ supplies sites at $a$ and $-a$. If their angular separation is $s$, then $\rho=4b^3(2b+s)^2$. This gives order $b^3$ for fixed positive separation and exactly $16b^5$ at coincidence. The theorem includes all $0<d\le1$ for sufficiently small $\rho$, including zero. The statement quantifies over the Cartesian field directly.

## Proof map

1. [AuditSpec](AuditSpec.lean) proves equivalence between the ordinary coefficient formulation and the real binary forms used inside the proof. It also checks the Cartesian field identities. [FieldLaw](FieldLaw.lean) passes between Cartesian and angular inequalities.
2. [UniversalLower](UniversalLower.lean) and [MassLaw](MassLaw.lean) control a weak leading form extracted from any mixed certificate. A bounded disk function must approximate a continued phase. Local growth forces an exponential obstruction, which yields the degree lower bound.
3. [SiteGeometry](SiteGeometry.lean), [OrderedFlow](OrderedFlow.lean) and [FieldSeed](FieldSeed.lean) build the perturbation. [SoftPath](SoftPath.lean) supplies exact complex moments. [WindowDisk](WindowDisk.lean) and [FullSpectrum](FullSpectrum.lean) control a rational window and both Fourier tails.
4. [GlobalLaw](GlobalLaw.lean) turns cancellation into a homogeneous certificate. [PlacedLaw](PlacedLaw.lean) chooses constants in the required order. [CollisionLaw](CollisionLaw.lean) chooses a cut and sorts the positions, preserving the masses and allowing ties. No contour or certificate is supplied by the caller.
5. [Merger](Merger.lean) and [QuinticApplication](QuinticApplication.lean) check the example. The two public theorems use exactly the definitions printed in the Challenge.

## What was already known

[Ahmadi and Parrilo, Theorem 4.3](https://arxiv.org/abs/1308.6833) establish qualitative degree unboundedness. [Liu and Fitzsimmons](https://arxiv.org/abs/2607.16171) study a stable homogeneous cubic with no polynomial Lyapunov function. [Eriksson's cubic working paper, version 2](https://airr.science/papers/ARR-2026-7W8BK4FK779W5ADJ/versions/v2/) gives a threshold, sufficient degree and divergence in Theorem 1 and Propositions 5 and 7.

The closest comparison is [Eriksson's interpolation working paper](https://airr.science/papers/ARR-2026-2XFZW9FFEA8SXTXF/versions/v1/), equation (3) and Theorems 3.1 and 7.1. In its notation the moment threshold is zero here. With Fourier coefficients defined using the negative sign in the integral, $U_0=1$ and $q_k=iU_k$ for $k>0$. Taking $m_k=U_k$ and trial threshold zero gives a positive semidefinite first Toeplitz matrix because $U\ge0$, and the second matrix is zero. Its diagonal forbids a negative threshold. Thus the existence criterion already applies. The constructive sufficient degree there is of order at most $d^{-2}$ for a fixed smooth profile. Our target is a matching order estimate for the least degree, uniform as the profile changes in the stated class.

[Zhao, Zhao and Gan](https://arxiv.org/abs/2612.03890) study matching worst-case rates on bounded regions under exponential stability. [Gilboa and Peled, Theorem 1.2](https://arxiv.org/abs/1507.01505) use local mass to control equal-weight quadrature. We make no priority claim for the use of local mass, contour deformation, or matching degree bounds in general.

This development reuses binary-form and angular machinery from the [previous rotating cubic formalization](https://github.com/atp89/lyapunov-degree/tree/ec9557938c1eb7f28ab8961e9fed157ebddf910f). For a single forcing harmonic $c\cos t$, the present factorization requires $1+c\sin t\ge0$. The earlier cubic result treats $c\ge1$ relative to its own damping threshold. They agree at $c=1$. The supercritical regime remains a distinct result.

## Checking the formalization

Use the pinned toolchain and dependency manifest. From the repository root run

~~~sh
lake exe cache get
lake build Challenge Solution
lake env lean Solution.lean
~~~

The Challenge imports Mathlib only. Its two deliberate proof holes serve as comparison targets. The Solution has a separate import graph and proves both declarations. The root Comparator configuration requests both names. Running the local build does not run Palomar's full verification workflow.

## Authorship and limitations

Amos Poznanski directed the research. OpenAI assistants developed the mathematical arguments, implemented experiments, wrote the formal proofs and prepared the exposition. Nested Evo-QFON and beam-search components suggested an alternative smoothing construction. The submitted proof uses the preselected second-power formula. Neither a learned model nor an experimental dataset enters the proof.

The project has undergone local compilation, kernel replay and an AI-assisted statement and literature audit. Independent replication, specialist review and priority assessment remain open. The guide is a mathematical outline. The formal source gives the complete scope and proof.
