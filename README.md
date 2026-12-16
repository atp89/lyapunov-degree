# The minimum degree of a polynomial Lyapunov function for a rotating cubic

**Amos Poznanski** · Lean 4.36.0 · Apache-2.0

[Statement](Challenge.lean) · [Proof](Law.lean) · [Metadata](formalization.yaml)

The [Liu–Fitzsimmons cubic](https://arxiv.org/abs/2607.16171) and the [threshold result of Eriksson](https://airr.science/papers/ARR-2026-7W8BK4FK779W5ADJ/versions/v2/) motivate this question. How fast must the total degree of a strict polynomial Lyapunov function grow above that threshold? We prove matching bounds throughout the transition. We make no claim of historical priority.

## The system and the precise claim

Write $\rho=x^2+y^2$ and $g=b(x^2-y^2)-A\rho$. The field is

$$
F_{A,b}(x,y)=(gx-\rho y,\;gy+\rho x).
$$

In polar coordinates this reads $\dot r=r^3(-A+b\cos 2\theta)$, $\dot\theta=r^2$. The formal conclusion uses the Cartesian formula above.

Fix any $B\ge1$. For each $1\le b\le B$, define $m,w$ by

$$
0\le m\le1,\quad b^2(1-m)^3=1,\quad w\ge0,\quad w^2=m^3.
$$

Lean proves that these parameters exist and are unique. In familiar notation, $m=1-b^{-2/3}$ and $w=m^{3/2}$. Put $A_*=bw$ and $d=(A-A_*)/b$.

For every $0<d\le1$, let $D$ be the least total degree of a real polynomial $V$ with $V(0)=0$, $V(X)>0$ and $DV(X)F_{A,b}(X)<0$ for every nonzero $X$. The theorem proves that the minimum is attained and that there exist $c_B,K_B>0$, chosen before $b,A$, such that

$$
\boxed{c_B(d^2+m^3)\le d^{10}D^8\le K_B(d^2+m^3).}
$$

The equivalent scale, obtained by taking eighth roots, is

$$
D\asymp_B d^{-1}+m^{3/8}d^{-5/4}.
$$

The polynomial inequality is the exact Lean statement. The scale formula and the following readings are elementary consequences.

| Parameter regime | Degree scale |
|---|---|
| $b=1$ | $d^{-1}$ |
| Fixed $b>1$, as $d$ decreases to zero | $m^{3/8}d^{-5/4}$ |
| Joint variation of $b,d$ | The terms balance at $d=m^{3/2}=w$. |

The lower bound includes all mixed-degree polynomials. The theorem concerns the degree required to certify stability. It does not measure solver runtime, determine the exact integer minimum for each parameter, or classify all stable systems.

## The mathematical connection

Let $n\ge1$, $C=2/b$, $z=A/b$ and write a homogeneous candidate as $r^{2n}p(\theta)$. After removing the positive factor $br^{2n+2}$, its derivative is

$$
Jp=2n(\cos 2\theta-z)p+(C/2)p'.
$$

The key proposition `Cubic.fixedDegree` says that a signed orbit exists exactly when the range of $-J$ contains no nonzero everywhere nonnegative residual. In this fixed-degree test, a weak certificate can have zero derivative in some directions. The proof passes to strict certificates by increasing damping. This distinction matters at the boundary.

### 1. Signs and separation

For $C,z>0$, a real exponential integrating factor converts the differential inequality into a monotonicity statement. Comparing a function with its translate by a full period forces strict positivity of the form when the nonnegative residual is nonzero. The same calculation rules out an identically zero residual for a nonzero weak certificate.

Finite-dimensional separation of the residual space from a compact normalized section of the nonnegative cone supplies a positive linear functional $M$. Normalize $M(1)=1$ and write $\zeta=e^{2i\theta}$. Testing the real and imaginary parts of each Fourier mode gives

$$
M_{j+1}+M_{j-1}=(2z-iCj/n)M_j,\qquad
M_j=M(\zeta^j),\quad |j|\le n.
$$

The real part of $M_1$ is $z$. Its imaginary part remains free. The reverse translation uses the full space of homogeneous forms, including the negative frequencies.

### 2. Why testing polynomial squares suffices

The converse needs strict positivity on every nonzero nonnegative trigonometric polynomial of bandwidth $n+1$. The proof in `Factor.lean` subtracts a minimum at $\theta_0$ and divides by $\zeta-\zeta_0$. The derivative vanishes there, so the quotient has another zero. Conjugation gives the second factor. Thus

$$
f=\min f+|\zeta-\zeta_0|^2q
$$

with $q$ nonnegative and its bandwidth reduced by one. Continuity covers every point at which the divisor vanishes. Iteration tests the functional only on squares of analytic polynomials within the available degree. No external factorization assumption enters the theorem.

### 3. From moments to the signed orbit

Set $\langle p,q\rangle=M(p\bar q)$. Starting with $P_0=S_0=1$, $h_0=1$, at a positive pivot set

$$
r_{j+1}=-\langle\zeta P_j,S_j\rangle/h_j,\quad
P_{j+1}=\zeta P_j+r_{j+1}S_j,\quad
S_{j+1}=S_j+\bar r_{j+1}\zeta P_j .
$$

Lean proves the orthogonality relations and $h_{j+1}=h_j(1-|r_{j+1}|^2)$. This calculation remains valid if the new pivot fails to be positive. The proof needs no division by a failed pivot.

A shorter argument replaces the previous draft's coefficient calculation. Substitute $\zeta P_{j-1}=P_j-r_j S_{j-1}$ directly into $S_j$. Then

$$
S_j=(1-|r_j|^2)S_{j-1}+\bar r_jP_j .
$$

Orthogonality evaluates the backward shift using just this identity. The two moment tests yield the signed recurrence

$$
r_0=1,\quad r_1=-z+it,\qquad
r_{j+1}=r_{j-1}-i\frac{Cj}{n}\frac{r_j}{1-|r_j|^2}
\qquad (1\le j\le n).
$$

The phase $t$ is existential. The orbit must stay strictly inside the unit disk for $1\le j\le n+1$. The proof builds the moments for every seed and proves the equivalence in both directions.

### 4. From the orbit to the actual minimum

The previous quantitative comparison supplies the scale on either side of the orbit test. The highest nonzero homogeneous part of any strict polynomial gives a weak form. Raising it to the fortieth power puts small degrees within the range of the recurrence estimates. For the upper bound, applying the obstruction at half the excess damping and then increasing the damping gives a strict certificate. This argument requires no monotonicity assumption in degree.

The new Cartesian proof checks the derivative of each homogeneous part along the actual field and sums the resulting expressions. Finally `Law.lean` proves both translations between the auxiliary angular-derivative representation and finite sums of ordinary monomials $cx^iy^j$. A certificate only supplies the polynomial. Its directional derivative is computed using Lean's `deriv`, with differentiability proved.


## Verification and scope

The entry selects `Cubic.minimum_polynomial_degree` in `Law.lean`. The statement file has one intentional proof placeholder for Comparator. All 25 proof modules are complete. The correspondence with polar coordinates in this text and the interpretation of eighth roots are explanatory. The checked conclusion is the displayed polynomial inequality for the Cartesian field. Parameter existence and uniqueness are proved in `Physical.lean`.

With Elan and Git installed, run the following at the project root.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

Local Lean compilation, axiom checks and kernel replay were performed for the proof. The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`. No independent specialist review is claimed.

OpenAI assistance was substantial in development, formalization, verification and writing. Amos Poznanski directed the research. Earlier numerical exploration motivated the investigation. The proof does not depend on fitted exponents or simulation data.
