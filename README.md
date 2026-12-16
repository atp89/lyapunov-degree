# Rational logarithmic derivatives with two polynomial factors

**Amos Poznanski** · Lean 4.36.0 · Apache-2.0

A planar Lyapunov problem motivates an arithmetic question. When can a rational function have a prescribed logarithmic derivative? For two polynomial factors with separate simple roots, a single divisibility test gives the answer. This repository proves the next two statements in Lean. The [dynamical application](NOTE.md) is a separate informal argument.

## Residue identity

Let $P,Q$ be nonzero polynomials over any field $K$. Write $v_a(P)$ for the multiplicity of the root $a$, with value zero at a nonroot. If

$$
(X-a)B(P'Q-PQ')=DPQ,
$$

then

$$
(v_a(P)-v_a(Q))B(a)=D(a)
$$

in $K$. The Lean name is `LyapunovDegree.residue`. Factoring out the full powers of $X-a$ before evaluation keeps the identity valid even if both $P$ and $Q$ vanish at $a$. When $B(a)=0$ the identity does not recover the order.

## Two-factor criterion

Let $K$ have characteristic zero. Let $A,B$ be polynomials with $A(a)=0$, $A'(a)B(a)\ne0$, $B(b)=0$ and $B'(b)A(b)\ne0$ at two elements of $K$. Let $i,j$ be coprime natural numbers and let $T,n$ be natural numbers. Then there are nonzero $P,Q$ satisfying

$$
T AB(P'Q-PQ')=n(iA'B+jAB')PQ
$$

if and only if $T$ divides $n$. The Lean name is `LyapunovDegree.two_factor`. Neither relative primality of $A,B$ nor a reduced presentation of $P/Q$ is assumed.

At $a$ and $b$ the residue identity gives $T\mid ni$ and $T\mid nj$. Their greatest common divisor is $n$. Conversely, if $n=Tk$, take $P=A^{ki}B^{kj}$ and $Q=1$. The cleared equation also covers $T=0$, where divisibility requires $n=0$.

For example, over the complex numbers take $A=X^2+1$, $B=X^2+2$, $i=2$, $j=3$ and $T=10$. The least positive $n$ is ten, with solution $A^2B^3$. The [note](NOTE.md) explains how this example arises from a cubic vector field.

## Verification

Run the following from the repository root with Elan and Git.

```sh
lake exe cache get Mathlib.Algebra.Polynomial.Derivative Mathlib.Algebra.Polynomial.Div Mathlib.Data.Nat.GCD.Basic Mathlib.Tactic.Ring
lake build
```

`Challenge.lean` contains the two statements with intentional proof placeholders. `Solution.lean` gives the proofs. `comparator.json` specifies both names. The local checks used the pinned Lean and Mathlib versions and reported only `propext`, `Classical.choice` and `Quot.sound` for the proofs. Local compilation does not establish Palomar acceptance. The workflow on the main branch requests Palomar's full mechanical preflight.

## Provenance and review

The residue formula is classical. The criterion follows by applying it twice. This is a source-based formalization with no claim of historical priority. The separate question of optimal global Lyapunov degree in every polynomial coordinate system is discussed in the note.

Amos Poznanski directed the investigation and is responsible for maintenance. OpenAI assistants contributed substantially to the mathematical reasoning, verification, code and writing. Earlier Nested Evo-QFON experiments tested symbolic rules on generated families. Neither Lean proof depends on these experiments. There has been no independent specialist review.

See [formalization.yaml](formalization.yaml) for scope and sources and [LICENSE](LICENSE) for the license.
