# Cutting in Lean

For the axial family in the hypertoric research draft, begin with
[the toric degeneration guide](TORIC-DEGENERATION.md). It explains
[the algebra of Theorem 2.1](Cutting/Degeneration/Theorem21.lean),
[the relative Proj and its central fibre](Cutting/Degeneration/Theorem21Proj.lean),
[the Veronese proof of projectivity](Cutting/Degeneration/ProjectiveFamily.lean),
[the product over the punctured line](Cutting/Degeneration/PuncturedProduct.lean#L50),
[the torus action on the central fibre](Cutting/Degeneration/CentralAction.lean#L44)
and [the polarisation](Cutting/Degeneration/Polarisation.lean).
[Theorem 2.1 in split coordinates](Cutting/Degeneration/AxialDegeneration.lean)
combines the scheme statements with the semi-invariant calculation,
multiplicities, and the section and weight formulas on the central fibre.

For [Theorem 3.1 with the assumptions of Part II](Cutting/Degeneration/Theorem31Geometric.lean#L34),
see [the regularity arguments](TORIC-DEGENERATION.md#from-part-ii-to-the-coordinate-tests).
Lean deduces simplicity from the hyperkähler differential, constructs
the axis and proves finiteness of the stabilisers on the family.
The [residual criterion](Cutting/Degeneration/PartIIRegularity.lean#L67)
identifies the regular values in the image with the points off all
arrangement walls satisfying $\mathcal S(x)<d$. The same transport
induces the projective toric system at every such value.

[Reduction in stages](TORIC-DEGENERATION.md#reduction-in-stages)
constructs the hyperkähler quotient, the circle level and the cut
with smooth orbifold charts. [Theorem 3.1 on the staged cut](Cutting/Degeneration/Theorem31Stages.lean)
identifies the regular values by differentiating in these charts,
compares the regular reduced forms and gives the continuous surjection
on the whole cut.

For the transport theorem with a chosen axis see
[Theorem 3.1 for a simple integral arrangement](Cutting/Degeneration/Theorem31Arrangement.lean#L26).
The [proof guide](TORIC-DEGENERATION.md#transport-through-interior-walls)
explains how the flow crosses arrangement walls and why every central
point has a preimage at its own balance. For the
[comparison with GIT and relative Proj](TORIC-DEGENERATION.md#from-the-compact-level-to-the-git-quotient),
[theorem31_git](Cutting/Degeneration/Theorem31GIT.lean) identifies
the compact quotient in every real fibre with the quotient of the
semistable locus and with complex Proj points. Each
[semistable orbit closure](Cutting/Degeneration/GITClosure.lean)
meets the moment level in one compact orbit. The comparison gives
equivalences with the complex points of the schemes, including the toric model
at zero. [theorem31_proj](Cutting/Degeneration/Theorem31Proj.lean)
transfers the continuous surjection to Proj and keeps the moment
image. The [regular symplectic comparison](TORIC-DEGENERATION.md#symplectic-comparison-on-the-regular-locus)
explains how to recover a smooth moment-level lift from Proj ratios.
[theorem31_symplectic](Cutting/Degeneration/Theorem31Symplectic.lean)
identifies the reduced forms, proves nondegeneracy modulo the compact
action and shows that the endpoint preserves the form even for plots
along which the residual balance varies. On each regular reduction
the [unique chart form](Cutting/Degeneration/FixedComparison.lean)
has scale $d-\mathcal S(\ell)$ at both ends.
The [smooth quotient atlas](TORIC-DEGENERATION.md#the-smooth-quotient-atlas-on-the-regular-locus)
allows the residual balance to vary. [theorem31_atlas](Cutting/Degeneration/Theorem31Atlas.lean)
constructs real $4m$-dimensional manifolds on the regular compact,
GIT and Proj quotients for residual rank $m$. Their chart forms
are closed and nondegenerate. The quotient comparisons and the
regular endpoint diffeomorphism preserve these forms.

For the intrinsic formulation start with
[theorem31_intrinsic](Cutting/Degeneration/Theorem31Intrinsic.lean).
The [form on the tangent bundle](TORIC-DEGENERATION.md#the-intrinsic-form-on-the-tangent-bundle)
is the unique smooth symplectic form satisfying the reduction identity
on lifted plots. The quotient identifications and the regular endpoint
pull back these global forms. The
[Hamiltonian fields](Cutting/Degeneration/RegularHamiltonians.lean)
are smooth on the regular source and the components Poisson commute
there. On the dense open set the joint differential is surjective
and the [period-one rotations](Cutting/Degeneration/HamiltonianAction.lean)
have precisely these infinitesimal generators.
See [scope of verification](TORIC-DEGENERATION.md#scope-of-verification)
for the topology and remaining geometric questions.

For [Remark 3.2](Cutting/Degeneration/Remark32.lean#L88), the
[proof guide](TORIC-DEGENERATION.md#remark-32-why-the-radial-map-is-symplectic)
explains the reduced form, the area integral and the radial
symplectomorphism through the centre. The
[diagonal level calculation](Cutting/Degeneration/RadialProduct.lean#L81)
keeps the transverse and auxiliary coordinates fixed.
The [last circle quotient](Cutting/Degeneration/CentralReduction.lean#L92)
identifies each regular central reduction with projective space.
The [guide to the quotient](TORIC-DEGENERATION.md#the-projective-reduction-at-a-regular-residual-value)
explains smooth local lifts, the factor $d-\mathcal S(x)$ in the
Fubini–Study form and the [two projective plane examples](Cutting/Degeneration/PlaneReduction.lean#L43).

For the passage to $\tau=0$ in Theorem 3.1, the
[regular family theorem](Cutting/Degeneration/RegularFamily.lean#L95)
gives a complex submersion near the entire level and a real submersion
on the level itself. The [proof guide](TORIC-DEGENERATION.md#smoothness-and-submersion-through-zero)
explains why the charts include $q=0$, where the strict slack bound
enters and how [rank in the fibre at one](Cutting/Degeneration/RegularCriterion.lean#L123)
suffices for the whole family.

The [Kähler metric and transport theorem](Cutting/Degeneration/KahlerTransport.lean#L79)
constructs the gradient–Hamiltonian field and gives an equivariant
homeomorphism of the full regular joint levels at one and zero before
taking the compact quotient. The
[transport argument](TORIC-DEGENERATION.md#the-gradient-and-reversible-transport)
explains the metric normalisation, moment preservation and continuation
through zero.

The [symplectic transport theorem](Cutting/Degeneration/RegularSymplectic.lean#L82)
gives local smooth representatives in both directions and proves
preservation of the fibre form. The [same homeomorphism](Cutting/Degeneration/RegularLocus.lean#L80)
has this property on the [union of regular levels](Cutting/Degeneration/RegularSymplectic.lean#L96).
The [guide](TORIC-DEGENERATION.md#smooth-dependence-and-preservation-of-the-fibre-form)
derives the variational equation and explains the cancellation that
preserves the form. For smooth parametrisations of a level use the
[pullback identity](Cutting/Degeneration/RegularPullback.lean#L59).

At each fixed regular value the [quotient transport theorem](Cutting/Degeneration/ReducedTransport.lean#L118)
proves that the induced endpoint map is a diffeomorphism and preserves
the reduced forms. The [descent argument](TORIC-DEGENERATION.md#symplectic-descent-to-the-regular-reductions)
explains how [smooth sections](Cutting/Degeneration/SectionThrough.lean#L25)
recover a two-form from its pullback and how the common scale
$d-\mathcal S(x)$ enters. The [projective-plane examples](Cutting/Degeneration/PlaneReducedTransport.lean#L22)
and the [entire outer edge](Cutting/Degeneration/PlaneQuotientEdge.lean#L43)
illustrate the result.

The [integrable system on each regular reduction](Cutting/Degeneration/RegularIntegrable.lean#L81)
comes from rotating $y,U_2,\ldots,U_n$ after transport. Its moments
Poisson commute everywhere and are independent over the interior of
the simplex. Each fibre is one torus orbit. The
[construction](TORIC-DEGENERATION.md#the-integrable-system-on-the-regular-reductions)
explains why the first circle is the auxiliary circle and how the
[regular image agrees with the weight polytope](Cutting/Degeneration/RegularPolytope.lean#L54).

The [singular limit argument](TORIC-DEGENERATION.md#continuous-extension-at-singular-residual-values)
uses a [direct gradient estimate](Cutting/Degeneration/PositiveFlow.lean#L34)
$\|\nabla\operatorname{Re}\tau\|\ge a\sqrt t$ uniform in the balance.
The [extension theorem](Cutting/Degeneration/SingularLimit.lean#L63)
bounds the remaining length by $2\sqrt t/a$ and extends a jointly
continuous positive-time transport across zero. The
[outer boundary](Cutting/Degeneration/CutExtension.lean#L78) has an
explicit solution. At interior walls, [positive-time transport](Cutting/Degeneration/WallTransport.lean#L36)
uses the full family equations. [Reversibility at positive time](Cutting/Degeneration/WallInverse.lean#L87)
and [approximation at fixed balance](Cutting/Degeneration/CentralApproximation.lean#L96)
give a [continuous equivariant surjection](Cutting/Degeneration/CutTransport.lean#L44)
at zero. Its [full moment image](Cutting/Degeneration/CutPolytopeImage.lean)
is the weight polytope. On the [dense open quotient](Cutting/Degeneration/DenseHamiltonian.lean#L46)
the action is free. Smooth representatives give the Hamiltonian
identities, zero pairings and independent moment coordinates.

Fix the difference of two exponents, say $a-b=q$. How much of the monomial
$u^a v^b$ is forced? We can remove exactly $s=\min(a,b)$ copies of $uv$, leaving

$$
u^a v^b = u^{[q]_+} v^{[-q]_+} (uv)^s.
$$

In the two-cut family, the removed factor is the base parameter $t$.
In the hypertoric calculation we apply the same argument to each pair
$(z_i,w_i)$. It gives the minimal monomial and explains why each extra pair
costs one unit of cut degree. Both arguments start in
[Exponents.lean](Cutting/Exponents.lean).

## Run the proofs

Open this directory in VS Code with the Lean 4 extension. Start with
[Examples.lean](Cutting/Examples.lean) and click inside a proof to see its goals.
For Proposition 5.1, open [the statement](Cutting/Hypertoric/Proposition51.lean#L41)
or [the proof of unique extension](Cutting/Hypertoric/PositiveRay.lean#L64).
For Lemma 5.5 see [the equivariant comparison](Cutting/Hypertoric/Lemma55.lean#L35)
and [its formula on weight vectors](Cutting/Hypertoric/CutComparison.lean#L59).
For Theorem 5.6(i), see [the statement](Cutting/Hypertoric/Theorem56i.lean#L35),
[the map $\Psi_d$](Cutting/Hypertoric/CutDescent.lean#L67) and
[extension from the cut open](Cutting/Hypertoric/CutExtension.lean#L90).
For Theorem 6.1, see [the polynomial calculation](Cutting/Hypertoric/Theorem61.lean#L63),
[the comparison on the cut](Cutting/Hypertoric/Theorem61Cut.lean#L25) and
[the weight-two basis in the A₂ example](Cutting/Hypertoric/A2CutWeights.lean#L82).
From the root of this repository, run

```sh
lake --wfail build
```

This checks every module under `Cutting/`, including the examples and
[the axiom audit](Cutting/Audit.lean). The audit checks the transitive
dependencies of declarations in the `Cutting` namespace exported through
[Cutting.lean](Cutting.lean). It permits `propext`, `Classical.choice` and
`Quot.sound`. A proof depending on `sorryAx` fails.

On a fresh checkout with `elan`, run `lake exe cache get Cutting` in this
repository before the first build to fetch the compiled mathlib dependencies.
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json)
pin the compiler and packages. The TeX sources are only needed for comparison.

## What the proofs establish

The source links use the local working copies, with `Lean`, `Paper-Ben` and
`AlgebraicCutting` in the same parent directory. The references below follow the drafts read on 27–28 December
2026. The LaTeX labels help locate results if the numbering changes.

| Manuscript passage | Lean proof | Scope |
| --- | --- | --- |
| [Semiprojective Algebraic Cutting](../AlgebraicCutting/main/main.tex#L172), Lemma 1.3, `lemma:cut-ring` | [positive_cut_iff and negative_cut_iff](Cutting/AlgebraicCut.lean#L20) | For either sign, the weight condition selects a unique non-negative auxiliary exponent. Includes tensor degree zero. |
| [Proposition 4.1](../AlgebraicCutting/main/main.tex#L882), [(4.5) and Proposition 4.4](../AlgebraicCutting/main/main.tex#L954), `eq:two-cut-multiplication` | [TwoCut](Cutting/AlgebraicCut.lean#L31) | Factorisation of invariant monomials, the product in any commutative monoid, vanishing for opposite signs when $uv=0$, and the Rees index correspondence. |
| [Hypertoric Part I, §4.3](../Paper-Ben/journal-submission-split/part-1/sections/4-cut-spaces.tex#L114), Lemmas 4.2–4.3, `lemma:slack-function` | [RealSlack.lean](Cutting/Hypertoric/RealSlack.lean) | Slack on a sign region and the bound with equality exactly when each pair has a zero entry. The half-squared norms are inputs. |
| [Part II, Proposition 5.1](../Paper-Ben/journal-submission-split/part-2/sections-red/5-algebraic-cutting-vanishing-red.tex#L20), `prop:positive-ray-semi-invariants` | [proposition51](Cutting/Hypertoric/Proposition51.lean#L41) | Vanishing ideal and comparison with regular sections in the quotient presentation for every tensor degree $m\ge 0$, including equivariance and multiplication. |
| [Part II, Lemma 5.5](../Paper-Ben/journal-submission-split/part-2/sections-red/5-algebraic-cutting-vanishing-red.tex#L246), `lemma:filtration-invariant-sections` | [lemma55](Cutting/Hypertoric/Lemma55.lean#L35) | The rotation filtration and the cutting-invariant sections on the whole product are equivariantly isomorphic for every integral $d\ge 0$. |
| [Part II, Theorem 5.6(i)](../Paper-Ben/journal-submission-split/part-2/sections-red/5-algebraic-cutting-vanishing-red.tex#L360), `theorem:cut-cohomology-every-level` | [theorem56i](Cutting/Hypertoric/Theorem56i.lean#L35) | Homogenisation and restriction give the isomorphism on sections in the quotient presentation, equivariant for the residual torus and fibre rotation. |
| [Part II, §6.1, (36)–(38)](../Paper-Ben/journal-submission-split/part-2/sections-red/6-combinatorial-quantisation-red.tex#L12), `eqn:monomial-normal-form` | [Degree.lean](Cutting/Hypertoric/Degree.lean) | Given the integer evaluations $\ell_i(x)$, unique exponent decomposition, agreement with real slack, and existence in degree $d$ exactly when $\mathcal S(x)\le d$. |
| [Part II, (39) and Theorem 6.1](../Paper-Ben/journal-submission-split/part-2/sections-red/6-combinatorial-quantisation-red.tex#L81), `eqn:weight-x-basis` | [residualBasis](Cutting/Hypertoric/FilteredQuotient.lean#L104) and [residualWeightMultiplicities](Cutting/Hypertoric/Theorem61.lean#L63) | Basis in the polynomial quotient, multiplicities, finite support, the decomposition by residual weight and total dimension. |
| [Part II, Theorem 6.1 on the cut](../Paper-Ben/journal-submission-split/part-2/sections-red/6-combinatorial-quantisation-red.tex#L96), `theorem:combinatorial-multiplicity` | [cutWeightMultiplicities](Cutting/Hypertoric/Theorem61Cut.lean#L25) | Basis and multiplicity of each residual eigenspace of cut sections, fibre-rotation weights, finite support, direct sum and total dimension. |
| [Part II, Example 6.7](../Paper-Ben/journal-submission-split/part-2/sections-red/6-combinatorial-quantisation-red.tex#L545), `example:A2-resolution-example-2` | [A2.lean](Cutting/Hypertoric/A2.lean) | Integral support in both chambers and at the wall, and the outer coefficient formula from the basis count. |

## Part II, Proposition 5.1

The question is whether restricting to the semistable locus gives us any
new sections of character $m\nu$. The unstable locus in the moment fibre
can have codimension one, so extension across it needs a proof.

Over the coefficient field $K$, put $B_0=K[h_1,\ldots,h_N]$ and let $J$
be the ideal generated by the rows of the moment matrix $g$ applied to $h$.
We substitute $h_i=z_iw_i$ in $P=K[z_1,\ldots,z_N,w_1,\ldots,w_N]$.
Write $Q=P/JP$ and $U=\mathcal N^{\mathrm{ss}}(\nu)$. In Lean,
`iota` is the integral character map $\imath^*$. The
[combined statement](Cutting/Hypertoric/Proposition51.lean#L41) takes an
algebraically closed field of characteristic zero, a surjective moment
matrix with $N=r+n$, nonzero normals $u_i$ satisfying the row relations
of $g$, and a lift $\lambda$ with $\nu=\imath^*\lambda$. The proof works
for any reducing character map, so we can supply it separately from $g$.
It uses no genericity or boundedness hypothesis.

### What counts as a section

We use the [linearisation of §2](../Paper-Ben/journal-submission-split/part-2/sections/2-geometric-input.tex#L44).
In the quotient presentation a section is a regular function on $U$
transforming by $\chi_\nu^m$. Lean defines
[the space of sections](Cutting/Hypertoric/Semistable.lean#L123) inside
the sections of mathlib's structure sheaf on an open of $\operatorname{Spec}Q$.
It uses actual pullbacks on the sheaf. We also
[prove the equivalent descent equation](Cutting/Hypertoric/UniversalDescent.lean#L91)
on each chart for pairs of torus-related points over arbitrary commutative
$K$-algebras. This description retains the action on the line at a point
with a nontrivial stabiliser.

### Why extension works

The Lean proof uses a direct chart argument in place of the Lawrence
variety and Koszul resolution in the draft. The weight decomposition
used here was proved directly in the polynomial quotient for §6, so
it is independent of the comparison with sections.

1. Each $h_i$ survives in $B_0/J$ because a linear functional on the
   normals can detect $u_i$. Substituting $w_i=h_i/z_i$ then embeds $Q$
   in a Laurent polynomial ring over $B_0/J$. This proves that $Q$ is a
   domain. The [Nullstellensatz](Cutting/Hypertoric/ReducedFibre.lean#L212)
   identifies $JP$ with the full vanishing ideal.
2. Put $p_t=z^{[t]_+}w^{[-t]_+}$. The opens $D(p_t)$ with
   $\imath^*t=r\nu$ for some $r>0$ [cover exactly $U$](Cutting/Hypertoric/Semistable.lean#L39).
   On $D(p_\lambda)$ write the section as $a/p_\lambda^n$.
   [Clearing denominators](Cutting/Hypertoric/RegularFunctions.lean#L80)
   gives $p_\lambda^n s=a$ throughout $U$.
3. Consider a full weight $u$ of $a$ and put $\ell=u-n\lambda$.
   Then $\imath^*\ell=m\nu$. Choose $t=\lambda+L\ell$ with
   $L=\sum_i|\lambda_i|$. Now $\imath^*t=(1+Lm)\nu$, and $t$ and $\ell$
   lie in a [common closed orthant](Cutting/Hypertoric/ChartMonomial.lean#L36).
   This is where $m\ge 0$ enters. Even at $m=0$ the chart has positive
   tensor degree.
4. On that chart write $p_t^k s=b$. In $p_t^k a=p_\lambda^n b$ take
   the component of weight $u+kt$. The relevant component of $b$ is
   $p_{\ell+kt}f(h)=p_t^k p_\ell f(h)$ by the orthant condition. We can
   [cancel $p_t^k$](Cutting/Hypertoric/ChartExtension.lean#L53) and conclude
   that $a_u=p_\lambda^n p_\ell f(h)$. Summing the finitely many components
   gives the unique extension.

The [linear equivalence](Cutting/Hypertoric/PositiveRay.lean#L95) sends a class
to its restriction. The [graded algebra equivalence](Cutting/Hypertoric/PositiveRay.lean#L122)
applies this map to each coefficient of a finite sum, using a formal
variable to retain tensor degrees. The [residual action](Cutting/Hypertoric/Equivariant.lean#L56)
uses the inverse fibre character, giving weight $\ell-m\lambda$ and
independence of the lift of a residual torus point. The
[rotation comparison](Cutting/Hypertoric/Equivariant.lean#L104) preserves
each rotation eigenvalue in both directions.

This verifies the algebraic comparison on the quotient presentation. A
separate construction of the quotient stack and its line orbibundle, the
Kempf–Ness identification, and the cohomology vanishing used in the
manuscript's proof are outside the present formalisation.

## Part II, Lemma 5.5

Why does one auxiliary coordinate impose a bound on weights? In the frame
$\mathbf 1_d$, a polynomial on the product has the form $\sum_j a_j y^j$.
Pullback by $c$ rotates $a_j$, multiplies $y^j$ by $c^j$, and contributes
$c^{-d}$ from the inverse fibre map. Thus invariance forces $a_j$ to have
rotation weight $d-j$. Since $j\ge 0$, only weights at most $d$ occur.

The [main theorem](Cutting/Hypertoric/Lemma55.lean#L35) constructs the map
and its inverse in the quotient presentation of Proposition 5.1. Write
$U=\mathcal N^{\mathrm{ss}}(\nu)$ as above. The source is the
[sum of the actual rotation eigenspaces](Cutting/Hypertoric/InvariantPolynomial.lean#L42)
in the space of sections. The target consists of
[regular sections fixed by the cutting pullback](Cutting/Hypertoric/InvariantSections.lean#L41)
on the whole of $U\times\mathbb A^1$ with the reducing character condition.
The two sides are defined independently.

### The product formula

The projection $\operatorname{Spec} Q[y]\to\operatorname{Spec} Q$ gives
the [product open](Cutting/Hypertoric/ProductOpen.lean) as the preimage of $U$.
We prove the required case of the degree-zero Künneth formula directly.
For a regular function on the product, clear a denominator $r^n$ on one
nonempty chart $D(r)\subseteq U$. The numerator belongs to $Q[y]$.
For every scalar $c$, restriction to the slice $y=c$ shows that its value
is divisible by $r^n$ in $\Gamma(U,\mathcal O)$. The same holds for
[each coefficient](Cutting/Hypertoric/PolynomialValues.lean#L64) because the
field is infinite. This gives a [unique polynomial expansion](Cutting/Hypertoric/AffineLine.lean#L71)
with coefficients regular on $U$.

The reducing torus fixes $y$, so its character equation holds
[coefficient by coefficient](Cutting/Hypertoric/ProductSections.lean#L87).
In the trivialisation by $\mathbf 1_d^{\otimes m}$, the resulting
[tensor-product equivalence](Cutting/Hypertoric/ProductKunneth.lean#L42)
sends $s\otimes y^j$ to $s\,y^j$ for every tensor degree $m$.

### The fixed subspace

In degree one the [forward map](Cutting/Hypertoric/CutComparison.lean#L51)
and [inverse](Cutting/Hypertoric/CutComparison.lean#L70) are

$$
\sum_{i\le d}s_i \longmapsto
  \sum_{i\le d}s_i y^{d-i}\mathbf 1_d,
\qquad
\sum_j a_j y^j\mathbf 1_d \longmapsto \sum_j a_j.
$$

The inverse is restriction to $y=1$ in that frame. No information is
lost because the coefficients lie in distinct rotation eigenspaces.
The proof uses rotation by $2$ over a field of characteristic zero to
distinguish integral weights. The residual torus fixes $y$, and the
[comparison commutes with its action](Cutting/Hypertoric/ResidualProduct.lean#L106)
independently of the chosen ambient lift.

For example, at $d=3$ a section of weight $1$ contributes $s_1 y^2$,
a section of weight $3$ contributes $s_3$, and weight $4$ has no
nonnegative auxiliary exponent. In the
[m-th tensor power](Cutting/Hypertoric/CutComparison.lean#L80) the condition
is $i+j=md$. This also covers $d=0$.

[RotationFiltration.lean](Cutting/Hypertoric/RotationFiltration.lean#L152)
identifies the eigenspace filtration of regular sections with the image
of the polynomial filtration used in Theorem 6.1. In particular the
[level-three A₂ calculation](Cutting/Hypertoric/A2InvariantSections.lean#L21)
now gives dimension **19** for the full invariant space on the product.

## Part II, Theorem 5.6(i)

Does restriction to the cutting-semistable open introduce new invariant
sections? This is the remaining question after Lemma 5.5. We answer it
directly in degree zero of cohomology.

Write $V=U\times\mathbb A^1$ and $R=Q[y]$. The
[joint open](Cutting/Hypertoric/CutOpen.lean#L26) $W_d\subseteq V$ is covered by
the principal opens of monomials of character $m(\nu,d)$ for $m>0$.
Lean [checks the semistability criterion](Cutting/Hypertoric/CutSemistability.lean#L31)
on $V$ itself. At a point of $V$, membership in $W_d$ is equivalent to
some invariant section of a positive tensor power having a unit germ there.
We describe sections of the cut line on this quotient presentation as
[regular functions on $W_d$](Cutting/Hypertoric/CutSections.lean#L47) that
transform by $\nu$ under the reducing torus and by $c^d$ under the diagonal
action. These equations specify the target before any extension argument.

### Why the denominator cancels

Take such a section $s$. On any nonempty monomial chart we can write
$s=a/B$ with $B$ a positive power of the chart monomial. If $B$ has
tensor degree $r$, then $a$ has degree $r+1$. For each other chart
$D(v)$, regularity gives $B\mid v^{N(v)}a$ in $R$.

1. Separate $a$ into [components](Cutting/Hypertoric/CutPieces.lean) $A$
   by the exponent of $y$ and the full difference of the $z,w$ exponents.
   Multiplication by a monomial shifts these labels, so each component
   satisfies the same chart divisibilities.
2. [Dickson's lemma](Cutting/Hypertoric/HighDegree.lean#L56) gives a bound
   beyond which every joint monomial is divisible by one of the prescribed
   $v^{N(v)}$. Thus multiplying by $A/B$ sends sufficiently high joint
   degrees back into $R$ and raises the degree by one. Starting with a
   large enough $B^M$, we can [iterate](Cutting/Hypertoric/HighDegree.lean#L83)
   this operation to get $B^k\mid B^M A^k$ for every $k$ with the same $M$.
3. Comparing powers of $y$ and then
   [projecting to the moment variables](Cutting/Hypertoric/WeightDivision.lean#L92)
   reduces division to a polynomial ring. Any excess multiplicity of a
   prime in the denominator would grow with $k$. Hence $B\mid A$ for
   every component, so [the section extends](Cutting/Hypertoric/CutExtension.lean#L90).

Restriction is injective on a nonempty chart by integrality. If the open
is empty, every degree-one monomial is zero, so both section spaces vanish.
This proves the [restriction isomorphism](Cutting/Hypertoric/CutRestriction.lean#L82).

### The comparison and its scope

Composing with Lemma 5.5 gives

$$
\Psi_d(s_w)=\left.(s_w\,y^{d-w}\mathbf 1_d)\right|_{W_d}.
$$

The [inverse](Cutting/Hypertoric/CutDescent.lean#L93) first extends to
$V$ and then evaluates at $y=1$. The residual fibre rotation fixes $y$
and the frame, so the displayed section still has weight $w$. The
[torus action](Cutting/Hypertoric/CutDescent.lean#L58) is independent
of the chosen ambient lift. The [level-three $A_2$ example](Cutting/Hypertoric/A2Cut.lean#L21)
now gives dimension **19** for the full space on the cut presentation.

The [theorem](Cutting/Hypertoric/Theorem56i.lean#L35) uses the same moment
data and characteristic-zero hypothesis as Lemma 5.5. The algebraic
argument works for $d\in\mathbb N$, including the positive regular levels
in the manuscript. It makes no assertion about the geometry of singular
levels. As for Proposition 5.1, descent is expressed by equivariant
functions on the presentation. The construction of the quotient stack
and its line orbibundle, and the manuscript's derived restriction and
higher-cohomology results, remain outside the formalisation.

## Part II, Theorem 6.1

We work over a field $K$ with $P=K[z_1,\ldots,z_N,w_1,\ldots,w_N]$ and
$B_0=K[h_1,\ldots,h_N]$. The substitution is $h_i\mapsto z_iw_i$.
For a weight $x$ put $\ell=\lambda+\pi^*x$. The space
[`filteredWeight`](Cutting/Hypertoric/FilteredQuotient.lean#L25) is defined
as the image in $P/JP$ of the span of the original monomials with $a-b=\ell$
and $\sum b_i\le d$. This definition makes sense before choosing any $q_j$.

The proof of [the multiplicity formula](Cutting/Hypertoric/FilteredQuotient.lean#L124)
has three steps.

1. [WeightSpace.lean](Cutting/Hypertoric/WeightSpace.lean#L126) extracts the
   coefficient of $p_x$ in a polynomial. On each monomial it checks the
   difference and reads off the common powers $\min(a_i,b_i)$.
   [`weightModuleEquiv`](Cutting/Hypertoric/WeightSpace.lean#L210) identifies
   $P_x$ with a free $B_0$-module of rank one.
2. Multiplication by any polynomial in the $h_i$ commutes with coefficient
   extraction. This proves
   [$(JP)\cap P_x=p_xJ$](Cutting/Hypertoric/MomentReduction.lean#L51)
   for **every** ideal $J$ of $B_0$. It follows that multiplication by $p_x$
   induces [an isomorphism](Cutting/Hypertoric/MomentReduction.lean#L86)
   $B_0/J\simeq (P/JP)_x$.
3. [LinearQuotient.lean](Cutting/Hypertoric/LinearQuotient.lean#L84) uses
   surjectivity of the linear map in the $h_i$ to prove row independence.
   We complete its $r$ rows to a basis and set the first $r$ new variables
   to zero. With $N=r+n$, this gives
   [$B_0/J\simeq K[q_1,\ldots,q_n]$](Cutting/Hypertoric/LinearQuotient.lean#L190).
   Both projection and the chosen representatives preserve homogeneous degree.
   [PolynomialBasis.lean](Cutting/Hypertoric/PolynomialBasis.lean) recovers
   the power of $y$ as $d-\mathcal S(x)-\sum k_j$ on the allowed tuples.
   [FilteredQuotient.lean](Cutting/Hypertoric/FilteredQuotient.lean#L98)
   transports this basis back into $P/JP$.

Consequently the dimension at $x$ is zero if $d<\mathcal S(x)$, and
$\binom{d-\mathcal S(x)+n}{n}$ otherwise. The proof of this single-weight
formula needs no boundedness or regularity hypothesis.

### From one weight to the whole filtered space

[Lattice.lean](Cutting/Hypertoric/Lattice.lean) uses injectivity of $\pi^*$
and $\operatorname{im}\pi^*=\ker\imath^*$ to label every monomial of the
reducing character $\imath^*\lambda$ uniquely. The
[projections on the quotient](Cutting/Hypertoric/ResidualWeights.lean#L24)
separate the weight spaces. [WeightSum.lean](Cutting/Hypertoric/WeightSum.lean)
then identifies their sum with the product over the finite support.

The finiteness proof takes a different route from the manuscript. Under
[the bounded-region hypothesis of §2.3](../Paper-Ben/journal-submission-split/part-2/sections/2-geometric-input.tex#L111),
comparable evaluations at distinct weights would give an unbounded ray
in the nonempty base region. On $\mathcal S\le d$, every $\ell_i(x)+d$
is a natural number. [Dickson's lemma](Cutting/Hypertoric/Support.lean#L70)
excludes an infinite family of pairwise incomparable tuples.
The [combined theorem](Cutting/Hypertoric/Theorem61.lean#L63) takes the real
affine evaluations and a compatible injective realisation of the weights
as inputs. It proves that the finite support is the pullback of the union
of the truncated sign regions and sums the multiplicities on this support.

As a check, [Example 6.7 at level three](Cutting/Hypertoric/A2Quotient.lean)
uses the lift $(0,1,3)$ and the equations $h_1+h_2=h_1+h_3=0$. The weights
$-3,\ldots,3$ have multiplicities $1,2,3,4,4,3,2$, giving dimension **19**.
The proof starts from the six-variable quotient and verifies the lattice
and linear-independence hypotheses in this example.
[A2Sections.lean](Cutting/Hypertoric/A2Sections.lean#L99) checks the two
equations and the normals, then proves that the image of this filtered
space in tensor degree one has dimension **19**.

### The basis in each eigenspace on the cut

How do we know the polynomial list gives every cut section of weight $x$?
We [define the eigenspace](Cutting/Hypertoric/CutWeights.lean#L31) inside
the space of sections on the cut by testing the pullback on each ambient
lift $t$. Its eigenvalue must be $t(\pi^*x)$. The inverse character of the
frame cancels the $\lambda$ in the polynomial difference $\lambda+\pi^*x$.
Conversely, [separation by torus characters](Cutting/Hypertoric/FilteredCharacter.lean#L51)
forces every other difference component to vanish.

Proposition 5.1 and $\Psi_d$ from Theorem 5.6(i) now give the
[individual weight equivalence](Cutting/Hypertoric/CutWeights.lean#L104).
Transporting the polynomial basis along it gives a
[basis of cut sections](Cutting/Hypertoric/CutBasis.lean#L77). In the frame
$\mathbf 1_d$, its vectors are

$$
\left.p_x\prod_{i=1}^{n} q_i^{k_i}\,y^c\right|_{W_d},
\qquad
\mathcal S(x)+\sum_{i=1}^n k_i+c=d.
$$

The index stores $c$ in slot zero. The [formula for the section](Cutting/Hypertoric/CutBasis.lean#L83)
restores this exponent after choosing the complementary forms $q_i$.
The [residual rotation weight](Cutting/Hypertoric/CutBasis.lean#L98) is
$d-c=\mathcal S(x)+\sum_i k_i$, since the residual rotation fixes $y$.
The [multiplicity](Cutting/Hypertoric/CutBasis.lean#L115) counts all these
vectors. At $\mathcal S(x)=d$ only $p_x$ remains, and at $\mathcal S(x)>d$
the eigenspace is zero.

With finite support, [adding the eigensections](Cutting/Hypertoric/CutDecomposition.lean#L51)
is bijective. This gives [one basis for all sections](Cutting/Hypertoric/CutDecomposition.lean#L69),
indexed by a weight and an exponent tuple. The
[combined theorem](Cutting/Hypertoric/Theorem61Cut.lean#L25) obtains finiteness
from the bounded nonempty base region and includes the dimension sum.
As in Theorem 5.6(i), sections are expressed on the quotient presentation.
We identify the support with the integral solutions of the truncated
sign-region inequalities. Identifying their union with the moment image in
[Part I, Proposition 4.6](../Paper-Ben/journal-submission-split/part-1/sections/4-cut-spaces.tex#L258)
remains a geometric step.

For the [level-three A₂ cut](Cutting/Hypertoric/A2CutWeights.lean#L63),
Lean proves all seven multiplicities above and vanishing at every other
integer weight. For instance $\mathcal S(2)=1$, so $k+c=2$. The
[weight-two basis](Cutting/Hypertoric/A2CutWeights.lean#L88) consists of
$p_2y^2$, $p_2qy$ and $p_2q^2$ restricted to $W_3$. Their respective
fibre-rotation weights are [1, 2 and 3](Cutting/Hypertoric/A2CutWeights.lean#L99).

## Extend the library

1. Try a calculation in [Examples.lean](Cutting/Examples.lean). For the $A_2$
   example with $(m_1,m_2,x)=(1,3,2)$ the three evaluations are $(2,-1,1)$.
   The slack is one. At $d=3$ the remaining two degrees can be distributed
   between $q_1$ and $y$ in three ways.
2. For a new result, add a file under `Cutting/`. Follow the header in
   [A2.lean](Cutting/Hypertoric/A2.lean), import the modules you need, and
   state the manuscript label and any hypotheses you take as inputs.
3. Add a `public import` for the new module in [Cutting.lean](Cutting.lean)
   so that the audit and examples see it. Run `lake --wfail build` again.
   To inspect one proof, try `#print axioms Cutting.Hypertoric.residualWeightMultiplicities`
   in the editor.
