# The axial degeneration in Lean

Does setting $\tau=0$ introduce a relation among the proposed basis elements?
Even if it does not, we still have to identify their products. The two
questions are separated in the proof. First we find a basis over the whole
parameter ring. Then we show that, in the central fibre, multiplication
adds the labels with coefficient one.

The formalisation follows [Theorem 2.1 and Example 2.2](../AlgebraicCutting/research-log-draft/sections/axis.tex#L54)
and the split model of [Theorem 3.1](../AlgebraicCutting/research-log-draft/sections/transport.tex#L19).
For the geometric hypotheses of Part II start with
[theorem31_geometric](Cutting/Degeneration/Theorem31Geometric.lean#L34)
and [the three regularity tests](#from-part-ii-to-the-coordinate-tests).
For the global orbifold and its two successive quotients see
[theorem31_stages](Cutting/Degeneration/Theorem31Stages.lean)
and [reduction in stages](#reduction-in-stages).
For the transport result with the choice of axis already made see
[theorem31_arrangement](Cutting/Degeneration/Theorem31Arrangement.lean#L26).
It constructs one map on the cut. The proof uses
[positive-time continuation on the walls](#transport-through-interior-walls),
[approximation at fixed balance](#surjectivity-at-fixed-balance) and
[the dense open Hamiltonian system](#the-dense-open-hamiltonian-system).
For the [comparison with the relative Proj fibres](#from-the-compact-level-to-the-git-quotient)
start with [theorem31_git](Cutting/Degeneration/Theorem31GIT.lean).
[theorem31_proj](Cutting/Degeneration/Theorem31Proj.lean) applies it
to that same transport. For smooth lifts, the reduced form and
nondegeneracy, see the [regular symplectic comparison](#symplectic-comparison-on-the-regular-locus)
and [theorem31_symplectic](Cutting/Degeneration/Theorem31Symplectic.lean).
For smooth manifolds and the endpoint diffeomorphism see
[theorem31_atlas](Cutting/Degeneration/Theorem31Atlas.lean) and
[the smooth quotient atlas](#the-smooth-quotient-atlas-on-the-regular-locus).
[theorem31_intrinsic](Cutting/Degeneration/Theorem31Intrinsic.lean)
constructs the [intrinsic symplectic form](#the-intrinsic-form-on-the-tangent-bundle)
and identifies the Hamiltonian fields of the moment components.
See the [scope](#scope-of-verification)
for the topology and quotient conventions.
For the radial symplectomorphism and the area of discs, see
[remark32](Cutting/Degeneration/Remark32.lean#L88) and the
[proof below](#remark-32-why-the-radial-map-is-symplectic).
The [regular projective reduction](#the-projective-reduction-at-a-regular-residual-value)
is [Hopf.centralReduction](Cutting/Degeneration/CentralReduction.lean#L92).
For the two submersions through $\tau=0$, see
[Transport.regularFamily](Cutting/Degeneration/RegularFamily.lean#L95)
and the [proof on the whole level](#smoothness-and-submersion-through-zero).
The [gradient and reversible transport](#the-gradient-and-reversible-transport)
are collected in [Transport.regularGradientTransport](Cutting/Degeneration/KahlerTransport.lean#L79).

Start with [theorem21](Cutting/Degeneration/AxialDegeneration.lean#L65).
The [fields of its conclusion](Cutting/Degeneration/AxialDegeneration.lean#L32)
list the semi-invariant, scheme, multiplicity and polarisation assertions.
Its ingredients include [the algebra](Cutting/Degeneration/Theorem21.lean),
[the scheme fibres](Cutting/Degeneration/Theorem21Proj.lean),
[the projectivity theorem](Cutting/Degeneration/ProjectiveFamily.lean#L87),
[the product away from zero](Cutting/Degeneration/PuncturedProduct.lean#L50)
and [the action on the central fibre](Cutting/Degeneration/CentralAction.lean#L44).
The namespace is `Cutting.Degeneration`.

## What the ring represents

Fix the splitting $Q=qe+s$ and put $c_i=L_i(e)\ne0$. Write $L_i(s)/c_i$
as $\sum_j A_{ij}s_j$. Replacing $w_i$ by $w_i/c_i$ gives the equations

$$
z_iw_i=q+\tau\sum_{j=2}^n A_{ij}s_j.
$$

[Normalization.lean](Cutting/Degeneration/Normalization.lean) proves the change
of variables on the pair quotient for unit coefficients. The rest of the
algebra works in these normalised coordinates. The inputs are a commutative
ring $R$, a finite index set, the matrix $A$, an additive map
$L\colon M\to\mathbb Z^N$, a lift $\lambda$ and $d\in\mathbb N$.
In [Fibres.lean](Cutting/Degeneration/Fibres.lean) there are $r=n-1$
transverse variables. Slots $0,1,2,\ldots,n$ hold $q,y,s_2,\ldots,s_n$.
The family uses $R[\tau]$, with `Polynomial.X` for $\tau$.

[Pieces.lean](Cutting/Degeneration/Pieces.lean) defines a piece as the span
in the quotient of **all** monomials with prescribed exponent difference
$\beta$ and cutting degree $D$. In degree $m$ we select $\beta=m\lambda+Lx$
and $D=md$. [Graded.lean](Cutting/Degeneration/Graded.lean) keeps $m$
as a separate degree in `AddMonoidAlgebra` and proves that these spans
form a subalgebra. We call this algebra $B$ or `totalRay`.

### Why these are precisely the semi-invariants

The reducing kernel can be disconnected, so it matters which characters
we use. [PairWeights.lean](Cutting/Degeneration/PairWeights.lean) keeps
the full character group
$$
H=(\mathbb Z^\iota/L(M))\oplus\mathbb Z.
$$
The second factor records the cutting weight. The first gives the kernel
on points over every test ring by
[reducingPointsEquiv](Cutting/Degeneration/SemiInvariants.lean#L26).
We send $z_i$ to weight $([e_i],0)$, $w_i$ to $(-[e_i],1)$ and each of
$q,s_j,y$ to $(0,1)$. Since $z_iw_i$ and $F_i$ have the same character,
this defines a coaction on the quotient. Lean checks the counit, the
coassociativity identity and compatibility with change of coefficients.

Why does this pick out the whole weight space in the quotient?
Take the coefficient of $X^{([m\lambda],md)}$ in the coaction. On any
monomial it either gives the monomial back or gives zero. The retained
monomials have $[\beta]=[m\lambda]$ and cutting weight $md$, exactly
the defining condition for the ray. On a semi-invariant of this character
the projection is the identity. This proves both inclusions in
[mem_ray_iff_semiInvariant](Cutting/Degeneration/SemiInvariants.lean#L97).
The [test-ring criterion](Cutting/Degeneration/SemiInvariants.lean#L158)
recovers the coaction equation from the transformation law
$f(gp)=\chi(g)f(p)$ by using the universal point. Finally,
[semiInvariantEquivGrade](Cutting/Degeneration/SemiInvariants.lean#L187)
identifies this module linearly with the degree used by Proj.

## How the proof works

1. **Independence in the quotient.** In [PairRing.lean](Cutting/Degeneration/PairRing.lean),
   `collect` sends $z^a w^b$ to the coordinate $a-b$ with coefficient
   $\prod_i F_i^{\min(a_i,b_i)}$. It kills the entire ideal of the relations
   $z_iw_i-F_i$. Since $p_\beta$ goes to the unit vector at $\beta$, the
   $p_\beta$ remain independent even when all $F_i$ coincide. Reducing each
   monomial proves spanning. This part works over rings with zero divisors.
2. **Counting.** Put $S=\sum_i(-\beta_i)_+$. There are $D-S$ degrees left
   for $q,y,s_2,\ldots,s_n$. The rank is $\binom{D-S+n}{n}$ if $S\le D$.
   At fixed $y$ exponent $h$ it is $\binom{D-S-h+n-1}{n-1}$ if $S+h\le D$.
   Both ranks are zero outside their ranges. The second count is for the
   span of the normal forms with that exponent. See
   [piece_rank](Cutting/Degeneration/Pieces.lean#L137) and
   [auxPiece_rank](Cutting/Degeneration/Degrees.lean#L75).
3. **Freeness and finite generation.** Injectivity of $L$ ensures that two
   residual labels in the same tensor degree cannot give the same $\beta$.
   The [basis of the whole ring](Cutting/Degeneration/Graded.lean#L225)
   proves freeness and flatness over $R[\tau]$. For finite generation we
   keep all original exponents, including the matched pairs. When two
   admissible vectors are comparable, their difference is admissible.
   [Dickson's lemma](Cutting/Degeneration/RawCone.lean) gives finitely
   many generators and [their images generate the quotient algebra](Cutting/Degeneration/FiniteRay.lean).
4. **Actual fibres.** [Base change](Cutting/Degeneration/RayBaseChange.lean#L89)
   identifies the tensor product with the new ring by carrying each basis
   element to the one with the same label. In particular
   $R\otimes_{R[\tau],\,\tau\mapsto t} B$ is the algebra at $t$.
   For any compatible $R[\tau]$-algebra $S'$ in which $\tau$ is a unit,
   [unitBaseChange](Cutting/Degeneration/UnitBaseChange.lean#L39) gives
   $S'\otimes_{R[\tau]} B\simeq S'\otimes_R B_1$. The coordinate change
   scales the transverse variables, fixing $q$ and $y$.
5. **The central product.** Multiplying $p_\beta$ and $p_\gamma$ creates
   exactly $S(\beta)+S(\gamma)-S(\beta+\gamma)$ matched pairs. At zero
   each contributes $q$. After omitting the forced $q$ exponent the
   remaining labels therefore add. The [central multiplication lemma](Cutting/Degeneration/Central.lean#L51)
   and [centralFibreEquiv_basis](Cutting/Degeneration/Theorem21.lean#L44)
   identify the tensor fibre with the semigroup algebra $R[C]$, where

$$
C=\left\{(m,x,h,k_2,\ldots,k_n)\in\mathbb Z\times M\times\mathbb Z^n
\ \middle|\ m,h,k_j\ge0,\quad \mathcal S_m(x)+h+\sum_{j=2}^n k_j\le md\right\}.
$$

For instance, where one minimal monomial supplies $z_i$ and another
supplies $w_i$, multiplying creates $q$ at zero. The retained coordinates
record no new exponent at all. The missing degree reappears in the
reconstructed exponent of $q$.

[Cone.lean](Cutting/Degeneration/Cone.lean#L89) identifies these lattice
points with the intersection of the subset half-spaces. Cancelling any
positive integer from the inequalities proves saturation in the ambient
group. [FiniteCone.lean](Cutting/Degeneration/FiniteCone.lean) proves
finite generation independently of the argument for the family.

## Where boundedness and the ground field enter

The bounded, nonempty base region gives
$\lambda+Lx\le\lambda+Ly\Rightarrow x=y$ componentwise by the
[recession argument](Cutting/Hypertoric/Support.lean). With this hypothesis,
[support_finite](Cutting/Degeneration/Degrees.lean) proves that only finitely
many residual weights occur in each tensor degree, and
[ray_degree_zero_iff](Cutting/Degeneration/DegreeZero.lean#L63) identifies
degree zero with the scalar image.

Over a field $K$, take a homogeneous element $f$ of degree $e>0$.
[Charts.lean](Cutting/Degeneration/Charts.lean) takes the $K[\tau]$-subalgebra
of $B[f^{-1}]$ generated by fractions $a/f^j$ with $a$ of degree $je$.
Localisation preserves flatness, and every subalgebra of this localisation
is torsion free over $K[\tau]$. Since this is a principal ideal domain,
`chartRing_flat` proves flatness for every such affine chart ring.

## Relative Proj and its fibres

The first question is whether setting $\tau=t$ before taking Proj computes
the fibre of the family. The issue is the denominator. A numerator can
survive evaluation in the graded ring and still become zero on a chart.

[RayGrading.lean](Cutting/Degeneration/RayGrading.lean) turns the tensor
degree tags into an internal grading of $B$. Over the affine base the
scheme we want is $\operatorname{Proj} B$, with structure morphism
$\pi$ to $\operatorname{Spec} K[\tau]$ through $\operatorname{Spec} B_0$.
[RelativeProj.lean](Cutting/Degeneration/RelativeProj.lean) checks flatness
on mathlib's whole affine open cover. The homogeneous localisation on
each chart embeds in the ordinary localisation and is torsion free over
the principal ideal domain $K[\tau]$. Finite generation and the degree-zero
isomorphism give properness.

[RayEvaluation.lean](Cutting/Degeneration/RayEvaluation.lean) shows that
every element of the specialised ring lifts in its own degree and that a
homogeneous element of the kernel is divisible by $\tau-t$ in that degree.
On $D_+(f)$, suppose $a/f^j$ becomes zero. Then for some $k$ the numerator
$f^k a$ becomes zero before localisation. Write $f^k a=(\tau-t)b$.
Since $\deg b=(j+k)\deg f$, we have

$$
\frac{a}{f^j}=(\tau-t)\frac{b}{f^{j+k}}
$$

in the **degree-zero** localisation. This also works if the specialised
chart is empty. The [chart calculation](Cutting/Degeneration/ChartQuotient.lean)
gives a [pushout of coordinate rings](Cutting/Degeneration/AffinePullback.lean).
The inverse image of $D_+(f)$ is precisely $D_+(\bar f)$, so the
[affine pullbacks glue](Cutting/Degeneration/ProjFibre.lean).

At zero [CentralEvaluation.lean](Cutting/Degeneration/CentralEvaluation.lean)
uses the monomial isomorphism to take $K[C]$ itself as the target.
In [SchemeFamily.lean](Cutting/Degeneration/SchemeFamily.lean),
**centralFibreIso** identifies the pullback
$\operatorname{Proj} B\times_{\operatorname{Spec} K[\tau]}\operatorname{Spec} K$
at $0$ with $\operatorname{Proj} K[C]$ over $K$.
For any unit $u$, [UnitProj.lean](Cutting/Degeneration/UnitProj.lean)
checks that the transverse substitution respects the grading and induces
an isomorphism over the coefficients. This identifies each fibre at
$u\in K^\times$ with the Proj at one.

## One product over the punctured line

Knowing the fibre over each $t\in K^\times$ leaves a question. Can we
choose the identifications with the fibre at one algebraically as $t$
varies? The answer here comes from a single invertible substitution.
Let $S=K[\tau,\tau^{-1}]$ and $U=\operatorname{Spec}S$. Write
$\mathcal Y=\operatorname{Proj}B$ and let $Y_1$ be the scheme fibre
of $\mathcal Y$ at $1$.

[puncturedProductIso](Cutting/Degeneration/PuncturedProduct.lean#L50)
constructs an isomorphism
$$
\mathcal Y\times_{\mathbb A^1_K} U
  \;\xrightarrow{\sim}\;
Y_1\times_{\operatorname{Spec}K} U.
$$
Both objects are pullbacks in the category of schemes. The morphism and
its inverse [commute with projection to $U$](Cutting/Degeneration/PuncturedProduct.lean#L56).
For this assertion it suffices that $L$ is injective. The boundedness
and positivity assumptions used for the full theorem are unnecessary here.

[PuncturedLine.lean](Cutting/Degeneration/PuncturedLine.lean) realises $S$
by localising the polynomial ring at the powers of its variable.
The induced map is an open immersion with image $D(\tau)$, the complement
of the image of the zero section.
[puncturedFamily_range](Cutting/Degeneration/PuncturedProduct.lean#L39)
checks that the induced open immersion into $\mathcal Y$ omits exactly
the image of the central fibre.

### The two changes of base

We need to recognise the two sides as Proj schemes over $S$ before
using the substitution. On the left we extend coefficients from
$K[\tau]$ to $S$. On the right we extend coefficients from $K$ to $S$.
Both extensions are flat, the first by localisation and the second
because $K$ is a field.

Here is the general argument in
[proj_flat_baseChange](Cutting/Degeneration/ProjExtension.lean#L26).
Suppose $R\to S$ is flat, $g\colon A\to B'$ is graded and
$S\otimes_R A\simeq B'$ by $s\otimes a\mapsto s\,g(a)$.
For $f$ homogeneous of positive degree the desired chart map is
$$
S\otimes_R (A[f^{-1}])_0
  \longrightarrow (B'[g(f)^{-1}])_0,\qquad
s\otimes\frac{a}{f^k}\longmapsto s\,\frac{g(a)}{g(f)^k}.
$$

* **Injectivity.** Embed the degree-zero fractions in the full
  localisation. Flatness keeps this inclusion injective after tensoring.
  The map between the full localisations is an isomorphism by
  [localisation and scalar extension](Cutting/Degeneration/LocalizedTensor.lean).
  This gives injectivity on the chart, including when $f$ is a zero divisor.
* **Surjectivity.** For a numerator of degree $k\deg f$, expand it as
  a sum of $s\,g(a)$ and project to that degree. Each surviving term has
  a numerator of the required degree in $A$ and we keep the same
  denominator throughout. The same projection in every positive degree
  proves that the images of positive-degree elements generate the
  irrelevant ideal upstairs. See [ChartSpan.lean](Cutting/Degeneration/ChartSpan.lean).

[FlatPushout.lean](Cutting/Degeneration/FlatPushout.lean) and
[ChartExtension.lean](Cutting/Degeneration/ChartExtension.lean) give
the pushout of chart rings. The inverse image of $D_+(f)$ is
$D_+(g(f))$, so checking these squares on the standard cover proves
the pullback property on schemes. [RayProjExtension.lean](Cutting/Degeneration/RayProjExtension.lean)
applies this to the ray using the existing basis comparison.

### The substitution over the common base

In the varying equations $z_iw_i=q+\tau\sum_j A_{ij}s_j$, set
$s'_j=\tau s_j$. The new coordinates satisfy the equations at $1$.
Conversely $s_j=\tau^{-1}s'_j$ is regular everywhere on $U$.
We keep $q,y,z_i,w_i$ fixed. On coordinate rings the map from the
constant model to the varying model is therefore diagonal in the
normal forms. For $a=(m,x,h,k_2,\ldots,k_n)$, its coefficient is
$$
\tau^{k_2+\cdots+k_n}.
$$
[unitBaseChange_symm_basis](Cutting/Degeneration/UnitCoordinates.lean#L40)
proves this formula in the tensor products. The exponent of $y$ does
not contribute. The inverse of the previously defined algebra
isomorphism appears here because sections pull back.

[unitSchemeProduct](Cutting/Degeneration/UnitScheme.lean#L29)
uses the graded substitution on Proj and
[ProductComparison.lean](Cutting/Degeneration/ProductComparison.lean)
identifies the fixed model with the scheme fibre at one.
Once the product over $U$ is proved,
[puncturedProductBaseChange](Cutting/Degeneration/PuncturedProduct.lean#L68)
pulls it back along any morphism $W\to U$, including non-flat morphisms.
This last step uses the universal property of pullbacks alone.

## Why the family is projective

We want one set of homogeneous coordinates over $K[\tau]$ that embeds
the whole family. A finite set of algebra generators may have several
different tensor degrees. The point of taking a Veronese is to bring the
degrees together without changing the scheme.

[ProjectiveFamily.lean](Cutting/Degeneration/ProjectiveFamily.lean#L67)
gives **projFamily_projective**. Under the same incomparability hypothesis
that gives $B_0=K[\tau]$, it produces an integer $n$ and a closed immersion

$$
j\colon \operatorname{Proj}B \hookrightarrow
\mathbb P^n_{K[\tau]},\qquad \operatorname{pr}\circ j=\pi.
$$

There is no need to start again on each fibre. The stronger result
**projFamily_veronese** retains the construction of the embedding for
every positive multiple of some fixed $D$. For the theorem under the
bounded real-region hypotheses, start at
[theorem21_projective](Cutting/Degeneration/ProjectiveFamily.lean#L87).
It also records projectivity of each fibre at a $K$-point, applying the argument
to the specialised algebra and using the pullback isomorphism.

### Putting the generators in a single degree

For the general proof, let $B$ be a finitely generated graded algebra over
a commutative ring $R$, with $R\xrightarrow{\sim} B_0$. Choose homogeneous
generators $u_1,\ldots,u_s$ of positive degrees $d_1,\ldots,d_s$.
Put $L=\prod_i d_i$. The proof takes $D=(s+1)L$, a convenient sufficient
bound. The actual factorisation works whenever $L\mid N$ and $N\ge sL$
with $N>0$.

To see where the bound enters, start with a monomial
$\prod_i u_i^{a_i}$ of degree $mN$ with $m\ge2$. As long as its
remaining degree exceeds $sL$, some $a_i d_i$ must be at least $L$.
We can then remove the factor $u_i^{L/d_i}$ of degree exactly $L$.
We need $N/L$ such factors. Just before the last removal we still have
degree at least $N+L>sL$, so the procedure cannot stop early. Group the
removed factors into a product of degree $N$ and repeat on the remainder.

Only finitely many products have degree $N$. Projecting an arbitrary
linear combination of monomials onto the degree-$mN$ piece shows that
the factorisation proves generation even when there are relations among
the $u_i$. This is the argument in
[VeroneseGeneration.lean](Cutting/Degeneration/VeroneseGeneration.lean).
[Veronese.lean](Cutting/Degeneration/Veronese.lean) constructs the
subalgebra and its grading, and
[exists_standard_veronese](Cutting/Degeneration/VeroneseProj.lean#L47)
gives degree-one generation of
$B^{(N)}=\bigoplus_{m\ge0} B_{mN}$ for every positive multiple of $D$.

### Why Proj is unchanged

Here every $N>0$ works. For $f\in B_{mN}$ with $m>0$, the inclusion
induces an isomorphism of the degree-zero localisations

$$
\left(B^{(N)}[f^{-1}]\right)_0
\xrightarrow{\sim} \left(B[f^{-1}]\right)_0 .
$$

Indeed a homogeneous fraction $a/f^k$ of degree zero on the right has
$a\in B_{kmN}$, precisely degree $km$ in the Veronese. This accounts
for all fractions, including when the chosen element is a zero divisor.
These opens cover the original Proj because $D_+(b^N)=D_+(b)$ for
every positive homogeneous $b$. The proof uses this equality of opens
without assuming that the image of the irrelevant ideal of the Veronese
contains the entire irrelevant ideal of $B$.

[ScaledAway.lean](Cutting/Degeneration/ScaledAway.lean) checks the chart
maps on the intersections $D_+(fg)$.
[ProjGluing.lean](Cutting/Degeneration/ProjGluing.lean) glues the maps
in both directions. [ScaledIso.lean](Cutting/Degeneration/ScaledIso.lean)
verifies that the comparison respects the base ring. The result is
[veroneseProjIso](Cutting/Degeneration/VeroneseProj.lean#L25), an
isomorphism of schemes over $\operatorname{Spec}R$.

### From the Veronese to a closed immersion

Choose degree-one generators $x_0,\ldots,x_n$ of the Veronese. Evaluating
$X_i$ at $x_i$ gives a graded surjection from $R[X_0,\ldots,X_n]$.
Any lift of a homogeneous element of degree $m$ can be projected to
degree $m$ and still maps to that element. Consequently evaluation is
surjective on *each* graded piece, which makes the induced map of rings
on each standard affine chart surjective as well. See
[LinearPresentation.lean](Cutting/Degeneration/LinearPresentation.lean)
and [ProjClosedImmersion.lean](Cutting/Degeneration/ProjClosedImmersion.lean).
Composing with the preceding isomorphism gives the desired embedding.

[ProjectiveEmbedding.lean](Cutting/Degeneration/ProjectiveEmbedding.lean)
defines **ProjectiveOver** by this closed-immersion criterion, using
mathlib's **IsClosedImmersion** and the Proj of the polynomial ring
in $n+1$ variables with its ordinary total-degree grading.
[projToBase_projective](Cutting/Degeneration/VeroneseProj.lean#L67)
is the resulting general theorem. Its proof is independent of the
flatness and properness arguments.

## The polarisation and its sections

There are two degree conditions here. The weights of the regraded
algebra make sense for **every** $N>0$. To use the forms of degree $N$
as frames of a line bundle on the coarse Proj and to compute all its
sections we choose $N$ sufficiently divisible.
[Polarisation.lean](Cutting/Degeneration/Polarisation.lean)
uses one common multiple throughout.

### Which bundle does the embedding give?

Let $f_i$ be forms of degree $N$. On $D_+(f_i)$ the form $f_i$ is a
frame, so a degree-$mN$ form $b$ has local coordinate $b/f_i^m$.
On an overlap the coordinates are related by
$$
s_j=s_i(f_i/f_j)^m .
$$
[ProjRatios.lean](Cutting/Degeneration/ProjRatios.lean) constructs
$f_i/f_j$ in the structure sheaf, checks its inverse and the cocycle
law and proves $(f_i/f_j)^m=f_i^m/f_j^m$. The
[modules of sections](Cutting/Degeneration/TwistSections.lean)
are compatible families of these coordinates on arbitrary opens.
Projection to one coordinate gives a linear trivialisation on every
open inside its chart. [TwistSheaf.lean](Cutting/Degeneration/TwistSheaf.lean)
proves unique gluing over arbitrary covers. These are explicit sheaf
data. No choice of a root of a line bundle is involved.

The [degree cover](Cutting/Degeneration/DegreeCover.lean) works over the
whole affine line. For the actual embedding through the Veronese,
[ScaledRatios.lean](Cutting/Degeneration/ScaledRatios.lean) and
[EmbeddingRatios.lean](Cutting/Degeneration/EmbeddingRatios.lean#L113)
show that the projective coordinate charts pull back to $D_+(f_i)$,
cover the source, and pull $X_i/X_j$ back to $f_i/f_j$ as a unit on the
whole overlap. This identifies the hyperplane transition functions
with those of $\mathcal O(N)$.

### Why every section on the central fibre comes from a form

Write $C$ for the full lattice-point cone and $X^a$ for its monomials.
[MonomialCover.lean](Cutting/Degeneration/MonomialCover.lean)
lets us use monomial frames of degree $N$ on the central fibre.
On such a chart a regular function can be written $A_a/(X^a)^{k_a}$.
The [overlap equations](Cutting/Degeneration/TwistFractions.lean)
say that the expressions
$$
A_a(X^a)^m/(X^a)^{k_a}
$$
agree after clearing denominators. Indeed we can compare them at the
zero homogeneous prime, which lies in every nonzero monomial chart.
Forgetting the degree on the dense torus gives a single Laurent polynomial
$F$. We know its degree separately, namely $mN$.

The question is whether a Laurent exponent $b$ with this degree could
lie outside $C$ and still extend across every chart. Suppose it did.
Choose a strict label $p$. Among the finitely many inequalities
$\phi\geq0$ of the cone other than the degree inequality, maximise
$-\phi(b)/\phi(p)$. This maximum is positive. The integral point
$$
a=-\phi(b)p+\phi(p)b
$$
has positive degree, lies on $\phi=0$ and satisfies all the other
inequalities by maximality. No power of its monomial can clear the
defect, since $\phi(b+\ell a)=\phi(b)<0$ for every $\ell\geq0$.
This contradicts regularity on $D_+(X^a)$. There are only finitely many
walls to test. Choose a positive-degree point on each wall that admits
one and take common multiples of their degrees. We can then run the test
with degree-$N$ monomials alone, uniformly in $m$.

[ConeSections.lean](Cutting/Degeneration/ConeSections.lean) proves this
criterion. [LaurentGluing.lean](Cutting/Degeneration/LaurentGluing.lean)
recovers the form from $F$, using injectivity of the Laurent map in
each fixed degree. The resulting
[linear equivalence](Cutting/Degeneration/ConeTwist.lean) is
$$
K[C]_{mN}\ \simeq\ H^0(Y_0,\mathcal O(N)^{\otimes m}), \qquad m\geq 0.
$$
Here we use the cone Proj model of $Y_0$ in the pullback square at zero.
[TwistRestriction.lean](Cutting/Degeneration/TwistRestriction.lean)
lifts each monomial frame along the graded quotient, checks the pullback
of the ratios and the coordinates of each section, and shows that every
central section lifts to a homogeneous section of the family.

### Where the dilation appears

The coaction records the residual and retained exponents $v=(x,h,k_2,\ldots,k_n)$.
Together with the degree they specify a unique cone label. Thus each
occurring character has multiplicity one. For $m,N>0$,
[PolytopeDilation.lean](Cutting/Degeneration/PolytopeDilation.lean#L170)
gives
$$
v\text{ occurs in degree }m\text{ of }K[C]^{(N)}
\quad\Longleftrightarrow\quad
(mN,v)\in C
\quad\Longleftrightarrow\quad v/(mN)\in P_d .
$$
In particular the degree-one polytope of the regraded algebra is
$NP_d$. Division by $N$ gives the rational polarisation in the draft.
The weight convention is the coaction on forms. The section comparison
transfers those coordinates to the twist.

## Why the central fibre is normal and where the torus sits

[Theorem21Proj.lean](Cutting/Degeneration/Theorem21Proj.lean) gives two
entries to the result. **theorem21_bounded** uses a lattice embedded in
its real span, a real extension of $L$, a bounded nonempty base region and
$d>0$. **theorem21_proj** uses the two consequences of the geometric
hypotheses directly, namely incomparability and a finite real combination
of lattice vectors representing one point of the region.
Both refer to the scheme fibre defined by the categorical pullback.

1. **Normality.** Record all the integral inequalities of $C$ as
   nonnegative exponents. This embeds $K[C]$ into a polynomial ring.
   If two image exponents have nonnegative difference, that difference
   belongs to the image as well. Hence discarding terms outside the
   image commutes with multiplication by $K[C]$. When a polynomial
   quotient witnesses divisibility between two elements of $K[C]$,
   projecting it back witnesses divisibility in $K[C]$.
   [ConeNormal.lean](Cutting/Degeneration/ConeNormal.lean) uses this
   fact to descend integral closure. [NormalStalks.lean](Cutting/Degeneration/NormalStalks.lean)
   descends integral closure from the ordinary localisation to its
   homogeneous degree-zero subring. The result holds at every scheme
   point, even without any assumption that the algebra is generated in
   degree one.
2. **The open torus.** [Interior.lean](Cutting/Degeneration/Interior.lean)
   chooses a sufficiently large tensor degree, rounds the scaled real
   coefficients down and sets all retained exponents equal to one.
   The bounded rounding error leaves every inequality strict. For the
   resulting label $p$, [TorusChart.lean](Cutting/Degeneration/TorusChart.lean)
   sends $X^a/(X^p)^j$ to the character with exponent $a'-jp'$, where a
   prime drops the degree coordinate. Every character occurs because
   $(0,v)+jp$ lies in $C$ for $j$ sufficiently large. Thus $D_+(X^p)$
   is $\operatorname{Spec}K[M\oplus\mathbb Z^n]$. It contains the
   generic point, the homogeneous zero ideal. [ToricModel.lean](Cutting/Degeneration/ToricModel.lean)
   gives the dense open immersion over $K$ and proves integrality.
3. **Translations.** A torus point $\chi$ acts on $X^a$ by the factor
   $\chi(a')$. On the fraction above the factor becomes $\chi(a'-jp')$.
   [TorusOrbit.lean](Cutting/Degeneration/TorusOrbit.lean) checks the
   identity and composition laws for these Proj automorphisms and the
   commutative square with translation on the dense open.

## The algebraic torus action on the central fibre

A translation by one point tells us how to move along the torus.
We also want this motion to depend algebraically on the point doing the
translating, even when the point being moved lies on the boundary.
[centralTorusAction](Cutting/Degeneration/CentralAction.lean#L44)
constructs one morphism over $K$
$$
\alpha\colon T\times_K Y_0\longrightarrow Y_0,\qquad
T=\operatorname{Spec}K[\Lambda],\qquad \Lambda=M\oplus\mathbb Z^n.
$$
Here $Y_0$ is the pullback at zero.
[theorem21_toric](Cutting/Degeneration/Theorem21Toric.lean#L24)
combines this construction with flatness, projectivity, the product
away from zero and the identification of the central fibre.

### Which torus acts?

The lattice injection $L\colon M\hookrightarrow\mathbb Z^\iota$ with
$\iota$ finite makes $M$ a finitely generated torsion-free abelian group.
[TorusLattice.lean](Cutting/Degeneration/TorusLattice.lean) chooses a
basis of $\Lambda$ and proves that the change of coordinates on $T$
respects multiplication. Thus the acting group is a split torus.
The construction of the action uses no preferred basis.

For a scheme $W$ over $K$, a point $t\colon W\to T$ assigns to each
$\lambda\in\Lambda$ a unit $t(\lambda)$ of $\Gamma(W,\mathcal O_W)$,
multiplicatively in $\lambda$. To see this, pull back the character
$\chi^\lambda$. Its inverse is the pullback of $\chi^{-\lambda}$.
Conversely such values, together with the map on constants, determine
a map out of the group algebra. [SpecPoints.lean](Cutting/Degeneration/SpecPoints.lean)
and [UniversalCharacter.lean](Cutting/Degeneration/UniversalCharacter.lean)
give this description for arbitrary $W$.

[TorusGroup.lean](Cutting/Degeneration/TorusGroup.lean#L69) constructs
the unit section, multiplication $T\times_K T\to T$ and inversion.
For example, on $T\times_K T$ take the product of the two universal
systems of character values. [TorusGroupLaws.lean](Cutting/Degeneration/TorusGroupLaws.lean)
proves the group equations on all scheme-valued points.

### The universal point gives a morphism on the whole boundary

Write $X=\operatorname{Proj}K[C]$ and $a=(m,\lambda)\in C$.
At the universal point of $T$ the value of $\lambda$ is the unit
$\chi^\lambda\in K[\Lambda]$. The old diagonal substitution now
works over $D=K[\Lambda]$. Its effect on the graded ring is
$$
K[C]\longrightarrow D[C]\simeq K[\Lambda]\otimes_K K[C],
\qquad X^{(m,\lambda)}\longmapsto
\chi^\lambda\otimes X^{(m,\lambda)}.
$$
The factor $\chi^\lambda$ has tensor degree zero and is invertible.
Consequently the substitution over $D$ is a graded automorphism of
$D[C]$, with inverse using $\chi^{-\lambda}$. This is why passing to
Proj gives an everywhere defined morphism, including on all the faces.

[coneProjMap_isPullback](Cutting/Degeneration/ConeChange.lean#L115)
identifies $\operatorname{Proj}D[C]$ with $T\times_K X$ by flat
extension of the ground field. On this model we apply the universal
automorphism and project back to $X$. [ConeActionPoints.lean](Cutting/Degeneration/ConeActionPoints.lean#L25)
checks that this composite is induced by the displayed
[coaction](Cutting/Degeneration/ConeDiagonal.lean#L62) and that evaluation
at a $K$-point gives the original translation on the entire Proj.

### Checking the laws and the open orbit

Let $t,u\colon W\to T$ and $x\colon W\to X$ be maps over $K$.
To compare the two actions, put $R=\Gamma(W,\mathcal O_W)$.
The map $W\to\operatorname{Spec}R$ and $x$ determine a lift of $x$
to $\operatorname{Proj}R[C]$ by the pullback property. The diagonal
automorphism associated to $u$ acts over $\operatorname{Spec}R$, so
we can apply the automorphism associated to $t$ to the resulting lift.
The multipliers on $X^{(m,\lambda)}$ have product
$t(\lambda)u(\lambda)=(tu)(\lambda)$. For the unit all the multipliers
are one.

[ConeActionLaws.lean](Cutting/Degeneration/ConeActionLaws.lean) makes
this calculation for every $W$. Taking the universal tuples gives the
[diagram identities](Cutting/Degeneration/ActionDiagrams.lean) on $X$
and $T\times_K(T\times_K X)$. This argument works over finite fields
and for non-reduced test schemes.

For the open immersion $j\colon T\hookrightarrow X$ defined by a
strict monomial, [ConeOpenOrbit.lean](Cutting/Degeneration/ConeOpenOrbit.lean#L67)
proves the equality on $T\times_K T$
$$
\alpha_X\circ(\mathrm{id}_T\times j)=j\circ\mu_T.
$$
The computation on fractions survives a change of coefficients
by [TorusChartChange.lean](Cutting/Degeneration/TorusChartChange.lean)
and [TorusChartEval.lean](Cutting/Degeneration/TorusChartEval.lean).
Finally [ActionTransport.lean](Cutting/Degeneration/ActionTransport.lean)
transports the entire diagram across $Y_0\simeq X$ over $K$.
The strict monomial specifies the open chart.
[centralDenseTorusAction_act](Cutting/Degeneration/CentralAction.lean#L71)
shows that the action morphism is independent of this choice.

[NormalToricOver](Cutting/Degeneration/CentralAction.lean#L26) packages
integrality, normal local rings, a finite free character lattice and
a [dense equivariant torus](Cutting/Degeneration/SchemeAction.lean#L62).
Projectivity of the fibre is recorded separately in the combined theorem.

## A concrete check on the cut of $T^*\mathbb{CP}^2$

The [degree-$m$ basis](Cutting/Degeneration/TensorDegree.lean#L93)
restricts the basis of the ray to the actual homogeneous submodule.
The proof extracts the $m$-th coefficient of an arbitrary linear
combination and shows that only terms of tensor degree $m$ survive.

[ProjectivePlane.lean](Cutting/Degeneration/ProjectivePlane.lean#L145) uses
$\beta=(x_1,x_2,ma-x_1-x_2)$. The full set of labels is in bijection with
two triples of nonnegative integers of sums $m(a+d)$ and $md$. Taking
coordinatewise differences recovers $\beta$ and taking minima recovers
the three remaining exponents. Hence the count in degree $m$ is

$$
\binom{m(a+d)+2}{2}\binom{md+2}{2}.
$$

[tensorDegree_rank](Cutting/Degeneration/TensorDegree.lean#L108) proves this
is the rank in **every** fibre. In particular
[first_degree_rank](Cutting/Degeneration/TensorDegree.lean#L115) gives
$6\cdot3=18$ when $a=d=m=1$. In the draft's description, the three
weights $\beta=e_i$ each give $z_iq,z_iy,z_is_2$. Nine other weights each
give one monomial. The formula counts labels with multiplicity.

[ProjectivePlaneProj.lean](Cutting/Degeneration/ProjectivePlaneProj.lean)
applies the scheme theorem to these three normals. None of the 18 labels
in degree one is strict. Indeed, $h,k_2>0$ and the strict inequality for
the empty subset give $m>h+k_2$ at $d=1$, hence $m\ge 3$. Equality is
attained by the label $(3,0,1,1)$, where $0$ is the zero residual weight.
With the chosen lift, $\beta=(0,0,3)$ and the monomial is
$z_3^3 q y s_2$. Its standard open is a dense four-dimensional torus.

The embedding needs less than the torus chart. At $a=d=1$ the
eighteen degree-one forms already give a closed immersion of the family
into $\mathbb P^{17}_{K[\tau]}$. To see why, take a monomial of degree
$m$ before imposing the moment equations. Write $u$ for the number of
$w$ factors and $v$ for the number of factors from $q,y,s_2$. We have
$u+v=m$, and there are $m+u=2u+v$ factors of type $z$. Pair each $w$
with two $z$'s and each remaining factor from $q,y,s_2$ with one $z$.
This gives $m$ words of degree one.
[PlaneRawGeneration.lean](Cutting/Degeneration/PlaneRawGeneration.lean)
proves this factorisation.

A word containing $z_iw_i$ reduces by the moment equations to a linear
combination of the first nine forms. The other nine forms are
$z_i z_j w_\ell$ with $i\le j$ and $\ell\notin\{i,j\}$.
[PlaneCoordinates.lean](Cutting/Degeneration/PlaneCoordinates.lean)
uses the degree-one span to deduce generation of the whole algebra.
[embedding17](Cutting/Degeneration/PlaneEmbedding.lean#L68) constructs
the relative closed immersion.
[planeCoordinate_specializes](Cutting/Degeneration/PlaneEmbedding.lean#L46)
checks that coordinate $i$ specialises to coordinate $i$ for every
parameter, including zero.

We can also see the global product in these same coordinates.
[PlaneProduct.lean](Cutting/Degeneration/PlaneProduct.lean#L67)
checks the pullback of all eighteen forms in the Laurent extension.
Exactly the [three indices](Cutting/Degeneration/PlaneProduct.lean#L30)
for $z_1s_2,z_2s_2,z_3s_2$ acquire the factor $\tau$.
The other fifteen are unchanged. Thus in an ordering with the three
transverse forms first, the substitution on homogeneous coordinates is
$$
\operatorname{diag}(\tau,\tau,\tau,1,\ldots,1).
$$
Its inverse uses $\tau^{-1}$ in exactly these three places. This shows
concretely why this choice of trivialisation is defined away from zero.

### How the larger torus separates the eighteen sections

At zero the relevant label is $(1,x,h,k_2)$ and its character is
$(x,h,k_2)$ in $\mathbb Z^2\oplus\mathbb Z^2$. For a fixed
$\beta=e_i$ let $x_i$ be the corresponding residual weight. The three
sections over that weight give the following characters.

| Section | Character |
|---|---|
| $z_iq$ | $(x_i,0,0)$ |
| $z_iy$ | $(x_i,1,0)$ |
| $z_is_2$ | $(x_i,0,1)$ |

In particular $z_iq$ and $z_is_2$ have the same residual and auxiliary
weights. The new coordinate $k_2$ separates them.
[CentralCharacters.lean](Cutting/Degeneration/CentralCharacters.lean#L22)
computes the coaction after specialising the family basis at zero.
For any fixed tensor degree the omitted degree is recoverable, so
the character determines the label. The last two lemmas of that file
check this formula and injectivity for the exact eighteen indices
of the projective embedding.
[ProjectivePlane.central_action](Cutting/Degeneration/Theorem21Toric.lean#L54)
uses the degree-three chart above to exhibit the dense orbit of this
same action.

## The moment calculations

[central_image_iff](Cutting/Degeneration/Image.lean#L59) constructs actual
complex $z,w,q,y,U$ for every point of the closed simplex at fixed $\ell$,
including its boundary. It also proves the converse. It requires at least
one pair and every $c_i\ne0$.

[Regular.lean](Cutting/Degeneration/Regular.lean#L34) checks the inverse
$s=v+U$ and the two local formulae for a pair. When $\ell_i>0$,
$|z_i|^2\ge2\ell_i$, so division by $z_i$ works along the entire level,
even at $q=0$. When $\ell_i<0$ the same argument uses $w_i$. With
$\mathcal S(x)<d$ and all $\ell_i(x)\ne0$, the stabiliser equations force
every group coordinate to be one.

[Radial.lean](Cutting/Degeneration/Radial.lean#L353) proves that the
angle-preserving change of coordinate is a circle-equivariant bijection
and satisfies $|\widehat q|^2/2=\sum_i b_i(q)-\mathcal S(x)$. The
rationalised scale has a positive value at zero under the regularity
hypotheses.

## Remark 3.2. Why the radial map is symplectic

Fix the residual value $x$ and write $\ell_i=\ell_i(x)$. Assume there
is at least one pair and that all $\ell_i$ and $c_i$ are nonzero.
The plane calculation needs no hypothesis on $d$. The strict inequality
$\mathcal S(x)<d$ gives positivity of the final cutting level.

The point needing care is $q=0$. The entire opposite face of the
moment simplex lies there. We can keep the area interpretation of
[Remark 3.2](../AlgebraicCutting/research-log-draft/sections/transport.tex#L258)
and avoid differentiating an angle by working in Cartesian coordinates.
The combined result is [remark32](Cutting/Degeneration/Remark32.lean#L88).

### From the pairs to a form on the plane

We use the original coefficients in $z_iw_i=c_iq$. Multiplying $w_i$
by a scalar of modulus different from one would change its form. The
[standard form](Cutting/Degeneration/PlaneForm.lean) is
$dx\wedge dy/(2\pi)$ on $\mathbb C$ with the orientation $(1,\mathrm i)$.
Lean represents a two-form by a field of continuous alternating
real bilinear maps. Closedness means vanishing of the exterior derivative.

For one pair put $t=|q|^2$ and $s=\sqrt{\ell^2+|c|^2t}$. The
[section](Cutting/Degeneration/PairSection.lean) sets the larger
entry equal to the positive number $\sqrt{s+|\ell|}$, and the other
entry to $cq/\sqrt{s+|\ell|}$. The larger entry is $z$ for $\ell>0$
and $w$ for $\ell<0$. The section is smooth everywhere, and every
solution lies on its orbit by a unique pair of opposite phases.

Why does the choice of these phases disappear? Write
$[u,v]=\operatorname{Im}(\bar u v)$ and let $(a,b)$ and $(e,f)$ lift
the tangent vectors $u$ and $v$ in the $q$-plane. For the first lift
the linearised equations are
$$
\operatorname{Re}(\bar z a)=\operatorname{Re}(\bar w b),
\qquad wa+zb=cu.
$$
The same equations hold for $(e,f)$ over $v$. Expanding the determinant
of the two product differentials gives
$$
(|z|^2+|w|^2)\bigl([a,e]+[b,f]\bigr)=|c|^2[u,v].
$$
The fixed moment equation cancels the cross terms. Since the prefactor
on the left equals $2s>0$, this determines the pairing for any lifts,
including at $q=0$. See [pair_det_reduction](Cutting/Degeneration/PairTangent.lean#L99)
and [reducedForm_lifts](Cutting/Degeneration/PairReduction.lean#L36).
Lean also [checks the pullback](Cutting/Degeneration/PairReduction.lean#L53)
along any differentiable section of these equations.

Summing the contributions with their period-one normalisation gives
$$
\omega_q=\frac{B_x'(t)}{\pi}\,dx\wedge dy,\qquad
B_x'(t)=\sum_i\frac{|c_i|^2}{4\sqrt{\ell_i^2+|c_i|^2t}}.
$$
Here $B_x(t)$ is `discArea ℓ c t`, originally defined by the increase
in the sum of the $w$-moments.

### Integrating the form

[planeArea](Cutting/Degeneration/Remark32.lean#L32) integrates the value
of the two-form on $(1,\mathrm i)$ against ordinary Lebesgue measure.
The density is continuous and integrable on every closed disc.
[DiscIntegral.lean](Cutting/Degeneration/DiscIntegral.lean) uses radial
integration and the fundamental theorem of calculus to obtain
$$
\int_{|q|\leq r}\omega_q
=\int_0^r 2\rho B_x'(\rho^2)\,d\rho
=B_x(r^2)-B_x(0)=B_x(r^2).
$$
In particular, the subtraction of the slack is forced by the lower
endpoint. [DiscImage.lean](Cutting/Degeneration/DiscImage.lean) shows
that the entire closed disc maps onto the standard disc of radius
$\sqrt{2B_x(r^2)}$. Both assertions include $r=0$.

### The pullback at the centre and away from it

Write $\Psi(q)=a(t)q$. The rationalised scale satisfies
$$
a(t)^2=\sum_i\frac{|c_i|^2}{\sqrt{\ell_i^2+|c_i|^2t}+|\ell_i|},
\qquad t a(t)^2=2B_x(t).
$$
Each radicand and denominator stays positive at $t=0$.
[RadialDensity.lean](Cutting/Degeneration/RadialDensity.lean#L107)
differentiates the second identity on the closed half-line, using
uniqueness of the derivative there. The
[Cartesian Jacobian](Cutting/Degeneration/RadialJacobian.lean#L67) is
$$
\det_{\mathbb R} D\Psi(q)=a(t)^2+2t\,a(t)a'(t)=2B_x'(t)>0.
$$
Consequently $\Psi^*\omega_{\rm std}=\omega_q$.
The [inverse function theorem](Cutting/Degeneration/PlaneDiffeomorph.lean#L25)
gives smoothness of the global inverse using the earlier bijection.
[RadialSymplectic.lean](Cutting/Degeneration/RadialSymplectic.lean#L71)
proves the equality of differential forms, and
[radialMap_pullback_pairs](Cutting/Degeneration/Remark32.lean#L74)
identifies its right hand side with the sum pulled back from the pairs.

For the [cut of $T^*\mathbb{CP}^2$](Cutting/Degeneration/PlaneRadial.lean#L37)
at the barycentre, $\ell_i=1/3$ and $c=(1,1,-2)$. On the edge $h+k_2=1$
we have $q=0$. Here $a(0)^2=(1+1+4)/(2/3)=9$, so $D\Psi(0)=3\,\mathrm{id}$
and the original form is nine times the standard one at the centre.

### Before the last circle quotient

[RadialProduct.lean](Cutting/Degeneration/RadialProduct.lean#L62) extends
$\Psi$ by the identity on the finite tuple of $U$ and $y$ coordinates.
The product diffeomorphism preserves the indicated forms, commutes with
the diagonal circle and restricts to a bijection of the entire cutting
levels. Its target equation is
$$
\frac12\bigl(|\widehat q|^2+\|U\|^2+|y|^2\bigr)=d-\mathcal S(x).
$$

## The projective reduction at a regular residual value

Why does the slack determine the scale of the reduced form? After the
radial change, each complex line through the origin meets the level
in one circle. The radius is $\sqrt{2r}$, where $r=d-\mathcal S(x)$.
The factor $r$ enters when we compare the form on that sphere with
the form on the space of lines.

[Hopf.centralReduction](Cutting/Degeneration/CentralReduction.lean#L92)
combines the topological, smooth and symplectic assertions. Its
[conclusion](Cutting/Degeneration/CentralReduction.lean#L65) is stated
for the original coordinates after the first reduction. The index
type $\kappa$ labels $U_2,\ldots,U_n,y$. Take `Fin n` for $\kappa$ to
obtain $\mathbb{CP}^n$. The hypotheses are the strict inequality
$\mathcal S(x)<d$, the inequalities $\ell_i(x)\ne 0$, and a finite
nonempty collection of pairs with $c_i\ne0$.

### Which space is the quotient?

Write $V=\mathbb C\times\mathbb C^\kappa$, and let $F$ be the product
diffeomorphism from the preceding section. Let $Z_x$ be the original
last cutting level. The map in
[centralHomeo](Cutting/Degeneration/HopfOrbit.lean#L224) is
$$
Z_x/S^1 \longrightarrow \mathbb P(V),\qquad
[(q,U,y)]\longmapsto[\Psi_x(q):U:y].
$$
The source is a quotient of the level by the phase relation, with
its quotient topology. The target is Mathlib's projectivization over
$\mathbb C$ with its quotient topology. On the sphere two representatives
of the same line differ by a scalar of modulus one. For the inverse,
choose any representative $z\ne0$, rescale it to
$\sqrt{2r/\langle z,z\rangle}\,z$, apply $F^{-1}$ and take its orbit.
Both maps are continuous. Positivity of $r$ excludes the origin and
makes the phase action free.

### How do we recognise the smooth structure?

When entry $i$ is nonzero, set it equal to one to get an affine
representative $s_i(w)$. Moving the chosen coordinate to the front
gives $(1,w)$. These [affine charts](Cutting/Degeneration/HopfAtlas.lean#L230)
cover every line and give a smooth real manifold. The instances are
scoped to `Cutting.Degeneration.Hopf`. In particular, points with
$q=0$ are covered by choosing a nonzero entry of $U$ or $y$.

We use these charts on the orbit space via the homeomorphism.
To check that this really gives the quotient smooth structure,
[quotient_smooth_iff](Cutting/Degeneration/CentralReduction.lean#L53)
tests an arbitrary map from a real normed space at a point. It is
smooth there precisely when it locally admits a smooth lift to
$Z_x$ in the original ambient coordinates. In one direction the lift
in chart $i$ is
$$
L_i(w)=F^{-1}\left(\sqrt{\frac{2r}{\langle s_i(w),s_i(w)\rangle}}\,s_i(w)\right).
$$
Conversely, apply $F$ to a lift and divide by a nonvanishing coordinate
on a neighbourhood. The proof works at every point of the level.

### Where does the scale come from?

Use the Hermitian pairing conjugate linear in its first argument,
write $N=\langle z,z\rangle$, and remove the complex line component
of a tangent lift by putting
$$
P_z u=u-\frac{\langle z,u\rangle}{N}z .
$$
The [homogeneous Fubini–Study formula](Cutting/Degeneration/FubiniStudy.lean#L48)
on lifts $u,v$ is
$$
\omega_{\rm FS,[z]}(d\pi_z u,d\pi_z v)
=\frac{\operatorname{Im}\langle P_z u,P_z v\rangle}{\pi N}.
$$
Under a change of homogeneous representative the velocity becomes
$au+bz$ at $az$, with $a\ne0$. Its horizontal projection is $aP_z u$.
This proves independence from the lift, even when the scalar varies.
[FSCharts.lean](Cutting/Degeneration/FSCharts.lean) checks the resulting
pullback law on every chart overlap and positivity on $(u,\mathrm i u)$
for $u\ne0$ in affine coordinates. Smoothness and closedness follow by
pulling back the constant ambient form along the sections at moment one.

On the sphere $N=2r$, the tangent equations say that $\langle z,u\rangle$
and $\langle z,v\rangle$ are purely imaginary. Thus the correction
$\langle u,z\rangle\langle z,v\rangle/N$ is real. Taking imaginary
parts gives the [sphere identity](Cutting/Degeneration/FubiniStudy.lean#L153)
$$
r\,\omega_{\rm FS,[z]}(d\pi_z u,d\pi_z v)
=\frac{\operatorname{Im}\langle u,v\rangle}{2\pi}.
$$
This calculation uses all tangent lifts, including phase directions.
[central_pairing](Cutting/Degeneration/CentralForm.lean#L156)
pulls the identity back through $F$ for every pair of vectors in the
kernel of the differential of the original cutting moment. Conversely,
[centralLift_pullback](Cutting/Degeneration/CentralForm.lean#L180)
evaluates the original form along $L_i$ on all affine tangent vectors.
The result is $r\,\omega_{\rm FS}$ on each whole chart.

### Checking the normalisation and two chambers

On the projective line in the affine coordinate $[1:w]$ the density is
$1/(\pi(1+|w|^2)^2)$. Its [integral on a disc](Cutting/Degeneration/FSLine.lean#L41)
of radius $R$ is $R^2/(1+R^2)$, and the integral over the whole affine
chart is one. The [same integral from the original level](Cutting/Degeneration/PlaneReduction.lean#L28)
is $d-\mathcal S(x)$. These are ordinary Lebesgue integrals in the chart.
The calculation fixes the normalisation used in the manuscript without
constructing the cohomology class $c_1(\mathcal O(1))$ in Lean.

For the first cut of $T^*\mathbb{CP}^2$, the
[barycentre](Cutting/Degeneration/PlaneReduction.lean#L43) has slack zero,
so the projective plane has scale one. At
[$x=(-1/3,1/3)$](Cutting/Degeneration/PlaneReduction.lean#L64)
we have $\ell=(-1/3,1/3,1)$. The slack is $1/3$, so the same quotient
construction gives a projective plane of scale $2/3$.

## Smoothness and submersion through zero

Can we move the parameter starting at **any** point of the central
level, even when $q=0$? We need a smooth neighbourhood to define
the gradient. We can also ask whether the parameter is still free
after we have imposed the real moments. The two questions call for
different arguments. [Transport.regularFamily](Cutting/Degeneration/RegularFamily.lean#L95)
proves both assertions in the
[coordinates of the draft](../AlgebraicCutting/research-log-draft/sections/transport.tex#L37).
The [fields of the conclusion](Cutting/Degeneration/RegularFamily.lean#L75)
include two proofs of `Manifold.IsSubmersion`, smooth inclusions,
surjectivity, local sections, compactness and a uniform estimate.

### One chart containing the entire level

Fix $x$ and write $\ell_i=\ell_i(x)$. The
[regularity hypotheses](Cutting/Degeneration/Regular.lean#L67) are
$\mathcal S(x)=\sum_i\max(0,-\ell_i)<d$ and $\ell_i\ne0$ for every $i$.
We work with a complex linear injection $L$ on the split coordinates
$(q,v)$. Here $i$ runs through a finite type `ι` of size $N$ and the
transverse coordinates through a finite type `κ` of size $n-1$.
In the [ambient coordinates](Cutting/Degeneration/TransportFamily.lean#L24)
$(\tau,z,w,U,y)$ the equations are

$$
 (z_i w_i)_i=L(q,v),\qquad (1-\tau)v=\tau U .
$$

The moment difference selects one member $u_i$ of each pair. Choose
$z_i$ for $\ell_i>0$ and $w_i$ for $\ell_i<0$. Then
[$|u_i|^2\ge 2|\ell_i|$](Cutting/Degeneration/TransportFamily.lean#L71)
everywhere on the joint level. Consequently a single open set in the
family, defined by $u_i\ne0$ for all $i$, contains the whole level.

To read the [coordinates of the chart](Cutting/Degeneration/TransportChart.lean#L27),
recover $(q,v)$ by a linear left inverse of $L$ and put $s=v+U$.
To go back from $(\tau,u,q,s,y)$, set

$$
 v=\tau s,\qquad U=(1-\tau)s,\qquad
 \text{other entry of pair }i=\frac{L(q,\tau s)_i}{u_i}.
$$

We divide only by the $u_i$. Thus $\tau$ is a free complex
coordinate at both endpoints, including the entire face $q=0$.
[Transport.upstairsSubmersion](Cutting/Degeneration/TransportChart.lean#L172)
constructs the complex manifold in the subspace topology and identifies
the projection with the first coordinate. Holding the other chart
coordinates fixed gives a [complex section](Cutting/Degeneration/TransportChart.lean#L195)
through the given point. In general the real moments change along it.

### Keeping the real moments fixed

The [joint level](Cutting/Degeneration/TransportFamily.lean#L43) imposes

$$
 B_i=\frac{|z_i|^2-|w_i|^2}{2}=\ell_i,\qquad
 C=\frac12\left(\sum_i |w_i|^2+|y|^2+\sum_j |U_j|^2\right)=d .
$$

To check all the equations at once we temporarily include $(q,v)$ as
graph coordinates. The [map to differentiate](Cutting/Degeneration/JointRank.lean#L28) is

$$
 ((z_iw_i)_i-L(q,v),\ v-\tau(v+U),\ B,\ C,\ \tau).
$$

Including $\tau$ in the output tests whether we can lift an arbitrary
parameter velocity while keeping every constraint fixed. First prescribe
every output velocity except $\dot C$. For the second equation we can
take $\dot U=-\dot v$ and solve for $\dot v$ directly. For each pair let
$p$ be the required product velocity and $m$ the required difference
velocity. The [pair calculation](Cutting/Degeneration/PairVelocity.lean#L49)
gives

$$
 \dot z=\frac{\bar w p+zm}{|z|^2+|w|^2},\qquad
 \dot w=\frac{\bar z p-wm}{|z|^2+|w|^2}.
$$

Now correct $\dot C$. Take $\dot\tau=0$ and
$(\dot q,\dot v,\dot U,\dot y)=(q,v,U,y)$, and apply the pair
calculation with $p=z_iw_i$ and $m=0$. This [radial variation](Cutting/Degeneration/JointRank.lean#L175)
leaves the other outputs fixed and has

$$
 \dot C=\sum_i\frac{|z_iw_i|^2}{|z_i|^2+|w_i|^2}+|y|^2+\sum_j|U_j|^2 .
$$

If it vanished, all products, $y$ and $U$ would be zero. Then
$|w_i|^2/2=\max(0,-\ell_i)$ and $d=\mathcal S(x)$. This is where
[strict slack](Cutting/Degeneration/JointRank.lean#L119) enters.
A multiple of the variation gives the missing velocity, proving
[surjectivity of the full differential](Cutting/Degeneration/JointRank.lean#L192).

The [inverse function theorem](Cutting/Degeneration/RegularNormal.lean#L83)
now gives charts on the level in which $\tau$ is the first coordinate.
We [remove the graph coordinates](Cutting/Degeneration/JointSubmersion.lean#L54)
using the same linear left inverse as before. The resulting
[real submersion](Cutting/Degeneration/JointSubmersion.lean#L123) has
target $\mathbb C$ viewed as a real plane and vertical real dimension
$N+2(n-1)+3$ before quotienting. Through
[each prescribed point](Cutting/Degeneration/JointSubmersion.lean#L138)
there is a smooth local section $\sigma$ on an open neighbourhood of
its parameter. It stays on the joint level and
$d\tau\circ d\sigma$ is the identity. This includes an open
neighbourhood of zero in the plane.

### Why a rank test at one suffices

For each $t\in\mathbb C$, the [converse](Cutting/Degeneration/RegularCriterion.lean#L109)
identifies `RegularLevel` with nonemptiness of the graph level at $t$
and surjectivity of the displayed differential at **every** point there.
To see why, consider the [core point](Cutting/Degeneration/RegularCriterion.lean#L40)
with all products zero, $U=0$ and $|y|^2/2=d-\mathcal S(x)$.
If $\ell_i=0$, both entries of that pair vanish there, so $dB_i=0$.
If $\mathcal S(x)=d$, then $y=0$ and every velocity keeping the $B_i$
fixed has $\dot C=0$. Indeed, in each pair either $w_i=0$ or $z_i=0$,
and in the latter case $\dot B_i=0$ forces the $w_i$ moment velocity
to vanish. This single point detects both failures of rank. Consequently
[checking the system at one](Cutting/Degeneration/RegularCriterion.lean#L123)
suffices to deduce the submersions for all parameters.

### Compactness and the edge of the triangle

Restrict to the closed real interval only now. Its
[joint level at fixed $x$](Cutting/Degeneration/TransportCompact.lean#L70)
is compact. The cut equation bounds $w,U,y$ and the differences then
bound $z$. Varying $\tau$ in the complex chart gives a continuous
choice of lift of $1$ with bounded length on this compact set.
[Transport.parameter_lower_bound](Cutting/Degeneration/RegularFamily.lean#L48)
rescales the lifts. There is a single $\delta>0$ for this $x$ such that
at every point the complex family has a tangent vector of Euclidean
length at most one with $d\tau$ equal to $\delta$. This estimate uses
the original ambient coordinates, excluding the redundant graph entries.
It concerns the differential on the complex family where the gradient
will be taken.

For the cut of $T^*\mathbb{CP}^2$ the [two columns](Cutting/Degeneration/PlaneFamily.lean#L20)
give $L(q,v)=(q,q+v,-2q-v)$. The theorem applies to both the
barycentre and the outer chamber above. At the barycentre take
$z_i=\sqrt{2/3}$ and $w_i=0$. The [section through the edge](Cutting/Degeneration/PlaneFamily.lean#L64)
works at $\tau=0$ for every $U,y$ with $(|U|^2+|y|^2)/2=1$,
including $U=0$ and $y=0$ at the two ends.

## The gradient and reversible transport

The local sections above tell us that the parameter is free. Which
lift should we follow to preserve the moments? Use the metric on the
complex family to choose the lift orthogonal to the fibres. The
[main theorem](Cutting/Degeneration/KahlerTransport.lean#L79) constructs
this field and follows it between the full joint levels at one and
zero. There is a [single homeomorphism](Cutting/Degeneration/RegularLocus.lean#L80)
as the regular balance varies. These results are upstairs, before
taking the compact quotient.

### Which metric gives the lift?

Write $\Phi$ for the inverse chart sending $(\tau,u,q,s,y)$ to
$(\tau,z,w,U,y)$ and set $D_b=d\Phi_b$. Recall the
[normalisation in the draft](../AlgebraicCutting/research-log-draft/sections/transport.tex#L43).
On ambient velocities $X,Y$ put

$$
 H(X,Y)=\frac1{2\pi}\sum_{\zeta}\overline{X_\zeta}Y_\zeta,
 \qquad G_0=\operatorname{Re}H,\quad \omega_0=\operatorname{Im}H.
$$

Here $\zeta$ runs through $\tau,z_i,w_i,U_j,y$. In particular $U$
contributes to the metric, whereas the graph coordinates $(q,v)$
contribute no extra terms. The [coordinate calculation](Cutting/Degeneration/TransportFlat.lean#L39)
gives $\omega_0(X,Y)=G_0(iX,Y)$ with
$G_0(X,X)=|X|_{\rm Eucl}^2/(2\pi)$. The product types in Lean use a
different norm for their topology, so we compute the Euclidean pairing
explicitly.

We take the [two pullbacks](Cutting/Degeneration/InducedKahler.lean#L24)

$$
 G_b(u,v)=G_0(D_bu,D_bv),\qquad
 \omega_b(u,v)=\omega_0(D_bu,D_bv).
$$

Differentiating the left inverse gives
[injectivity of $D_b$](Cutting/Degeneration/ChartTangent.lean#L45),
so $G_b$ is positive definite. Since $\Phi$ is holomorphic, $D_b$
commutes with $i$. Thus $G_b$ is Hermitian and
$\omega_b(u,v)=G_b(iu,v)$. The form is
[closed](Cutting/Degeneration/InducedKahler.lean#L66) by the pullback
identity for the exterior derivative of the constant ambient form.
The [Kähler assertions](Cutting/Degeneration/KahlerTransport.lean#L27)
use the ordinary complex structure in this open holomorphic chart.

### The field and its sign

Let $f=\operatorname{Re}\tau$ and $g=\operatorname{Im}\tau$.
The covector $df$ is constant in the chart. To obtain the gradient
$W$, [invert the metric](Cutting/Degeneration/MetricDual.lean#L30)
as a real linear map to the dual. This inverse varies smoothly.
Consequently

$$
 G_b(W,u)=df(u)=\operatorname{Re}u_\tau,\qquad
 \omega_b(W,u)=-G_b(W,iu)=\operatorname{Im}u_\tau=dg(u).
$$

Since $df(1,0)=1$ in the chart, $W$ never vanishes. Putting $u=W$ in the second identity gives
$dg(W)=0$. Let $N=G_b(W,W)>0$. The
[normalised field](Cutting/Degeneration/GradientHamiltonian.lean#L44)
and its [differential identities](Cutting/Degeneration/GradientHamiltonian.lean#L128)
are

$$
 V=-N^{-1}W,\qquad
 df(V)=-1,\qquad dg(V)=0,\qquad
 \iota_V\omega=-N^{-1}dg.
$$

Thus the coefficient $A$ in the draft is $-1/N$ in this convention.
At a fixed regular balance, [compactness gives](Cutting/Degeneration/FamilyField.lean#L80)
a single $m>0$ with $N\ge m$ and $G(V,V)=1/N\le 1/m$ over the
closed segment.

To see why different choices of nonzero entries give the same field,
characterise [tangent velocities](Cutting/Degeneration/FamilyVelocity.lean#L28)
by differentiable curves in the family. They are exactly the image
of $D_b$. There is a [unique such velocity](Cutting/Degeneration/FamilyGradient.lean#L74)
pairing under $G_0$ with every tangent $X$ as $\operatorname{Re}X_\tau$.
This defines the gradient independently of the chart. The resulting
[ambient field](Cutting/Degeneration/FamilyGradient.lean#L88) depends
only on $L$ and the point. We prove its properties on the portion of
the family where every pair has a nonzero entry. This contains all
the regular joint levels, including at $\tau=0$.

### Why the moments are constant

The contraction formula gives $\omega(V,X)=0$ whenever $d\tau(X)=0$.
In particular, the [infinitesimal diagonal rotations](Cutting/Degeneration/VerticalLift.lean#L42)
lift to such vertical vectors even when products vanish. For angular
speeds $(r_i,c-r_i,c,c+e)$ on $(z_i,w_i,U,y)$ in radians, the
[ambient pairing](Cutting/Degeneration/HorizontalMoments.lean#L39)
with the corresponding generator $X$ is

$$
 2\pi\,\omega_0(V,X)=\sum_i r_i\, dB_i(V)+c\,dC(V)+e\,dh(V),
 \qquad h=|y|^2/2 .
$$

Varying the speeds independently gives zero for each derivative.
The [mean value argument](Cutting/Degeneration/HorizontalCurves.lean#L50)
then gives constancy along each trajectory. The finite rotations
preserve $G_0$ and $\tau$. Uniqueness of the metric dual proves
[equivariance of the field](Cutting/Degeneration/FamilyField.lean#L70).

### How the inverse reaches the original fibre

Start at $\tau=s\in[0,1]$ and use elapsed time $t$. The parameter is
$s-t$, so the required time interval is $[s-1,s]$. In particular the
trip from zero back to one takes time $-1$.

1. [Picard–Lindelöf](Cutting/Degeneration/LocalGradientCurve.lean#L25)
   gives a local solution for times of either sign and uniqueness on
   a common interval. This applies through zero because the chart
   domain is open in every parameter direction.
2. For a fixed regular balance, the
   [compact set in chart coordinates](Cutting/Degeneration/GradientTrajectory.lean#L61)
   contains each solution for as long as its parameter belongs to
   $[0,1]$. This follows from the parameter formula and the conservation laws.
3. Compactness gives a [common positive local existence time](Cutting/Degeneration/CompactGradientCurves.lean#L76).
   In the [continuation lemma](Cutting/Degeneration/IntervalContinuation.lean#L34)
   the reachable times form an open set. At a limit of reachable times
   in $[s-1,s]$, restart sufficiently close to the limit to reach it
   within the common lifetime. Uniqueness glues the two solutions.
   Connectedness now gives the entire interval.
4. [Time translation and uniqueness](Cutting/Degeneration/FieldTransport.lean#L33)
   show that the map for time $r-s$ inverts the one for time $s-r$.
   [Continuous dependence](Cutting/Degeneration/GradientDependence.lean#L58)
   propagates along the common time interval, so the result is a
   [homeomorphism](Cutting/Degeneration/TransportHomeomorph.lean#L50).
   The map [commutes with the rotations](Cutting/Degeneration/TransportRotation.lean#L57)
   and preserves the auxiliary moment.

For varying balances the [signs are locally constant](Cutting/Degeneration/VaryingSigns.lean#L44)
away from the walls. Nearby solutions therefore use the very same
chart and differential equation. This proves continuity on the
[union of the regular levels](Cutting/Degeneration/RegularLocus.lean#L62)
without taking a common lower bound as $x$ approaches a wall.

For $T^*\mathbb{CP}^2$, [ProjectivePlane.edge_transport](Cutting/Degeneration/PlaneTransport.lean#L22)
takes each of the central representatives above, with arbitrary phases
and $h+k_2=1$, back to a unique point of the original joint level.
The theorem records both signed times and the equality of auxiliary
moments. It includes both ends of the edge.

## Smooth dependence and preservation of the fibre form

Suppose we move a point of the original level a little before
following it to zero. To compare the two fibre forms we need to
know how its endpoint moves. The
[endpoint theorem](Cutting/Degeneration/RegularSymplectic.lean#L82)
gives a smooth representative of this very map on a neighbourhood
of each starting point. It also gives one for the inverse. We can
[start at zero](Cutting/Degeneration/RegularSymplectic.lean#L89)
or [vary the regular balance](Cutting/Degeneration/RegularSymplectic.lean#L96).

### A common interval for nearby initial points

In a sign chart write $V$ for the vector field and $b$ for the
initial point. We first solve the equation for a short time. We
want to differentiate with respect to $b$ while the path space stays
fixed, so let $u$ range over $[-1,1]$ and put

$$
 B(q)(u)=\int_0^u V(q(v))\,dv.
$$

The [integration operator](Cutting/Degeneration/TimePrimitive.lean#L76)
is bounded and linear for the uniform norm. The other operation,
$q\mapsto V\circ q$, is [smooth](Cutting/Degeneration/SmoothComposition.lean#L109)
on paths whose images stay in the chart. Its derivative takes $w$
to $u\mapsto DV(q(u))w(u)$. Compactness of the path image lets us
control the linearisation error uniformly in $u$.

To solve $q=\operatorname{const}(b)+c B(q)$ for one positive $c$
and **every** nearby $b$, consider the map

$$
 (a,q)\longmapsto (a,q-a^2 B(q)).
$$

Why the square? At $a=0$ the derivative is the identity even in
the $a$ direction. The [inverse function theorem](Cutting/Degeneration/SmallStep.lean#L38)
therefore gives a smooth local inverse near $(0,\operatorname{const}(b))$.
Fix a small $a>0$, take $c=a^2$, and evaluate the inverse at
$(a,\operatorname{const}(y))$ for nearby $y$. Denote its path component
by $Q(y)$. Differentiating the integral equation in the direction $X$
gives

$$
 \bigl[DQ_y(X)\bigr]\!(u)=X+c\int_0^u DV(Q(y)(v))\bigl(\bigl[DQ_y(X)\bigr]\!(v)\bigr)\,dv.
$$

Returning to physical time $t=cu$ gives
[localSmoothODE](Cutting/Degeneration/SmoothInitialData.lean#L57).
For $|t|<c$, $P_t(y)=Q(y)(t/c)$ is smooth in $y$, and
$w(t)=D P_t(y)X$ satisfies

$$
 w'(t)=DV(P_t(y))w(t),\qquad w(0)=X .
$$

The proof works for a smooth autonomous field on an open set of a
real Banach space. In particular, it gives the variational equation
for the derivative of the actual solution map.

### Why the pairing stays constant

Write $p(t)=P_t(y)$ and let $u(t),v(t)$ be two such variations.
Since the parameter component of $V$ is constantly $-1$, each
variation has constant parameter component. In particular a variation
initially tangent to a fibre stays tangent to the moving fibre.

Write $W(b)=D\Phi_b V(b)$ for the ambient velocity. For every
constant vertical chart vector $v$, horizontality gives
$\omega_0(W(b),D\Phi_b v)=0$ throughout the chart. Differentiate
in direction $u$ to get

$$
 \omega_0(DW_b u,D\Phi_b v)
   =-\omega_0(W(b),D^2\Phi_b(u,v)).
$$

Now interchange $u$ and $v$ and subtract. The right sides cancel
by symmetry of the second derivative. On the left the variational
equation gives $(D\Phi_{p(t)}u(t))'=DW_{p(t)}u(t)$, and likewise
for $v$. By skew symmetry the difference is exactly

$$
 \frac{d}{dt}\omega_0(D\Phi_{p(t)}u(t),D\Phi_{p(t)}v(t))=0 .
$$

This [calculation](Cutting/Degeneration/HorizontalVariation.lean#L65)
and [constancy on the interval](Cutting/Degeneration/VariationPairing.lean#L73)
prove the pullback identity for a short step. Uniqueness identifies
the local maps with the prescribed trajectory. The
[composition argument](Cutting/Degeneration/ChartStep.lean#L84)
propagates the identity between any two times on its interval.
Near each time the common interval above allows the comparison in
both directions. No single time bound is needed across the regular locus.

### What the identity says on a level

A [symplectic lift](Cutting/Degeneration/RegularSymplectic.lean#L30)
consists of local representatives $F,G$ of transport and its inverse,
together with their differential identities. The representatives
are defined in ambient coordinates. Their derivatives on family
velocities are [independent of the extension](Cutting/Degeneration/TransportDerivative.lean#L60)
and mutually inverse. For family velocities $X,Y$ with
$d\tau(X)=d\tau(Y)=0$, we have

$$
 \omega_0(DF_a X,DF_a Y)=\omega_0(X,Y).
$$

This holds on the full vertical tangent space, so it also holds
after restriction to a moment level, where the restricted form can
have a kernel. For instance, on the
[outer edge for $T^*\mathbb{CP}^2$](Cutting/Degeneration/PlaneSymplectic.lean#L22)
we can start the reverse map at $q=0$, even at either end of the edge.
The identity includes directions transverse to the edge.

To use the result directly, take any smooth parametrisation $f$ of
part of the level at one and write $c$ for the endpoint map. The
[pullback theorem](Cutting/Degeneration/RegularPullback.lean#L59)
gives smoothness of $c\circ f$ and $(c\circ f)^*\omega_0=f^*\omega_0$,
with both maps read in the ambient coordinates. This works even when
$f$ has a kernel in its differential. There is also a
[version over the regular locus](Cutting/Degeneration/RegularPullback.lean#L65).
These identities give the comparison on smooth lifts needed for reduction.

## Symplectic descent to the regular reductions

The [descent theorem](Cutting/Degeneration/ReducedTransport.lean#L118)
compares the two full orbit spaces at a fixed regular value. Write
$Z_s$ for the joint level at $\tau=s$, $\pi_s:Z_s\to Q_s$ for its
quotient map and $C:Z_1\to Z_0$ for the gradient–Hamiltonian endpoint.
We want the induced map $c_x:Q_1\to Q_0$ to be a diffeomorphism
satisfying $c_x^*\omega_{0,x}=\omega_x$. There are two questions.
Does the smooth structure on each side agree with smooth lifting to
its own level? How can we detect equality of forms after projection?

### The group and the two stages

In the split coordinates, take $c=L(1,0)$ and assume that every
$c_i$ is nonzero. We retain the injectivity hypothesis on $L$ and the
regularity conditions $\ell_i\ne0$ and $d>\mathcal S(x)$. The
[joint orbit relation](Cutting/Degeneration/JointOrbit.lean#L68)
uses a phase $r_i$ for each pair and a common phase $\gamma$,

$$
 (z_i,w_i,U,y)\longmapsto
 (r_i z_i,\gamma r_i^{-1}w_i,\gamma U,\gamma y).
$$

The extra rotation of $y$ alone is a separate symmetry.
Equivariance in both time directions gives a
[homeomorphism of the quotient spaces](Cutting/Degeneration/JointOrbit.lean#L103).
On representatives it satisfies $c_x\pi_1=\pi_0 C$.

At zero the equations force the decoded products to be $(q,0)$.
The map forgetting the pair phases sends a representative to
$(q,y,U)$ on the last circle level. The
[pair section](Cutting/Degeneration/JointSection.lean#L44)
restores the pairs with their prescribed moments. It is smooth also
at $q=0$. Two full representatives [give the same orbit](Cutting/Degeneration/JointProjection.lean#L68)
exactly when their images differ by one diagonal phase. This proves the
[homeomorphism with the two-stage quotient](Cutting/Degeneration/ReductionStages.lean#L30)
and identifies the local lifting conditions.

The [freeness check](Cutting/Degeneration/JointFree.lean#L24)
uses the strict slack inequality. The radial image lies on a sphere of
positive radius, so a stabiliser has $\gamma=1$. In every pair the
chosen coordinate is nonzero, forcing $r_i=1$. Equivariance gives
[freeness at one](Cutting/Degeneration/JointFree.lean#L52) as well.

### Smoothness and sections through prescribed points

Let $P_0$ be the [projective identification](Cutting/Degeneration/JointProjective.lean#L50)
of $Q_0$ obtained from the preceding comparison and the radial map.
Use $P_1=P_0\circ c_x$ on $Q_1$. These choices make the coordinate
expression for transport the identity. To check that the resulting
atlases describe the original quotients, Lean proves for
[zero](Cutting/Degeneration/ReducedTransport.lean#L82) and
[one](Cutting/Degeneration/ReducedTransport.lean#L88) that a map into
$Q_s$ is smooth at a point exactly when it admits a smooth local lift
to $Z_s$. In particular, one can test the source atlas using just the
source level. The proof transports local lifts with $C$ and $C^{-1}$.

An affine section at zero is the last-circle section followed by the
pair section. At one, compose this with reverse transport. Suppose
we want the section to pass through a particular representative $a$.
Its current value over $\pi_s(a)$ belongs to the same orbit as $a$.
Choose [one fixed rotation](Cutting/Degeneration/SectionThrough.lean#L25)
carrying it to $a$ and apply this rotation to the entire section.
In the chart, the projection composed with this section is the
identity. Differentiating gives a right inverse to the projection
differential at $a$, with image in velocities of the level itself.
Lean checks this in ambient coordinates at
[zero](Cutting/Degeneration/SplitProjection.lean#L89) and
[one](Cutting/Degeneration/SplitProjection.lean#L95).

### Why equality upstairs suffices

A family of chart forms [represents the reduced form](Cutting/Degeneration/DetectForm.lean#L27)
if the following identity holds for each smooth parametrisation $f$
of the level by the chart model. In chart $i$, put
$w=\operatorname{chartCoord}_i\circ P_s\circ\pi_s\circ f$. Then

$$
 \omega_{\rm amb}(Df\,u,Df\,v)=\Omega_i(w)(Dw\,u,Dw\,v).
$$

For a chart section $w$ is the identity. Testing on such sections
[proves uniqueness](Cutting/Degeneration/DetectForm.lean#L62) on the
whole atlas. This is the concrete injectivity of pullback needed here.

At zero, differentiating the pair constraints and using the
[last circle calculation](Cutting/Degeneration/CentralPullback.lean#L44)
gives the [full pullback formula](Cutting/Degeneration/JointPullback.lean#L29)
for $(d-\mathcal S(x))\omega_{\mathrm{FS}}$. The formula holds for
parametrisations of any rank. At one, the upstairs calculation gives

$$
 \pi_1^*c_x^*\omega_{0,x}
   = C^*\pi_0^*\omega_{0,x}
   = \omega_{\rm amb}|_{Z_1}
   = \pi_1^*\omega_x .
$$

The [transport lemma](Cutting/Degeneration/DescendForm.lean#L28)
proves this for any choice of representing target form.
[Uniqueness at the source](Cutting/Degeneration/ReducedTransport.lean#L68)
now gives $c_x^*\omega_{0,x}=\omega_x$. In particular the description
of the reduced form on the source is fixed by its own pullback identity.
The chart forms are smooth, closed, nondegenerate and compatible on overlaps.

For $T^*\mathbb{CP}^2$ the projective scale is
[one at the barycentre](Cutting/Degeneration/PlaneReducedTransport.lean#L22)
and [two thirds at the outer value](Cutting/Degeneration/PlaneReducedTransport.lean#L33).
Here the order of the homogeneous coordinates is $(\widehat q,y,U)$.
The [edge computation](Cutting/Degeneration/PlaneQuotientEdge.lean#L43)
identifies both the central orbit and its inverse image with
$[0:y:U]$ when $h+k_2=1$, including both ends of the edge.

## The integrable system on the regular reductions

Where do the extra circles on the original reduction come from?
Write $v=\tau s$ and $U=(1-\tau)s$. At $\tau=1$ rotating $s_j$ with
the pairs fixed generally changes the right side of $zw=L(q,v)$.
At $\tau=0$ we have $v=0$ and $s=U$, so the same rotation preserves
the equations. We first transport to the central reduction, rotate
there and come back. The
[regular reduction theorem](Cutting/Degeneration/RegularIntegrable.lean#L81)
uses exactly the symplectomorphism constructed above. Its
[conjugacy identity](Cutting/Degeneration/RegularIntegrable.lean#L59)
holds at every point of the reduced space.

As in the descent argument, the split linear map $L$ is injective
and every entry of $L(1,0)$ is nonzero. Fix a balance $\ell$ with
$\ell_i\ne 0$ for each $i$ and $r=d-\mathcal S(\ell)>0$.
In the central presentation we use homogeneous coordinates
$[z]=[\widehat q:y:U_2:\cdots:U_n]$. Keep $\widehat q$ fixed and rotate
each of the other entries independently. Write $j$ for one of those
entries. Its [Hamiltonian](Cutting/Degeneration/ProjectiveMoment.lean#L25) is

$$
M_j([z])=r\,\frac{|z_j|^2}{\|z\|^2}.
$$

This is independent of the representative and
[smooth on projective space](Cutting/Degeneration/ProjectiveMoment.lean#L52).
On the sphere $\|z\|^2=2r$ it reduces to $|z_j|^2/2$. Thus the original
reduction has moments $h=|y|^2/2$ and $k_j=|U_j(c(a))|^2/2$ for
$j\ge 2$, where $a$ is a representative at time one. The
[first circle](Cutting/Degeneration/ReducedMoments.lean#L114)
is the original auxiliary circle because transport commutes with it.
[Preservation of the auxiliary moment](Cutting/Degeneration/ReducedMoments.lean#L124)
lets us evaluate $h$ at the starting point.

### The Hamiltonian identity and rank

We use $t\mapsto e^{2\pi i t}$. The
[derivative of the actual rotation](Cutting/Degeneration/PhaseGeometry.lean#L75)
is represented by the vector with $2\pi i z_j$ in slot $j$ and zero
elsewhere. Differentiating $\|z\|^2 M_j=r|z_j|^2$ produces the same
correction for the projective line direction as the
[homogeneous expression for the form](Cutting/Degeneration/ToricHamiltonian.lean#L83).
Passing to any chart gives

$$
\iota_{X_j}(r\omega_{\rm FS})=-dM_j,\qquad
(r\omega_{\rm FS})(X_j,X_k)=0.
$$

The [chart calculation](Cutting/Degeneration/ProjectiveSystem.lean#L36)
works at zero coordinates too. We check
[preservation of the form](Cutting/Degeneration/ProjectiveSystem.lean#L103)
even when the source and target charts differ, and
[smooth dependence on the phases](Cutting/Degeneration/PhaseGeometry.lean#L221)
along smooth parametrisations. The proof uses the same form as the
pullback identity in symplectic descent.

Where all entries are nonzero, divide by $\widehat q$. In that chart
the angular vectors occupy distinct slots and each is nonzero.
[Independence of their contractions](Cutting/Degeneration/ToricDirections.lean#L109)
follows from nondegeneracy. The action is free there, hence effective.
The locus is [dense](Cutting/Degeneration/ToricDirections.lean#L47)
and is exactly the [inverse image of the strict inequalities](Cutting/Degeneration/ToricDirections.lean#L166).
The [toric system theorem](Cutting/Degeneration/ProjectiveSystem.lean#L219)
collects these properties for a projective presentation.

### Faces and the common map

The [exact image](Cutting/Degeneration/RegularIntegrable.lean#L37) is

$$
h\ge 0,\qquad k_j\ge 0,\qquad h+\sum_{j=2}^n k_j\le r.
$$

To realise a point, take the nonnegative square roots of twice the
listed moments and give $\widehat q$ the square root of twice the
remainder. Conversely, two normalised representatives over the same
point have equal moduli in every slot. An overall phase matches the
axis entries, and the independent rotations match all remaining
entries. For two zero entries any phase works. This proves that
[each fibre is one orbit](Cutting/Degeneration/ToricDirections.lean#L285)
even on a face. At the barycentre in the $T^*\mathbb{CP}^2$ example
the [edge formula](Cutting/Degeneration/PlaneToricEdge.lean#L22)
gives $(h,k_2)=(|y|^2/2,|U|^2/2)$ for $[0:y:U]$, including the two
vertices.

The maps at different balances fit together. Before quotienting,
[one continuous map](Cutting/Degeneration/CommonMoments.lean#L39)
records the balance of the starting point and the moments at the
endpoint. It is smooth along smooth parametrisations, including those
with varying balance. Uniqueness of transport identifies its
[restriction](Cutting/Degeneration/CommonMoments.lean#L76) at each
regular balance with the moment map just constructed on joint orbits.
The [range](Cutting/Degeneration/CommonMoments.lean#L84) is the union
of these closed simplices over **regular** balances in the split model.

### Comparison with the weights of Theorem 2.1

For integral cut data we can make the comparison without choosing an
inverse to the affine evaluation map. Take pairs $(x,a)$ with $a$ a
regular point upstairs and $\operatorname{balance}(a)=Ux+\lambda$.
Keep $x$ and list the transported moments in the order $h,k_2,\ldots,k_n$.
This [continuous map](Cutting/Degeneration/RegularPolytope.lean#L35)
has [image](Cutting/Degeneration/RegularPolytope.lean#L54)

$$
\{(x,m)\in P_d \mid \mathcal S(x)<d,\ \ell_i(x)\ne 0\text{ for all }i\}.
$$

Here $P_d$ is the very same [cut polytope](Cutting/Degeneration/PolytopeDilation.lean#L122)
used to index the characters. In particular, in positive degree $m$
of the $N$-th Veronese, a character with regular rescaled residual
coordinate [occurs if and only if](Cutting/Degeneration/RegularPolytope.lean#L86)
its rescaling by $1/(mN)$ lies in this moment image.

## Continuous extension at singular residual values

What can keep an entire family of trajectories from wandering as
$t$ approaches zero? A bound on how much further any one of them
can travel suffices. The [extension theorem](Cutting/Degeneration/SingularLimit.lean#L63)
takes a jointly continuous solution for $0<t\le 1$ and supplies the
limit at zero. Its hypotheses allow the residual value to vary
through walls. For the split equations we can prove the requisite
gradient estimate directly, with exponent $1/2$.

### The remaining length

Write $t$ for the remaining real base parameter. If $V$ is the
elapsed-time field, the path $p(t)$ satisfies $p'(t)=-V(p(t))$.
In the period-one metric $G_0$ the norm of $V$ is the reciprocal of
the gradient norm. Suppose on $0<t\le\delta$ that
$\|\nabla f\|\ge a t^\gamma$, with $a>0$ and $0<\gamma<1$.
Write

$$
B(t)=\frac{t^{1-\gamma}}{a(1-\gamma)}.
$$

The derivative of $B$ is $1/(a t^\gamma)$ at positive times and
$B(0)=0$. Lean proves [integrability at zero and the integral formula](Cutting/Degeneration/RemainingLength.lean#L26).
For $0<s\le t\le\delta$ we obtain

$$
\|p(t)-p(s)\|_{G_0}\le B(t)-B(s),\qquad
\int_0^t\|p'(u)\|_{G_0}\,du\le B(t).
$$

For the [integral of the actual speed](Cutting/Degeneration/FlatTravel.lean#L56),
measurability follows from measurability of the derivative. Values
assigned at zero have no effect on the integral. For the
[chord estimate](Cutting/Degeneration/FlatChords.lean#L80), project onto
the direction of the chord using $G_0$ and apply scalar derivative
comparison. This argument also bounds the
[supremum of the partition sums](Cutting/Degeneration/FlatChords.lean#L102)
by $B(t)$ on the extended path, including partitions starting at zero.

The ambient product space in Lean carries the maximum norm. We use
$\|v\|_{\max}\le\sqrt{2\pi}\,\|v\|_{G_0}$ for convergence in that
complete space. The factor $\sqrt{2\pi}$ comes from the
[metric normalisation](Cutting/Degeneration/FlatSpeed.lean#L65).
It does not enter the length bound in $G_0$.

If gradient inequalities are given locally along a compact central
level, [compactness](Cutting/Degeneration/UniformGradient.lean#L39)
produces one rate and one positive cutoff. On $0<t\le1$ we take the
smallest coefficient and the largest exponent. Away from the zero
fibre we can shorten the interval. The following argument gives a
uniform bound directly in our coordinates.

### Why the split equations give a square-root bound

Fix $L$ and $d$. Assume $L$ is injective and $c_i=L_i(1,0)\ne0$
for every $i$. Put $v=ts$ and $U=(1-t)s$. At $0<t\le1/2$ the cut
equation bounds each $|U_j|$ by $\sqrt{2d}$ and hence bounds $s$.
Writing $b=L(0,s)$, the pair equations are

$$
z_iw_i=c_i q+t b_i.
$$

We want a velocity $W$ **in the total family** with $d\tau(W)=\sqrt t$
and uniformly bounded $G_0$-norm. We use the cut equation to control
the point at which we test the gradient. The test curve itself can
leave that moment level. Hold $s$ and $y$ fixed, set $\dot t=\sqrt t$
and let $u=\dot q$. We need

$$
\dot z_iw_i+z_i\dot w_i=c_i u+\sqrt t\, b_i.
$$

The [pair estimate](Cutting/Degeneration/ScaledPairs.lean#L60) has
two cases.

1. If every pair has an entry of modulus at least $\sqrt t$, take
   $u=0$. Keep a larger entry fixed and divide $\sqrt t\,b_i$ by it
   to obtain the velocity of the other entry. This costs at most $|b_i|$.
2. Otherwise both entries of some pair $k$ have modulus below
   $\sqrt t$. Then $|z_kw_k|\le t$, so
   $|q|\le |c_k|^{-1}(1+|b_k|)t$. It follows that every product
   $z_iw_i$ is $O(t)$, uniformly. Set $u=q/\sqrt t$. The required
   right side is now $z_iw_i/\sqrt t$. Vary a smaller entry at its
   own value divided by $\sqrt t$, keeping the other fixed. The
   smaller modulus is at most $\sqrt{|z_iw_i|}$, which gives the
   uniform bound. If both entries vanish take both velocities zero.

In either case $\dot z_i\dot w_i=0$. Consequently affine variation
of the entries gives an [actual curve in the family](Cutting/Degeneration/ScaledVelocity.lean#L23).
There is no quadratic term to correct. Also $\dot U=-\sqrt t\,s$ is
bounded. This proves the [bounded lift](Cutting/Degeneration/BoundedLift.lean#L66).

There is a subtle point at a simultaneous zero. The sign chart used
to construct the regular flow need not exist there. At $t\ne0$ we
take the metric dual of $d\operatorname{Re}\tau$ on the subspace of
linearised velocities that keep all simultaneous zeros fixed. We
[realise those velocities by curves](Cutting/Degeneration/PositiveVelocity.lean#L78).
For any actual curve velocity, discarding its entries at zero pairs
leaves the linearised equations intact and preserves its pairing with
that metric dual. Thus the [gradient identity](Cutting/Degeneration/PositiveGradient.lean#L76)
holds against every actual curve velocity. This is a pointwise
argument and makes no assertion of smooth dependence across strata.

Apply Cauchy–Schwarz to the test velocity. For a constant $C$ depending
only on the split data and the cut level,

$$
\sqrt t=G_0(\nabla f,W)\le C\|\nabla f\|_{G_0}.
$$

This proves the [uniform gradient inequality](Cutting/Degeneration/PositiveFlow.lean#L34).
With $a=1/C$ the remaining length is at most $2\sqrt t/a$.
In particular the constant stays valid as a regular balance approaches
a wall. We never divided by a residual balance.

### A single continuous limit

For each starting point $x$ the [Cauchy estimate](Cutting/Degeneration/ContinuousLimit.lean#L46)
gives a unique endpoint. To prove joint continuity, replace the time
variable $t$ by $\max(s,t)$ for a fixed $s>0$. These maps are continuous
on the **closed** cylinder. Their error in the product norm is at
most $\sqrt{2\pi}\,B(s)$, uniformly in $t$ and $x$. Thus the
[uniform limit](Cutting/Degeneration/ContinuousLimit.lean#L90)
is continuous even if both time and the starting point vary.

The [positive-time conservation laws](Cutting/Degeneration/PositiveMoments.lean#L87)
follow from the gradient equation. Closedness of the joint equations
then puts the endpoint in the central level over the same balance and
preserves $h$. On regular levels [ODE uniqueness](Cutting/Degeneration/RegularAgreement.lean#L50)
identifies the limit with the previous endpoint. The previously
constructed regular paths now have a
[uniform estimate over all regular balances](Cutting/Degeneration/RegularTail.lean#L87)
and [joint continuity on the closed interval](Cutting/Degeneration/RegularPathContinuity.lean#L39).

### Which singular levels are covered

At the outer boundary $\mathcal S(\ell)=d$, equality in the slack
inequality [forces](Cutting/Degeneration/BoundaryFlow.lean#L29)
$U=y=0$ and $z_iw_i=0$ for all $i$. The family contains the entire
parameter line through each such point. The gradient there is
$(2\pi,0)$, so transport changes only the parameter. Lean constructs
this solution and proves that [any solution from the same point](Cutting/Degeneration/BoundaryLimit.lean#L53)
agrees with it. The resulting [map on the outer boundary quotient](Cutting/Degeneration/CutExtension.lean#L78)
is continuous and onto, with no assumption of a positive-time flow.

For general balances let $A$ be the prescribed set of balance vectors
and $K$ a subgroup of the pair torus. The [positive-time data](Cutting/Degeneration/CutEndpoint.lean#L29)
give a continuous map of full cut levels. If the maps for $t>0$ respect
$K$ and the cutting circle, [descent](Cutting/Degeneration/CutExtension.lean#L34)
gives a continuous quotient endpoint and a continuous composition
with the [central moment map](Cutting/Degeneration/CutMoments.lean#L21).
No condition on stabilisers enters this topological descent.

When the admissible balances satisfying $\mathcal S\le d$ form a
compact set, the [source is compact](Cutting/Degeneration/CutCompact.lean#L91).
Every central point over a regular balance or the outer boundary
[has a preimage](Cutting/Degeneration/CutEndpoint.lean#L88).
Density of these points in the central level would therefore suffice
for surjectivity. An [alternative criterion](Cutting/Degeneration/CutEndpoint.lean#L115)
asks whether one can approach each central point at arbitrarily
small positive times, allowing the initial point to vary.

## Transport through interior walls

At a wall we can have $z_i=w_i=0$. A chart obtained by dividing by
one of these entries then loses the point. The product equation itself
explains what we need. Keep the graph variable $b=(q,v)$ and write

$$
  \Phi(p,b)=\big((z_iw_i)_i-Lb,\ v-\tau(v+U)\big).
$$

At a zero pair the differential of the first component is just
$-L_i\dot b$. At all such pairs we must therefore be able to prescribe
these numbers simultaneously. The [row condition](Cutting/Degeneration/WallRank.lean)
asks for this on the indices where $\ell_i=0$. Those include every
possible zero pair. Conversely, the core point at a given balance
has a zero pair on every one of these indices. This makes the condition
[necessary already at one](Cutting/Degeneration/WallCriterion.lean).
Equivalently, if $\ker\pi=\operatorname{im} L$ and $\pi$ is onto,
we can [test the original equation](Cutting/Degeneration/WallProductRank.lean#L84)
$\pi(zw)=0$ on the part retained by the cut.

For $\tau\ne0$ we can solve the remaining product equations using
one nonzero entry of each pair. The coefficient of $\dot U$ in the
last equation is $-\tau$, so it absorbs any remaining error even
when we prescribe $\dot\tau$ in advance. This gives a submersion
through every positive fibre, including the walls.

### One vector field across changes of chart

The metric on the graph ignores the extra variable $b$. Its restriction
to $\ker D\Phi$ is positive definite because a tangent with zero
ambient projection has $L\dot b=0$. To make smoothness visible, solve
for the gradient $g$ and a multiplier $\xi$ at the same time. With
$D=D\Phi$ and $G$ the pulled back metric the equations are

$$
   G(g,\cdot)+\xi\circ D=d\operatorname{Re}\tau,\qquad Dg=0.
$$

The homogeneous problem forces $g=0$ by testing against $g$, then
$\xi=0$ by surjectivity. The [inverse of this linear system](Cutting/Degeneration/ConstrainedDual.lean)
varies smoothly. Its size is independent of which pairs vanish.
A [submersion chart](Cutting/Degeneration/KernelCurve.lean) realises
every vector in the kernel by a curve. Comparing against those curves
[identifies the projected gradient](Cutting/Degeneration/WallGradient.lean)
with the one used for the length estimate.

For the ODE we use a linear left inverse $R$ of $L$ and attach
$b=R(zw)$. Along a graph tangent differentiating this formula recovers
$\dot b$ exactly. Consequently the [ambient field](Cutting/Degeneration/WallField.lean)
annihilates the defining equations throughout its open domain.
A solution starting in the family stays there. We can now use the
[conservation laws](Cutting/Degeneration/WallMotion.lean) to keep the
balance and the cutting moment fixed.

Write $u=1-\tau$ for elapsed time. On each strip $0\le u\le T<1$ the
admissible set is compact and contained in the smooth domain. Compact
continuation gives existence, and a common Lipschitz bound on the
strip gives uniqueness and joint continuity. The [solutions agree on
overlaps](Cutting/Degeneration/WallGluing.lean), giving
[one flow](Cutting/Degeneration/WallTransport.lean#L36) on all of
$0<\tau\le1$. Reversing the field on a strip proves that the map
from time one to [any positive fibre](Cutting/Degeneration/WallInverse.lean#L87)
is a homeomorphism. The rotations preserve the metric and parameter.
Uniqueness gives equivariance, which survives the limit at zero.

## Surjectivity at fixed balance

Here we can do more than approximate a dense set of central points.
Take any central representative $(z,w,U,y)$ with product vector
$L(q,0)$. To approach it without moving its balance, set the new
product vector equal to $L(q,sU)$ for small $s>0$.

For one pair, the difference of the two moments and the complex
product $P$ determine both moduli. The smaller calculation behind the
[continuous lift](Cutting/Degeneration/BalancedPair.lean) is

$$
   |z|^2=\sqrt{\ell^2+|P|^2}+\ell,\qquad
   |w|^2=\sqrt{\ell^2+|P|^2}-\ell .
$$

Keep the phase of a nonzero entry and recover the other by division.
At a double zero both moduli tend to zero, so the phase ambiguity does
not obstruct continuity. Choose the lifts through the prescribed
pairs, and keep $y$ fixed.

Write $a(s)=\sum_i |w_i(s)|^2/2+|y|^2/2$ and $D=\sum_j|U_j|^2/2$.
If $D>0$, restore the cutting equation by using $U(s)=r(s)U$, where

$$
  r(s)=\sqrt{\frac{d-a(s)}{D}},\qquad
  \tau(s)=\frac{s}{s+r(s)} .
$$

Indeed $r(0)=1$, and the formula for $\tau$ is exactly what solves
$(1-\tau)sU=\tau r(s)U$. If $D=0$ we can take $r=1$. Thus the
[approximating arc](Cutting/Degeneration/CentralApproximation.lean#L96)
exists even over an interior wall.

Reverse the positive-time flow from each point of this arc. The
starting points may vary. The uniform remaining-length bound implies
that their endpoints approach the chosen central point. Even the
source at this single balance is compact, so its endpoint image is
closed. This proves [surjectivity at zero](Cutting/Degeneration/CutSurjection.lean)
without using density of regular balances. The resulting
[quotient map](Cutting/Degeneration/CutTransport.lean#L44) preserves
the residual and auxiliary moments and agrees on each regular level
with the earlier symplectic transport. Its
[full moment image](Cutting/Degeneration/CutPolytopeImage.lean) is
$P_d$, including all walls and faces.

## The dense open Hamiltonian system

Density plays a different role here. We want a single open subset
where the residual coordinates and the remaining moment coordinates
can all vary independently.

At time one, move the balance from $\ell$ towards a regular balance
$r$ and replace $zw$ by $(1-s)zw$. The formula for $|w|^2$ above and
the triangle inequality give

$$
   \sum_i |w_i(s)|^2/2\ \le\
   (1-s)\sum_i |w_i|^2/2+s\mathcal S(r)<d
   \qquad (0<s\le1).
$$

Fill the remaining budget with $y(s)$, retaining its phase whenever
it was nonzero. The [resulting path](Cutting/Degeneration/RegularCutDensity.lean#L70)
proves density of regular levels. Over those levels the endpoint is
a [homeomorphism on the quotient](Cutting/Degeneration/RegularCutHomeo.lean).
On the central side, require $q,y$ and every $U_j$ to be nonzero.
The projective charts give [density at each regular balance](Cutting/Degeneration/CentralInterior.lean).
Pulling this locus back gives the [dense open source set](Cutting/Degeneration/DenseTransport.lean#L52).

The [effective action](Cutting/Degeneration/EffectivePhases.lean) rotates
the pairs inversely and rotates $y,U_j$ independently. A stabiliser
on this locus must fix the products, which forces the cutting phase
to be one. The remaining ambiguity in the pair phases is exactly $K$.
An [integral lift](Cutting/Degeneration/ResidualPhases.lean) of the
coordinate circles identifies the residual factor with a product of
circles. Conjugation by transport now gives the
[free action on the source](Cutting/Degeneration/SourceTorus.lean).

Two checks ensure that the result applies across residual levels.

* **Independence.** First prescribe the differentials of the balances
  and all the retained moments. Correct the total cutting moment by
  varying the products radially while fixing $y,U$. This works because
  $\sum_i |z_iw_i|^2/(|z_i|^2+|w_i|^2)>0$ here. The resulting
  [submersion](Cutting/Degeneration/InteriorSubmersion.lean) gives a
  [smooth local right inverse](Cutting/Degeneration/InteriorSourceSection.lean#L81)
  of the entire moment map through every source representative.
* **Hamiltonians.** For a smooth family of representatives $p$,
  generator $X$ and corresponding moment component $M$, the
  [contraction formula](Cutting/Degeneration/MomentGenerators.lean) is
  $\omega(dp(v),X)=d(M\circ p)(v)$. The test vector can change the
  residual balance. The [period-one generators](Cutting/Degeneration/SourceContraction.lean)
  have zero pairwise symplectic pairing. The proof transports both
  identities from the central rotations and checks that the same
  rotations [represent the quotient action](Cutting/Degeneration/SourceRepresentatives.lean).

The [fields of the result](Cutting/Degeneration/DenseHamiltonian.lean#L46)
record precisely which smoothness, contraction, independence and
action statements have been checked.

## From the compact level to the GIT quotient

The transport was constructed on a compact quotient. To put it on
the varieties in Theorem 2.1 we must reconcile the two coordinate
systems and show that evaluation of sections identifies exactly the
right orbits. The comparison
[theorem31_git](Cutting/Degeneration/Theorem31GIT.lean)
uses a nonempty bounded base region, lattice generation, an injective
complex axis map and nonzero axis coefficients. It works for **every
real parameter** $t$, including $0$ and $1$, with no smoothness or
simplicity hypothesis. The parameter $t$ is the parameter of the
degeneration. The integral cutting degree $d$ is held fixed.

### Which coordinates do we evaluate?

For $L$ in the transport theorem, put $c_i=L(1,0)_i$ and
$A_{ij}=L(0,e_j)_i/c_i$. Lean constructs this
[matrix and a linear left inverse](Cutting/Degeneration/FrameExists.lean)
$R$ of $L$. Write $R(zw)=(q,v)$. The graph equation
$(1-t)v=tU$ gives
\[
s=v+U,\qquad v=ts,\qquad U=(1-t)s .
\]
Thus the [frame](Cutting/Degeneration/CutFrame.lean) evaluates the
pair algebra at
\[
(z_i,w_i/c_i),\qquad (q,y,s),\qquad
z_i(w_i/c_i)=q+t\sum_j A_{ij}s_j.
\]
At $t=1$ we recover $s$ from $v$ even though $U=0$. At zero we
recover $s$ from $U$. The [inverse construction](Cutting/Degeneration/FrameOnto.lean)
recovers the original coordinates of every tagged character.
The moment equation always uses the original $w$ and $U$.

One [integral projection](Cutting/Degeneration/CutProjection.lean)
keeps track of the three uses of the same weights. Its integer
kernel is the image of the residual character lattice. Its real
kernel translated by $\lambda$ is the set of admissible affine
balances. Its circle image is the kernel of the phase map.
[Adding the cutting row](Cutting/Degeneration/CutWeights.lean)
recovers precisely the two moment equations. On exponents the
[same rows](Cutting/Degeneration/CutNeutral.lean) impose the label
condition and the degree equation for the ray algebra of Theorem 2.1.

### Why every projective point has a representative

Adjoin a tag $b$ with the opposite character. A section of degree $m$
is evaluated with the factor $b^m$. Set $b=1$ on the moment level.
There the moment equations give a nonnegative real relation among
the weights with tag coefficient one. A
[relation with integer coefficients](Cutting/Degeneration/MomentSupport.lean)
exists with the same support. The associated monomial is nonzero
and its tag exponent is positive. Each such metric monomial is
[a scalar times a section](Cutting/Degeneration/MetricSections.lean).
This proves [semistability](Cutting/Degeneration/CutCharacter.lean)
on the entire level. The scalar may contain powers of $1-t$.
We never divide by it.

Conversely, lift a [closed homogeneous prime](Cutting/Degeneration/ConePointOnto.lean)
to an evaluation $f$ of the graded cone with some positive-degree
section nonzero. The [Reynolds projection](Cutting/Degeneration/RayReynolds.lean)
splits the inclusion of the ray algebra as a module map. Consequently
the ideal generated by the kernel of $f$ upstairs is proper.
A [character extension](Cutting/Degeneration/RayCharacterLift.lean)
and the coordinate calculation above provide a first representative.

Now keep the values of **all** homogeneous sections fixed. This gives
a closed set invariant under the positive real actions. A
[nonvanishing raw term](Cutting/Degeneration/RawSupport.lean) supplies
a metric monomial with positive tag exponent that is nonzero throughout
this set. To see the point of this step, if a slot of positive weight
is needed, one of the products $z_iw_i$, the coordinates $U_j$ or $y$
must be nonzero. Otherwise the decoder makes all algebraic slots zero.
Use a nonzero one to supply the required weight.

On this closed set minimise
\[
\log|b|+\frac14\sum_{\zeta\in(z,w,U,y)}|\zeta|^2 .
\]
The fixed monomial controls the negative logarithm as $b$ approaches
zero. The [sublevel bounds](Cutting/Degeneration/MomentCost.lean)
give a minimum. Differentiating along each real scaling gives the
[moment equations](Cutting/Degeneration/BalancedMinimum.lean), since
the derivative of the logarithm contributes the weight of the tag.
This yields a [balanced lift](Cutting/Degeneration/BalancedLift.lean).
Returning the tag to one leaves the projective point unchanged.

### Why there is only one compact orbit

Equality of projective points means agreement on the vanishing of
homogeneous sections. The [scaling lemma](Cutting/Degeneration/ConePointScale.lean)
converts this into agreement of values after multiplying one tag
by a single nonzero scalar. It allows gaps in the grading. We now
have equality of all neutral metric monomials. A monomial
supported on every nonzero coordinate at one point cannot vanish at
the other. Applying this both ways gives a common support.

Here is the [modulus calculation](Cutting/Degeneration/ModulusSeparation.lean).
On this support write $\delta_i=\log|x_i|-\log|x'_i|$. Equality
of monomials gives $\sum n_i\delta_i=0$ for every nonnegative
integral relation there. Why can we use the moment equations, whose
coefficients are real? The [approximation lemma](Cutting/Degeneration/IntegralSupport.lean)
approximates the identity on $\mathbb R$ by $\mathbb Q$-linear
maps into $\mathbb Q$. This preserves integral equations exactly
and eventually preserves positivity on the finite support. Clear
denominators, apply the integral test, and pass to the limit.
Thus the moment coefficients for both points pair to zero with
$\delta$. Subtracting cancels the tag coefficient and gives
\[
\sum_{i\ \mathrm{ordinary},\ x_i\ne0}
\frac{|x_i|^2-|x'_i|^2}{2}\bigl(\log|x_i|-\log|x'_i|\bigr)=0 .
\]
Each summand is nonnegative and vanishes exactly when the moduli
agree. One of the original pairings then gives equality of the tag
moduli as well.

On the common support, add a large multiple of a positive relation
to any signed relation. The result has nonnegative entries, so
the monomial test applies. Cancelling the added relation shows that
the phase ratios satisfy every signed relation on the support.
[Extension of the character](Cutting/Degeneration/PhaseExtension.lean)
gives the required circle parameters. This proves
[orbit separation](Cutting/Degeneration/CutPoint.lean), including
points with zero coordinates.

### Topology and the relative fibre

The [complex topology](Cutting/Degeneration/AnalyticProj.lean) on
closed Proj points is generated by tests $b\ne0$, $a/b\in V$ for
homogeneous $a,b$ of equal degree and $V\subset\mathbb C$ open.
To [separate two points](Cutting/Degeneration/AnalyticProjHausdorff.lean),
choose a positive-degree section that vanishes at the first point
and is nonzero at the second, and another with the roles reversed.
Raise them to equal degree and divide one by their sum. The resulting
ratio takes values zero and one. Evaluation is continuous in these
charts, so the [compact quotient](Cutting/Degeneration/CutAnalytic.lean)
maps homeomorphically onto the complex Proj points.

On the [semistable locus](Cutting/Degeneration/CutGIT.lean) the tag
is one and some positive-degree evaluation is nonzero. Its GIT
equivalence relation is equality of homogeneous vanishing tests.
The map from this locus to complex Proj is a quotient map because
its restriction to the moment level already is one. Thus it gives
the same topology as the compact quotient.

The [orbit-closure criterion](Cutting/Degeneration/GITClosure.lean)
also gives the geometric meaning of this equivalence. Restrict the
minimisation to representatives whose physical coordinates lie in
the closure of a given complex orbit. This extra condition is closed
and invariant, so the same minimum argument works. In the other
direction [continuity on the semistable locus](Cutting/Degeneration/ComplexOrbit.lean)
shows that the Proj image is constant at every semistable point of
that closure. It follows that the closure meets the moment level in
one compact orbit. Two semistable points give the same Proj point
exactly when their closures share a **semistable** point. Merely
meeting at an unstable point would not suffice. These closures
are taken in the ordinary topology of the affine coordinates.

The comparison object [FibreComparison](Cutting/Degeneration/Theorem31GIT.lean)
has the following maps.

| Map | Target |
| --- | --- |
| `git` | The topological quotient of the semistable locus |
| `proj` | The closed points of the specialised Proj with the ratio-chart topology |
| `fibre` | [Sections over $\operatorname{Spec}\mathbb C$ of the scheme fibre](Cutting/Degeneration/ClosedProjFibre.lean) |
| `total` | [Complex points of the total scheme over $t$](Cutting/Degeneration/FamilyPoint.lean) |
| `toric` | At zero, [complex points of the Proj of the label cone](Cutting/Degeneration/CentralToricPoints.lean) |

The first two maps are homeomorphisms. The last three are equivalences
of types of points, using the pullback and central isomorphisms of
Theorem 2.1. Finally [theorem31_proj](Cutting/Degeneration/Theorem31Proj.lean)
takes the actual endpoint from the arrangement theorem to a continuous
surjection on complex Proj points. Evaluating after transport and
transporting after evaluation agree on every representative. The
induced map of scheme-valued points commutes with the same comparison.
The continuous moment map still has image $P_d$.

## Symplectic comparison on the regular locus

A point of Proj records which homogeneous sections vanish and the
values of their ratios. To differentiate a curve of such points
we first need to know whether it has smooth representatives on the
moment level. Even then, differentiating two choices of representatives
may give different vectors. Why should the form evaluated on those
vectors be the same?

[Theorem 3.1 on Proj](Cutting/Degeneration/Theorem31Symplectic.lean)
answers both questions for the comparison used by
[theorem31_proj](Cutting/Degeneration/Theorem31Proj.lean).
The regular locus consists of the points over balances $\ell$ with
$\ell_i\ne 0$ for every $i$ and $\mathcal S(\ell)<d$.
The assertions about an individual fibre hold for every real $t$,
including zero. The endpoint map goes from $t=1$ to $t=0$.

### Three ways to test smoothness

Take a map from a real normed space into the quotient and fix a
point of its domain. We call the map a plot. We can test smoothness
near the chosen point using any of the following descriptions.

| Space | Smoothness test at the point |
| --- | --- |
| Compact quotient | A local lift to the moment level is smooth in the ambient coordinates. |
| GIT quotient | A local lift to the semistable affine variety is smooth in the physical coordinates. |
| Complex Proj points | For each homogeneous pair $a,b$ of the same degree with $b$ nonzero at the point, $b$ stays nonzero locally and $a/b$ is smooth at the chosen point. |

The [ratio test](Cutting/Degeneration/ProjSmooth.lean) allows an
arbitrary choice of cone representatives. If a change of representative
multiplies both evaluations by $c^m$, that factor cancels. Evaluation
of [homogeneous sections](Cutting/Degeneration/SmoothEvaluation.lean)
on smooth affine representatives is smooth. Every moment-level
representative gives a semistable one with tag one. It remains to
go from smooth ratios back to the moment level.

Fix a moment-level representative $p$ above the starting point.
Choose a moment-level representative $q$ of each nearby point, with
no continuity requirement. Use tag one for each. Since
$\ell_i\ne 0$, at least one of $z_i,w_i$ is nonzero at $p$. Strict
slack means that some transverse coordinate, the auxiliary coordinate
$y$, or a product $z_iw_i$ is nonzero there. Each of these has cutting
weight one and is invariant under the compact kernel of the residual
torus map. For example, if only $w_i$ is available in a particular
pair, divide the chosen weight-one monomial by $w_i$ to obtain the
weight of $z_i$. The [integral splitting](Cutting/Degeneration/ProjectionSquare.lean)
and [these characters](Cutting/Degeneration/RegularDual.lean)
give a Laurent monomial of the required weight for every coordinate.

Write $a_{il}$ for the exponents of the **inverse** character used to
correct coordinate $i$. They vanish off the support of $p$. The
[adjusted coordinates](Cutting/Degeneration/ActiveDual.lean) are

$$
\widehat q_i=q_i\prod_{l:p_l\ne 0}(q_l/p_l)^{a_{il}}.
$$

This fixes $p$ and preserves every neutral monomial, including its
tag factor. To see why each ordinary $\widehat q_i$ is smooth, take
a neutral monomial $q^v$ supported on exactly the nonzero coordinates
of $p$, as supplied by the [support lemma](Cutting/Degeneration/MomentSupport.lean).
For large $N$ we can write

$$
\widehat q_i=C_i\,\frac{q^{Nv+a_i+e_i}}{q^{Nv}}.
$$

Both exponents are nonnegative. Both monomials are neutral and have
the same tag degree. The denominator is nonzero at $p$, so it stays
nonzero locally by the ratio test. The [proof](Cutting/Degeneration/ActiveRatio.lean)
also works when $p_i=0$. That is why a face of the reduced simplex
does not require a separate interior approximation.

We still have to impose the real moment equations. Use independent
rows of the ordinary weight matrix, and let $w_i$ be its columns.
A positive rescaling by $s$ multiplies coordinate $i$ by
$\exp\langle w_i,s\rangle$. The derivative of the moment map in
these directions at $p$ has quadratic form

$$
\sum_i |p_i|^2 \langle w_i,s\rangle^2.
$$

The characters above show that if this vanishes then $s$ acts
trivially on all ordinary coordinates. Row independence forces $s=0$.
The [implicit function argument](Cutting/Degeneration/LocalRebalance.lean)
therefore gives a smooth rescaling, and the
[remaining moment equations](Cutting/Degeneration/RebalanceRows.lean)
follow by linear dependence. We can reset the tag to one when solving
these equations because its contribution is constant. Restoring its
nonzero value preserves the neutral monomial comparison. Finally,
[phase separation](Cutting/Degeneration/SmoothGauge.lean) places the
result in the original compact orbit. The resulting
[smooth lift](Cutting/Degeneration/PlotComparison.lean) passes through
the prescribed representative $p$.

### Why the form descends

For a smooth plot $a$ and a local lift $p$ to the moment level, set

$$
\omega_a(x)(u,v)=
\omega_{\rm flat}\bigl(Dp_x u,Dp_x v\bigr).
$$

Suppose $q$ is another lift. Using the nonzero coordinates just
described, we can [recover the variable phases](Cutting/Degeneration/CutGauge.lean)
locally. At $x$ the derivative of $q$ consists of the rotated derivative
of $p$ plus an infinitesimal group action. The latter has angular
velocities $(r,c-r,c,c)$ on $(z,w,U,y)$, with $Wr=0$. Here $W$ is the matrix of normals in the
arrangement theorem, with one column for each pair.
For a tangent vector $X$, pairing with this action gives

$$
\frac{\langle r,D\operatorname{balance}(X)\rangle+
c\,D\operatorname{amount}(X)}{2\pi}.
$$

The amount is fixed. The balance can vary, but its derivative lies
in the image of the transpose of $W$. Both terms therefore vanish.
This [vertical pairing](Cutting/Degeneration/CutVertical.lean)
and invariance under constant rotations give
[$p^*\omega_{\rm flat}=q^*\omega_{\rm flat}$](Cutting/Degeneration/CutPullback.lean).

[RegularComparisonAt](Cutting/Degeneration/RegularComparison.lean)
identifies the three tests for smoothness and the three pullbacks
as germs along any smooth lift. The form on Proj is defined with
the evaluation map from the moment level. The GIT form uses the
map to the semistable quotient. Both are the reduced form, with the
normalisation of the ambient form retained. The proof of
[closedness](Cutting/Degeneration/QuotientForm.lean) uses the equality
on a neighbourhood, so it also controls derivatives of the form.
[Reparametrisation](Cutting/Degeneration/FormComposition.lean)
obeys the usual pullback rule.

### Testing nondegeneracy

A single arbitrary plot might be constant. We need a plot through
$p$ whose derivative sees every tangent direction on the level.
In the [graph equations](Cutting/Degeneration/JointRank.lean)
we allow the balance to vary in the image of the residual linear
map while holding the parameter, cutting moment and defining
equations fixed. Surjectivity of the full differential gives
[local normal coordinates](Cutting/Degeneration/LinearPlot.lean).
Restrict them to these allowed variations. The resulting
[plot](Cutting/Degeneration/GraphPlane.lean) has derivative equal to
projection from the graph to the physical coordinates. The
[linear moment equations](Cutting/Degeneration/CutBalanceRange.lean)
show that every tangent vector orthogonal to the group directions
for the symplectic form occurs this way.

Let $v$ lie in the kernel on that tangent space. Write $v=b+u$,
where $b$ is the metric projection of $v$ onto the infinitesimal
compact action. The vector $iu$ is tangent to the complex fibre.
Since $u$ is metrically orthogonal to the group directions, $iu$
also satisfies the linearised moment constraints. Testing against
$iu$ gives

$$
0=\omega_{\rm flat}(v,iu)=g_{\rm flat}(v,u)=g_{\rm flat}(u,u).
$$

Thus $v=b$. Conversely, all the compact group directions are
[tangent to the level](Cutting/Degeneration/CutIsotropic.lean)
and pair to zero there. The [kernel calculation](Cutting/Degeneration/CutRadical.lean)
and [its Proj formulation](Cutting/Degeneration/NondegenerateProj.lean)
give nondegeneracy after dividing by these directions.

### Transport and fixed residual reductions

The [endpoint comparison](Cutting/Degeneration/SymplecticProj.lean)
uses [local transport in both directions](Cutting/Degeneration/RegularPlot.lean).
For a plot $a$ in the source Proj and the endpoint $g$, smoothness
of $a$ and $g\circ a$ are equivalent at every regular point, and
$\omega_{g\circ a}=\omega_a$ there for smooth plots. The regular
locus is the whole preimage of the regular locus at zero.

Now fix a regular balance $\ell$. Each local lift of the corresponding
Proj plot has that same balance. Passing to the joint orbit quotient
therefore gives [the existing smooth atlas and chart form](Cutting/Degeneration/FixedComparison.lean).
In the projective presentations at the two ends the unique reduced
form is

$$
(d-\mathcal S(\ell))\,\omega_{\rm FS}.
$$

For a concrete check, recall the
[two reductions of the cut of $T^*\mathbb{CP}^2$](Cutting/Degeneration/PlaneReducedTransport.lean)
at $d=1$. At the barycentre, $\ell=(1/3,1/3,1/3)$ and the scale is
one. At $\ell=(-1/3,1/3,1)$, the first pair contributes $1/3$ to
the slack and the scale is $2/3$. Here $w_1$ must be nonzero, while
$z_1$ can vanish. If $y\ne 0$, the Laurent monomial $y/w_1$ supplies
the missing weight of $z_1$. If $y=0$, use a nonzero transverse
coordinate or a nonzero product in its place. This illustrates why
the lift works all the way to the faces.

The source presentation uses the transported projective coordinates.
This assertion concerns the symplectic form on the reduction. It
makes no assertion that transport is holomorphic.

## The smooth quotient atlas on the regular locus

A chart on a fixed reduction keeps $\ell$ constant and divides by
the residual torus. For the transport on the cut we must keep the
residual phases and let $\ell$ vary. How do we take a slice for just
the compact group used in the cut?

[theorem31_atlas](Cutting/Degeneration/Theorem31Atlas.lean) constructs
the atlases on the open subsets with $\ell_i\ne 0$ for all $i$ and
$\mathcal S(\ell)<d$, separately for each real $\tau$. The
[compact quotient](Cutting/Degeneration/CutAtlas.lean) carries a
Mathlib `ChartedSpace` and `IsManifold` of class $C^\infty$.
The underlying topology is the original quotient topology. The
[separation and countability proof](Cutting/Degeneration/OrbitTopology.lean)
uses openness of the projection and compactness of the phase group.

### A local choice of representative

Fix a representative $a$. Near $a$ the [level retraction](Cutting/Degeneration/LevelRetraction.lean)
uses the submersion coordinates for the equations. Project the
equation coordinates onto the allowed affine changes in balance
and keep the other coordinates fixed. This puts us on the moment
level, with the freedom to vary the residual moment.

We still have to choose one point on each nearby compact orbit.
[Read the cutting phase](Cutting/Degeneration/PhaseAnchor.lean)
$c$ from any nonzero $y$, transverse coordinate, or product $z_iw_i$.
Take all phases relative to their values at $a$. For the $i$th pair
take the phase $u_i$ of $z_i$ when $z_i(a)\ne 0$. Otherwise take
$c$ divided by the phase of $w_i$. Regularity ensures that one of
the two choices works. Under a change of representative by $(r,g)$
these functions transform by $u\mapsto ru$ and $c\mapsto gc$.

Write $\rho$ for the map on phase tori defined by $W$ and $s$ for
the section given by the integral splitting. The
[normalising rotation](Cutting/Degeneration/PhaseNormal.lean) is

$$
\left(\frac{s(\rho(u))}{u},\,c^{-1}\right).
$$

Its first component belongs to $\ker\rho$. Replacing $u$ by $ru$
with $\rho(r)=1$ changes this component by $r^{-1}$, exactly
cancelling the change of representative. This is why the choice
leaves the residual phases alone. It works also on the face $y=0$.

### Why the slice has smooth coordinates

The [composite retraction](Cutting/Degeneration/OrbitRetraction.lean)
$R$ fixes $a$, is locally idempotent and selects the same point for
two nearby representatives of the same compact orbit. Put $P=D_aR$.
Differentiating $R^2=R$ gives $P^2=P$. To see the fixed set in
linear coordinates, use

$$
\Phi(b)=P R(b)+(1-P)(b-R(b)).
$$

Indeed $\Phi(R(b))=P\Phi(b)$ and
$D_a\Phi=P^2+(1-P)^2=1$. The
[inverse function theorem](Cutting/Degeneration/RetractChart.lean)
now identifies the local fixed set with an open subset of
$\operatorname{im}P$. On tangent vectors to the level the
[kernel of $P$](Cutting/Degeneration/SliceRank.lean) consists exactly
of the infinitesimal compact rotations. One inclusion follows by
differentiating the rotation curves. For the other, compare a lift
and its normalisation using the common pullback form and its radical.
The [dimension calculation](Cutting/Degeneration/CutDimension.lean)
gives $2(m+k+1)$ real coordinates, where $m$ is the rank of the
residual lattice and $k$ counts the transverse complex coordinates.
Here the axis decomposition gives $k+1=m$, so the dimension is $4m$.

[Openness of the projection](Cutting/Degeneration/OpenCut.lean)
makes the [slice coordinates](Cutting/Degeneration/PatchChart.lean)
charts for the quotient topology. The inverse chart has a smooth
local lift. Conversely a lifted plot reads smoothly in these
coordinates, since we can first rotate its lift by a constant phase
to place the representative in the chosen neighbourhood. Applying
these two assertions successively gives smooth changes of chart.

### How to recognise the resulting structure

[OrbitAtlas.smooth_iff](Cutting/Degeneration/OrbitAtlas.lean)
says that a plot from a real normed space is smooth at a point
exactly when it locally admits a smooth lift to the moment level.
This also proves [independence of choices](Cutting/Degeneration/OrbitAtlasMaps.lean).
The identity between any two such atlases is a diffeomorphism.
Moreover, for any representative $a$ there is a
[smooth local section](Cutting/Degeneration/OrbitSections.lean)
through $a$ on a whole open neighbourhood of its orbit. The same
normalisation works for every plot taking values there.
[FibreAtlas](Cutting/Degeneration/FibreAtlas.lean) gives the
corresponding structures on GIT and on Proj. In those structures
the tests by semistable lifts and by Proj ratios are equivalent
to Mathlib's `ContMDiffAt`.

For each chart $e$, let $\Omega_e$ be the form evaluated on its
inverse. The [chart forms](Cutting/Degeneration/OrbitSymplectic.lean)
are smooth, closed, nondegenerate and compatible on overlaps. To
check nondegeneracy, take a smooth plot of the moment level realising
all tangent vectors. The pullback pairing has radical exactly the
compact directions. Its rank is therefore the dimension of the chart,
which forces contraction with the chart form to be injective.

For the two quotient comparisons and for the restriction of transport
to the regular locus, the [chart calculation](Cutting/Degeneration/AtlasEndpoint.lean)
gives, with $T=b\circ g\circ e^{-1}$,

$$
\Omega_b(T(z))(D_zT\,u,D_zT\,v)=\Omega_e(z)(u,v).
$$

This holds wherever the source chart $e$ and target chart $b$
apply. In particular the diffeomorphism at the two ends is the
restriction of the continuous surjection on all Proj points.

## The intrinsic form on the tangent bundle

The chart calculation lets us evaluate the form on two tangent
vectors to the cut, even when both vary the residual moment.
We want to use these values to solve a Hamiltonian equation on the
quotient itself. First we must see that the values agree as we move
between charts and that they give a smooth section of the bundle of
alternating forms.

The combined result is
[theorem31_intrinsic](Cutting/Degeneration/Theorem31Intrinsic.lean).
Write $Y$ for any of the three regular quotient manifolds at a fixed
real parameter. For the quotient projection $\pi$ from the compact
level, let $\Omega_e$ denote the two-form already constructed on the
target of a chart $e$ of $Y$.

### Why the form is independent of coordinates

A [tangent form](Cutting/Degeneration/TangentForms.lean) of degree $k$
assigns to $x$ a continuous alternating $k$-linear form on $T_xY$.
Use the preferred chart $b$ at $x$ to define $\Omega_x$ by the
coefficients $\Omega_b(b(x))$. This uses Mathlib's model of the tangent
space at $x$. For any other chart $e$ and $z$ with $e^{-1}(z)=x$, the
matrix of $d_z e^{-1}$ in the preferred chart is $D_z(b\circ e^{-1})$.
Thus the earlier transition law says exactly that

$$
((e^{-1})^*\Omega)_z=(\Omega_e)_z.
$$

The [gluing proof](Cutting/Degeneration/TangentGluing.lean) obtains
this identity in every chart. Conversely the derivative of the inverse
of the preferred chart at its centre is the identity in these coordinates.
Evaluating there proves uniqueness.

For smoothness we use the bundle with fibre
$\operatorname{Alt}^2_{\mathbb R}(T_xY,\mathbb R)$.
The inverse tangent trivialisation is the derivative of the inverse
chart. Hence the coefficients just computed are exactly those tested
by Mathlib's [smooth section criterion](Cutting/Degeneration/TangentSmooth.lean).
In particular evaluating $\Omega$ on smooth vector fields produces
a smooth real function.

### Closedness and the reduction identity

To differentiate a form $\alpha$, take the ordinary exterior derivative
of its coefficients in the preferred chart. Why does this operation
give the right answer in all charts? For any smooth plot $f$ from a real
normed space we can factor $f$ locally as $e^{-1}\circ(e\circ f)$.
The [pullback calculation](Cutting/Degeneration/TangentPullback.lean)
holds on a neighbourhood, so we can differentiate it. Naturality in
vector spaces yields

$$
f^*(d\alpha)=d(f^*\alpha).
$$

The [exterior derivative](Cutting/Degeneration/TangentExterior.lean)
is uniquely characterised by this property, and the same argument gives
$d^2\alpha=0$. Applying it to the inverse charts gives $d\Omega=0$
as an equality of three-forms on $Y$. Nondegeneracy follows at each
point from the chart calculation.

There is also a characterisation which makes no mention of a chart.
If $p$ lifts $f$ locally to the compact level, then

$$
\Omega_{f(z)}(d_z f\,u,d_z f\,v)
=\omega_{\mathrm{flat}}(D_zp\,u,D_zp\,v).
$$

The [reduced form](Cutting/Degeneration/OrbitTangent.lean) is the unique
field of alternating two-forms satisfying this identity for every such
lift. Indeed we can test it on lifted inverse charts. The
[fibre comparison](Cutting/Degeneration/FibreSymplectic.lean) now gives
equalities of forms on the actual tangent spaces for the GIT and Proj
evaluation maps. The endpoint $c$ satisfies $c^*\Omega_0=\Omega_1$ on
the regular Proj locus.

### Hamiltonian fields and the moment map

We put the generator in the second slot, so that
$\Omega(v,X_H)=dH(v)$ and $\iota_{X_H}\Omega=-dH$. On a finite-dimensional
manifold the [contraction map](Cutting/Degeneration/TangentDuality.lean)
is a continuous linear isomorphism from the tangent space to its dual.
Its inverse gives a unique vector $X_H(x)$ at every point. In a chart,
contraction depends linearly on the coefficients of the two-form, and
[inversion is smooth](Cutting/Degeneration/SmoothDuality.lean) on the
open set of invertible linear maps. Thus a smooth Hamiltonian has a
[smooth vector field](Cutting/Degeneration/TangentHamiltonian.lean).
With this convention we write
$\{H,K\}=\Omega(X_H,X_K)=dK(X_H)$.

Apply this to the split moment components $M_i$ on the regular compact
source quotient. The [differential of the joint map](Cutting/Degeneration/MomentDifferential.lean)
is surjective on the dense open set already obtained from the central
open orbit. Indeed the projected local right inverse differentiates
to a right inverse on tangent spaces.

Why do the components commute even at regular points over faces?
At a chosen representative take a plot realising the full tangent
space of the moment level. The pullback pairing and the dimension
calculation imply that the differential of its projection is
[surjective](Cutting/Degeneration/ChartOnto.lean).
Each [rotation velocity](Cutting/Degeneration/VelocityTangent.lean)
is represented by a vector in the domain of this plot. The
[contraction identity](Cutting/Degeneration/MomentPairing.lean)
therefore tests the projected vector against every quotient tangent
vector. Uniqueness identifies it with $X_{M_i}$. The velocities upstairs
have zero pairwise pairing, so
[the brackets vanish](Cutting/Degeneration/MomentBrackets.lean)
throughout the regular locus. This argument uses no independence
assumption on the $dM_i$.

Finally, on the dense open set, [rotate a whole family of local representatives](Cutting/Degeneration/RotatingPlot.lean).
In inverse-chart coordinates the resulting plot has the form
$q(z,t)$. At $t=0$ it is the inverse chart. Holding $z$ at the
centre gives the projected period-one orbit through the chosen point.
The identity

$$
(q^*\Omega)((v,0),(0,1)) = d(M_i\circ q)(v,0)
$$

at the centre identifies the time derivative of this orbit with
$X_{M_i}$. This [generator calculation](Cutting/Degeneration/HamiltonianAction.lean)
applies to both the residual and the remaining circles of the same
action used in the dense open theorem.

## From Part II to the coordinate tests

Can we apply the transport theorem to a regular value of the residual
moment map without first checking inequalities for each representative?
[theorem31_geometric](Cutting/Degeneration/Theorem31Geometric.lean#L34)
does this for [Theorem 3.1](../AlgebraicCutting/research-log-draft/sections/transport.tex#L19).
It takes the two geometric regularity hypotheses in Part II and proves
a criterion for a third map, the residual moment on the cut.

Write $W$ for the matrix with columns $u_i$ and $U=W^{\mathsf T}$ for
the real map on covectors. In this section $U$ denotes that map.
We write $s$ for the transverse ambient coordinate of the family.
[PartIIData](Cutting/Degeneration/PartIIData.lean) records the
[primitive generators](../Paper-Ben/journal-submission-split/part-2/sections/2-geometric-input.tex#L12)
and a [bounded nonempty cooriented region](../Paper-Ben/journal-submission-split/part-2/sections/2-geometric-input.tex#L111).
For each normal, primitivity is expressed by the existence of an integral
functional taking value one on it. The spanning condition is over $\mathbb Z$.
It supplies the integral lifts needed for the phase map. Boundedness
gives a common coordinate bound, and nonemptiness supplies a feasible
point. These suffice for injectivity of $U$. The proof does not need
a separate interior point.

To [choose the axis](Cutting/Degeneration/GenericAxis.lean) we find
a real vector outside the finitely many kernels of the nonzero rows
of $U$. A complex change of basis sends this vector to $(1,0)$.
In those coordinates the complexification $L$ of $U$ has
$L_i(1,0)\ne 0$ for every $i$. This also works in residual rank one.

### The hyperkähler parameter

In [Part II, Section 2.1](../Paper-Ben/journal-submission-split/part-2/sections/2-geometric-input.tex#L31)
regularity means that the differential of $\phi_{\mathrm{HK}}$ is
onto everywhere over $(\nu,0)$. We use the real component and the
real and imaginary parts of the complex component. Each takes values
in $\mathfrak k^*$. The [restriction calculation](Cutting/Degeneration/HyperDual.lean#L100)
identifies this dual with $\mathbb R^N/\operatorname{im}U$ and shows
that the two targets give the same regular value test.

At $(z,w)$ let $I$ consist of the indices where both entries vanish.
The [differential calculation](Cutting/Degeneration/HyperRegular.lean#L83)
gives

$$
 D\phi_{\mathrm{HK}}\text{ is onto}
 \quad\Longleftrightarrow\quad
 b\longmapsto ((Ub)_i)_{i\in I}\text{ is onto }\mathbb R^I .
$$

A nonzero pair can realise all three velocities. A zero pair has zero
derivative in all three components, so any prescribed entries there must
come from changing the representative in the target by a vector in
$\operatorname{im}U$. For the converse we make that change separately
in each of the three components and solve at the remaining pairs.

Now fix **any** $x$, even outside the cut image. On the extended core
take $a_i=\max(\ell_i(x),0)$ and $b_i=\max(-\ell_i(x),0)$, where
$a_i=|z_i|^2/2$ and $b_i=|w_i|^2/2$. All products vanish and $I$ is
exactly the set of hyperplanes through $x$. Prescribing values on $I$
is equivalent to linear independence of their normals. At any other
representative the zero pairs form a subset of these active indices.
This proves [both implications](Cutting/Degeneration/PartIIRegularity.lean#L32).
In particular the complex wall rank needed for positive-time transport
follows from the parameter hypothesis.

### The cutting level

For the [rotation moment](../Paper-Ben/journal-submission-split/part-2/sections/2-geometric-input.tex#L135)
$\Phi=\sum b_i$ we form the differential on the
[tangent quotient](Cutting/Degeneration/OrbitDifferential.lean#L88)

$$
 \ker D\phi_{\mathrm{HK},p}\big/\mathfrak k\cdot p .
$$

Lean checks that the infinitesimal orbits are tangent to the level and
that $D\Phi$ kills them. Surjectivity after dividing by these directions
can therefore be checked on the kernel itself. Given regularity of
$(\nu,0)$, regularity of $d$ for this differential is
[equivalent](Cutting/Degeneration/RotationRegular.lean) to regularity
of the combined map

$$
 \Psi(p,y)=\big(\phi_{\mathrm{HK}}(p),\Phi(p)+|y|^2/2\big)
$$

at $((\nu,0),d)$. If $y\ne 0$, vary its radius to correct the final
component. At $y=0$ that derivative vanishes, and the correction must
come from a vector tangent to the hyperkähler level. The
[original combined level](Cutting/Degeneration/OriginalCutLevel.lean)
is exactly the family level at one with $s=0$.

The regular cut hypothesis has a separate role from positivity of $d$.
It gives [zero infinitesimal stabiliser](Cutting/Degeneration/CutIsotropy.lean).
Near the identity, the weighted sums of the arguments of a stabilising
element must be multiples of $2\pi$ small enough to be zero. Its arguments
then lie in the infinitesimal stabiliser. Thus the identity is isolated
and [compactness gives finiteness](Cutting/Degeneration/FiniteStabiliser.lean).
In the [whole family](Cutting/Degeneration/FamilyStabiliser.lean#L26)
we replace $s,y$ by a single entry with moment
$(\|s\|^2+|y|^2)/2$. Every stabilising phase fixes this new point on
the original combined level. Hence the family stabiliser is finite too.

### Which residual values are regular?

At a representative $p=(z,w,y)$ of the original cut we use

$$
 \ker D\Psi_p\big/(\mathfrak k\oplus\mathbb R)\cdot p .
$$

The [induced differential](Cutting/Degeneration/OrbitDifferential.lean#L162)
is characterised by $U\,d\mu([v])=D(a-b)_p v$. The right hand side
belongs to the image of $U$ and vanishes on the orbit directions.
[PartIIData.residual_iff](Cutting/Degeneration/PartIIRegularity.lean#L67)
proves the exact [criterion in the draft](../AlgebraicCutting/research-log-draft/sections/transport.tex#L138)

$$
 \begin{aligned}
 & x\in\operatorname{im}\mu
 \ \text{and } d\mu \text{ is onto everywhere over }x \\
 &\qquad\Longleftrightarrow\quad
 \mathcal S(x)<d\quad\text{and}\quad\ell_i(x)\ne0\ \text{for every }i .
 \end{aligned}
$$

The [image](Cutting/Degeneration/ResidualSection.lean#L49) is given
by $\mathcal S(x)\le d$. Adding $|y|^2/2=d-\mathcal S(x)$ to the
extended-core representative proves attainment. This one point detects
both ways that regularity can fail.

* If $\ell_i(x)=0$, then $z_i=w_i=0$ there. The derivative of $a_i-b_i$
  vanishes, whereas the nonzero normal $u_i$ pairs nontrivially with
  some residual velocity.
* Suppose $\mathcal S(x)=d$. Take a feasible point $p_0$ of the base
  region. A lift of the velocity $p_0-x$ would have
  $\dot a_i-\dot b_i=\ell_i(p_0)-\ell_i(x)$. For $\ell_i(x)<0$ we have
  $\dot a_i=0$, so $\dot b_i\le\ell_i(x)$. For the other indices
  $\dot b_i=0$. Also $y=0$. Thus the
  [cutting moment derivative](Cutting/Degeneration/ResidualCritical.lean)
  is at most $-\mathcal S(x)=-d<0$, contradicting tangency.

Conversely, the joint differential is onto at **every** representative
satisfying the two inequalities. The [section proof](Cutting/Degeneration/ResidualSection.lean#L73)
uses a right inverse in submersion coordinates. To change $x$ to $x'$
we change only the balance by $U(x'-x)$, holding the complex equations,
cutting moment and parameter fixed. Differentiating this local section
gives every residual velocity [in the original equations](Cutting/Degeneration/OriginalResidual.lean#L66).
The construction works through points projecting to faces of the reduced
simplex.

There are two useful checks on the passage to the quotient.

* On the whole orbit space, [ResidualRegular](Cutting/Degeneration/ResidualRegular.lean#L37)
  tests whether each target velocity is realised by a curve admitting a
  smooth local lift through the given orbit. A constant phase moves any
  lift to a prescribed representative. For every real parameter this test
  [agrees](Cutting/Degeneration/PartIIRegularity.lean#L85) with the
  tangent quotient test on the original cut.
* On the regular manifolds, the section projects to a smooth local right
  inverse. The [chain rule](Cutting/Degeneration/ResidualSubmersion.lean#L54)
  proves surjectivity of `mfderiv` itself on [all three presentations](Cutting/Degeneration/FibreResidual.lean).
  This holds throughout the regular locus. The extra condition of
  belonging to the dense open torus orbit enters when asking for
  independence of **all** the components of the integrable system.

Finally [the combined theorem](Cutting/Degeneration/Theorem31Geometric.lean#L63)
uses the **same** global transport for each regular $x$. Its first
moment coordinates recover the original residual label. On that
whole reduction the remaining moments agree with those of the
projective toric system of scale $d-\mathcal S(x)$.

### The cut of the cotangent bundle of the projective plane

[PlaneRegularity.lean](Cutting/Degeneration/PlaneRegularity.lean)
checks the inputs in the [worked example](../AlgebraicCutting/research-log-draft/sections/transport.tex#L366).
For the lift $(0,0,1)$ we have
$\ell(x)=(x_1,x_2,1-x_1-x_2)$. Restriction to the diagonal circle
amounts to summation. Since the sum of the real differences is one,
at least one pair is nonzero. We can prescribe arbitrary values on the
zero pairs and correct the sum at this remaining index. This proves
regularity of the parameter.

The rotation is regular at **every** positive real level $d$ in
this example. The two sums of half squared moduli are $1+d$ and $d$.
For a desired derivative $r$ of the rotation moment use the vector

$
 (\dot z,\dot w)=\left(\frac{r}{2(1+d)}z,\frac{r}{2d}w\right).
$

Both real sums change at rate $r$, so their difference is fixed.
The sum of the complex products changes by a multiple of itself,
hence has zero derivative. This proves the cutting hypothesis directly.

At $d=1$ the [four residual tests](Cutting/Degeneration/PlaneRegularity.lean#L144)
distinguish both obstructions. The last two values are proved to lie
in the image as well.

| $x$ | $\mathcal S(x)$ | Residual differential |
| --- | --- | --- |
| $(1/3,1/3)$ | $0$ | Regular, projective scale $1$ |
| $(-1/3,1/3)$ | $1/3$ | Regular, projective scale $2/3$ |
| $(0,1/3)$ | $0$ | Critical on $\ell_1=0$ |
| $(-1,1/3)$ | $1$ | Critical at the slack boundary, off all walls |

## Reduction in stages

Part II takes two quotients. The construction of transport uses a single
compact group acting on the fibre at $\tau=1$. To use that transport
on the orbifold of Part II we need to identify the spaces, keep track
of finite stabilisers and know which maps into them are smooth.

Write $K$ for the compact kernel of the map determined by the normals,
$Z$ for the hyperkähler level, and $\rho$ for the rotation moment.
The [first projection](Cutting/Degeneration/StageSpace.lean) gives
$M=Z/K$. Fibre rotation commutes with $K$, so both the action and
$\rho$ descend to $M$. In the normalisation used in Lean we next take

$$
Y_d=\{([z,w],y)\in M\times\mathbb C:\rho([z,w])+|y|^2/2=d\},
\qquad X_d=Y_d/S^1.
$$

Let $\widetilde Y_d$ be the corresponding level in $Z\times\mathbb C$.
The [two open projections](Cutting/Degeneration/StageProjection.lean)
$\widetilde Y_d\to Y_d\to X_d$ give exactly the orbits of

$$
(k,\gamma)(z,w,y)=(kz,\gamma k^{-1}w,\gamma y).
$$

At $a=(z,w,y)$ there is an
[exact sequence](Cutting/Degeneration/StageIsotropy.lean) of finite groups

$$
1\longrightarrow K_{(z,w)}\longrightarrow (K\times S^1)_a
  \longrightarrow (S^1)_{([z,w],y)}\longrightarrow 1.
$$

The last map is onto because a phase fixing the class takes the chosen
representative to a $K$-translate. We can undo that translation upstairs.
Thus the local group for the cut retains the first stabiliser even if
the remaining circle acts freely at that class.

### Why the local models are orbifold charts

At a level point $p$, the infinitesimal action $V_p$ is injective.
Choose a left inverse $B$ and [average it](Cutting/Degeneration/SliceObservation.lean)
over the stabiliser $G_p$. The combined equations for the moment and
$Bx=Bp$ are still submersive. We can correct the second component of
any lift by adding an orbit velocity, leaving the moment derivative
unchanged. This gives [open Euclidean coordinates](Cutting/Degeneration/SliceCoordinates.lean)
on the transverse slice. Solving for a small angle that returns a nearby
point to the slice gives a [smooth normalisation](Cutting/Degeneration/SliceNormal.lean).

Why do the slice points over the same orbit differ by $G_p$? By
[compactness](Cutting/Degeneration/SliceReturn.lean), every group
element taking one nearby point to another is close to some $k\in G_p$.
Factor off $k$. The remaining small angle carries one point of the affine
slice to another, so uniqueness forces it to vanish. After
[shrinking invariantly](Cutting/Degeneration/SliceExistence.lean),
the [quotient of the slice](Cutting/Degeneration/SliceQuotient.lean)
by $G_p$ is homeomorphic to an open neighbourhood in the orbit space.

The choice of a group element carrying one lift to another specifies a
[change of charts](Cutting/Degeneration/SliceTransition.lean). Apply it
and normalise in the target slice. In a triple overlap the composite
and the direct construction differ by a continuous family of returns
to the last slice. Its values are in a finite group and it starts at
the identity, hence is locally the identity. This proves the composition
law and smooth local invertibility. The
[coordinate action](Cutting/Degeneration/SliceGroup.lean) recovers
the actual stabiliser at each point of each chart. The
[atlas](Cutting/Degeneration/SliceOrbifold.lean) allows ineffective
finite actions.

### The second projection and the residual test

For residual rank $r$ the [three atlases](Cutting/Degeneration/StageAtlas.lean)
have dimensions $4r$, $4r+1$ and $4r$. The middle one uses only the
$K$ angles on $\widetilde Y_d$. In the last one we also normalise the
circle angle. This extra normalisation gives the
[local lift of the second projection](Cutting/Degeneration/StageSubmersion.lean).
It is equivariant for the stabiliser inclusion. Normalising in the
opposite order gives a local section in the uniformising spaces,
so the projection has surjective derivative. Such a section need
not pass to a section of the map of orbit spaces.

Differentiating the [chart parametrisation](Cutting/Degeneration/SliceTangent.lean)
identifies the chart tangent with the kernel of the moment differential
modulo the orbit velocities. The derivative of normalisation kills the
orbit directions and fixes slice tangents. This gives injectivity, and
the dimensions give surjectivity. The
[linear comparison](Cutting/Degeneration/StageTangent.lean) first
divides by the $K$ velocities and then by the remaining circle velocity.
At every chart point [the derivative of the residual moment](Cutting/Degeneration/StageChartTangent.lean)
agrees with the earlier differential under these isomorphisms.
Consequently the regular values in the image are precisely the values
off all arrangement walls with $\mathcal S(x)<d$. This criterion checks
every lift in every chart above the level.

### Returning to transport

[Inserting the constant parameter and zero axis coordinates](Cutting/Degeneration/StageComparison.lean)
identifies $X_d$ with the simultaneous quotient at $\tau=1$.
A [smooth lift to a chart](Cutting/Degeneration/SlicePlots.lean)
exists exactly when a smooth lift to the level exists. The
[successive lift test](Cutting/Degeneration/StageRotation.lean)
uses a lift to $Y_d$ and then a lift of its hyperkähler component
together with the smooth cutting coordinate. Inserting and forgetting
coordinates preserve these [germs of lifts](Cutting/Degeneration/StageLifts.lean).
Thus the [regular comparison](Cutting/Degeneration/StageRegular.lean)
is a diffeomorphism for the manifold structure used in the transport proof.

The [regular reduced form](Cutting/Degeneration/StagePullback.lean)
is characterised uniquely by a test on all smooth local lifts.
On each such lift it pulls back to the flat form on the $z,w,y$
planes, with the existing factor $1/(2\pi)$. The extra coordinates
have zero derivative. The [pullback theorem](Cutting/Degeneration/StageForm.lean)
gives a smooth closed nondegenerate form on the regular tangent bundle.
[theorem31_stages](Cutting/Degeneration/Theorem31Stages.lean) uses the
same endpoint as the geometric theorem. Its composite with the global
comparison is continuous and onto, preserves the residual label and
gives the entire moment polytope.

## Scope of verification

[theorem21](Cutting/Degeneration/AxialDegeneration.lean#L65)
works in the split coordinates of the proof. We supply the normalised
matrix $A$, the lattice map $L$, the lift $\lambda$, the level $d$ and
the real linear extension of $L$. The hypotheses require an injective
realisation of the labels spanning the real space, a bounded nonempty
base region, and $d>0$. The theorem works over a field. The coaction
calculation works over any commutative coefficient ring.

The semi-invariant comparison is proved on the split pair quotient.
The punctured product uses the scheme fibre at one for $Y$. The
identification of this presentation with an independently constructed
hypertoric quotient from the original moment map, and the comparison
with sections on a quotient stack at regular levels, lie outside this
statement. The normalisation by units is checked separately.

The line bundle is presented by modules of sections, restriction maps,
unique gluing, and compatible local linear trivialisations. Pullback is
checked on the actual transition functions and homogeneous coordinates.
There is no additional packaging as an object of `Scheme.Modules` or
of a rational Picard group. The calculation of **all** global sections
concerns the central fibre. The relative result gives a very ample
twist in divisible degrees and lifts of all those central sections.

For Section 3 the first reduction is described by the smooth section,
uniqueness up to phase and pairing on arbitrary tangent lifts. The
projective identification starts in these coordinates. The last
reduction uses an actual orbit quotient and an atlas with the local
lifting property. The symplectic form is represented by smooth closed
nondegenerate two-forms satisfying the transition law on every overlap.
The construction works separately at every fixed residual value
satisfying the regularity inequalities.

The [graph rank criterion](Cutting/Degeneration/RegularCriterion.lean#L109)
and [residual quotient criterion](Cutting/Degeneration/PartIIRegularity.lean#L67)
are both equivalent to these inequalities under the geometric hypotheses.
The quotient criterion explicitly requires that the value is attained.
The lower bound valid all the way to zero on a fixed regular level
is stronger than the square-root bound uniform across balances.

The induced Kähler structure is expressed by smooth tensors in the open
complex chart. The gradient–Hamiltonian field, continuation and inverse
are proved on the regular locus upstairs. For each fixed elapsed time
we prove smooth dependence on initial points in the family, preservation
of the fibre forms and equality of pullbacks on smooth parametrisations
of the regular levels. The forward and reverse maps are smooth in the
sense of local ambient representatives.

The endpoint now descends to the full joint orbit spaces at each
fixed regular value, with smoothness and symplecticity verified in
their projective atlases. The group is expressed by unit phases in
the split coordinates, and the two-forms by compatible expressions on
the affine cover. At one the level agrees with the original combined
moment equations. The quotient is presented in a single step by the
compact kernel and cutting circle. The global theorems can be used
with different inputs.

* [theorem31_split](Cutting/Degeneration/Theorem31Split.lean#L29)
  takes a surjective complex projection with kernel the image of $L$,
  the original product differential rank on the retained locus and a
  specified integral splitting of the phase map.
* [theorem31_arrangement](Cutting/Degeneration/Theorem31Arrangement.lean#L26)
  starts from a bounded nonempty base region, nonzero integral normals
  generating the lattice, an integral lift, a positive integral cutting
  level and a simple affine arrangement. Simplicity means that the
  normals at each common zero are linearly independent. The supplied
  complex change of coordinates agrees with the real arrangement map
  and has nonzero axis coefficient in every row. Lean deduces
  [the dimension, injectivity and wall ranks](Cutting/Degeneration/ArrangementRank.lean),
  [compactness of the admissible balances](Cutting/Degeneration/AffineBalances.lean)
  and an integral splitting. The formal parameter $n$ counts transverse
  coordinates, so the draft's rank is $n+1$ and the acting torus has
  $2(n+1)$ circles.
* [theorem31_geometric](Cutting/Degeneration/Theorem31Geometric.lean#L34)
  takes primitive lattice generators, a bounded nonempty base region,
  regularity of the hyperkähler parameter and a positive regular
  integral cut level. It constructs the axis and proves the coordinate
  tests, finite stabilisers and residual submersion statements.
* [theorem31_stages](Cutting/Degeneration/Theorem31Stages.lean)
  applies that transport to the compact circle cut of the hyperkähler
  orbifold. [ReductionInStages](Cutting/Degeneration/StageReduction.lean)
  records the atlases, the stabiliser sequence and the submersion
  in uniformising coordinates.

These results construct the flow, its limit and the continuous
surjection of compact cut orbit spaces. The same map has image $P_d$
after taking moments. The regular reductions use the earlier
projective atlases. Globally, the action is defined on the dense open
quotient. The intrinsic theorem uses smooth representatives and
the restricted ambient form to prove the corresponding identities
on the tangent spaces of the regular compact quotient. Regular balances satisfy
$\mathcal S(\ell)<d$ and $\ell_i\ne0$ for every $i$. There is a
[rank criterion in the graph equations](Cutting/Degeneration/RegularCriterion.lean#L109).

The [fibre comparison](Cutting/Degeneration/Theorem31GIT.lean)
identifies the compact quotient with the coarse GIT quotient by
homogeneous vanishing tests and with the complex points of the
relative Proj fibre. It uses the classical topology defined by ratios
on the specialised Proj. It treats one real parameter at a time.
The [regular comparison](Cutting/Degeneration/Theorem31Symplectic.lean)
uses smooth plots, local lifts and tangent vectors modulo the compact
action. The reduced form on Proj comes from its moment-level evaluation.
There is no comparison here with a Kähler form chosen independently
from a projective embedding, or with stabilisers in a quotient stack.
The closure criterion above uses the
ordinary topology. A comparison with Zariski orbit closures is
outside this argument. The endpoint on complex points is continuous
everywhere. It restricts to a diffeomorphism of the
[regular quotient manifolds](Cutting/Degeneration/Theorem31Atlas.lean).
The [tangent-bundle theorem](Cutting/Degeneration/Theorem31Intrinsic.lean)
identifies its pullback of the reduced symplectic form. No algebraicity
of this endpoint is asserted.

The bracket is defined by the symplectic pairing of Hamiltonian
fields. The vanishing calculation for all split moment components
does not require a general proof of the Jacobi identity for arbitrary
smooth functions. A general Poisson algebra remains outside this work.
The global orbifold atlas is on the original hyperkähler quotient,
the intermediate circle level and the source cut. It retains the
finite stabilisers without assuming their actions are effective.
The tangent comparisons hold at every point of each chart. Gluing
these identifications into a global orbifold tangent bundle and
constructing its symplectic form across the singular residual levels
remain open. The intrinsic reduced form above is on the regular locus.
In particular, surjectivity at zero makes no
claim of invertibility on a singular residual level.

## Reproduce the checks

From this repository, use `lake exe cache get Cutting` on a fresh checkout
to fetch the dependencies pinned by the project. Then run

```sh
lake --wfail build
lake env lean Cutting/Audit.lean
lake env leanchecker --verbose Cutting
```

The [audit](Cutting/Audit.lean) follows transitive axiom dependencies of
the declarations in the `Cutting` namespace imported by [Cutting.lean](Cutting.lean).
It permits only `propext`, `Classical.choice` and `Quot.sound`. To inspect
the statements in the editor, try

```lean
import Cutting
open Cutting.Degeneration

#check theorem21
#print AxialDegeneration
#check reducingPointsEquiv
#check pairCoaction_counit
#check pairCoaction_coassoc
#check pairCoaction_change
#check mem_ray_iff_semiInvariant
#check mem_pairSemiInvariants_iff_points
#check semiInvariantEquivGrade
#check theorem21_algebra
#check unitBaseChange
#check centralFibreEquiv
#check centralFibreEquiv_basis
#check chartRing_flat
#check theorem21_bounded
#check exists_standard_veronese
#check veroneseProjIso
#check veroneseProjIso_over
#check projToBase_projective
#check projFamily_veronese
#check projFamily_projective
#check fibre_projective
#check theorem21_projective
#check fibre_isPullback
#check centralFibreIso
#check centralFibre_normal
#check unitFibreIso
#check proj_flat_baseChange
#check unitBaseChange_symm_basis
#check puncturedInclusion_range
#check puncturedFamily_range
#check puncturedProductIso
#check puncturedProductIso_over
#check puncturedProductIso_inv_over
#check puncturedProductBaseChange
#check theorem21_family
#check torusι_spec
#check torusι_action
#check torusLattice_free
#check coneTorus_split
#check torusReindex_mul
#check torusMul
#check torus_mul_assoc
#check coneCoaction_single
#check coneOperation_coaction
#check coneOperation_constant
#check centralTorusAction
#check centralTorusAction_over
#check centralTorusAction_identity
#check centralTorusAction_assoc
#check DenseTorusAction.unit_diagram
#check DenseTorusAction.associativity_diagram
#check centralTorusAction_extends
#check centralFibre_normalToric
#check theorem21_toric
#check Scaled.embedding_transition
#check Twist.trivialise
#check Twist.gluing
#check Twist.ratio_pow
#check Twist.fractions_compatible
#check exists_cone_section_degree
#check exists_cone_section_bijection
#check Twist.sectionEquiv
#print Twist.Restricts
#print PolarisingDegree
#check family_polarisation
#check veronese_eigenvector_single
#check veroneseWeight_iff_cutPolytope
#check centralCoaction_basis
#check degreeCharacter_injective
#check ProjectivePlane.tensorDegree_rank
#check ProjectivePlane.first_degree_rank
#check ProjectivePlane.cut_proj
#check ProjectivePlane.strict_degree_three
#check ProjectivePlane.planeCoordinate_specializes
#check ProjectivePlane.embedding17
#check ProjectivePlane.transverseIndices_card
#check ProjectivePlane.planeCoordinate_product
#check ProjectivePlane.central_action
#check ProjectivePlane.planeCoordinate_coaction
#check ProjectivePlane.planeCharacter_injective
#check central_image_iff
#check radialMap_bijective
#check section_orbit
#check pair_level_orbit
#check pair_det_reduction
#check reducedForm_lifts
#check pairSectionForm_eq
#check discArea_hasDerivAt
#check radialMap_fderiv_zero
#check radialMap_det
#check radialDiffeomorph
#check radialMap_pullback_pairs
#check centralPairForm_integrableOn
#check centralPairForm_disc
#check radialMap_moment_area
#check remark32
#check radialProduct_pullback
#check radialProduct_equivariant
#check radialProduct_levels
#check ProjectivePlane.barycentre_edge
#check ProjectivePlane.barycentre_fderiv
#check ProjectivePlane.barycentre_form_zero
#check Hopf.level_action_free
#check Hopf.hopfHomeo
#check Hopf.centralHomeo_mk
#check Hopf.projectiveIsManifold
#check Hopf.quotient_smooth_iff
#check Hopf.sphere_pairing
#check Hopf.fs_formula
#check Hopf.fsChart_overlap
#check Hopf.scaledFS_symplectic
#check Hopf.central_pairing
#check Hopf.centralLift_pullback
#check Hopf.centralReduction
#print Hopf.IsProjectiveReduction
#check Hopf.lineArea_disc
#check Hopf.lineArea
#check Hopf.centralLine_area
#check ProjectivePlane.barycentre_reduction
#check ProjectivePlane.outer_reduction
#check Transport.upstairsSubmersion
#check Transport.pair_velocity
#check Transport.joint_surjective
#check Transport.jointSubmersion
#check Transport.joint_local_section
#check Transport.segment_compact
#check Transport.parameter_lower_bound
#check Transport.regularFamily
#print Transport.RegularFamily
#check Transport.graph_fibre_nonempty_iff
#check Transport.regularLevel_iff_rank
#check Transport.regularFamily_of_rank_at_one
#check ProjectivePlane.barycentre_family
#check ProjectivePlane.outer_family
#check ProjectivePlane.edge_local_section
#check Transport.inducedKahler
#print Transport.InducedKahlerAt
#check Transport.gradRe_pair
#check Transport.gradientHamiltonian_identities
#check Transport.familyGradient_existsUnique
#check Transport.familyField_chart
#check Transport.gradientHamiltonianAt
#print Transport.GradientHamiltonianAt
#check Transport.familyField_equivariant
#check Transport.regular_field_bounds
#check Transport.horizontal_curve_moments
#check Transport.localGradientCurve
#check Transport.intervalContinuation
#check Transport.FieldTransport.trajectory
#check Transport.regularGradientTransport
#check Transport.regularEndpoint_symm_spec
#check Transport.regularTransport_rotate
#check Transport.regularLocusHomeomorph
#check Transport.moveRegular_spec
#check ProjectivePlane.edge_transport
#check Transport.localSmoothODE
#check Transport.variation_invariant
#check Transport.chartStep_between
#check Transport.FieldTransport.smooth
#check Transport.SmoothTransportAt.symplectic
#check Transport.SmoothTransportAt.reverse_deriv
#check Transport.SymplecticLift.symplectic
#check Transport.regularTransport_symplectic
#check Transport.regularEndpoint_symplectic
#check Transport.regularEndpoint_symm_symplectic
#check Transport.regularLocus_symplectic
#check Transport.PreservesPullbackAt
#check Transport.regularEndpoint_pullback
#check Transport.regularLocus_pullback
#check ProjectivePlane.edge_symplectic
#check Transport.jointMk_eq
#check Transport.reducedEndpoint_mk
#check Transport.reducedEndpoint_symm_mk
#check Transport.stages
#check Transport.endpoint_lift_iff
#check Transport.central_quotient_smooth_iff
#check Transport.source_quotient_smooth_iff
#check Transport.central_joint_free
#check Transport.original_joint_free
#check Transport.HasChartSections.through
#check Transport.central_projection_split
#check Transport.source_projection_split
#check Transport.Represents.unique
#check Transport.Represents.transport_iff
#check Transport.joint_pullback
#check Transport.sourcePresentation_pullback
#check Transport.reduced_form_eq
#check Transport.SymplecticDescent.preserves
#check Transport.regularReducedTransport
#check ProjectivePlane.barycentre_descent
#check ProjectivePlane.outer_descent
#check ProjectivePlane.edge_source_presentation
#check Hopf.toricMoment_level
#check Hopf.toricMoment_range
#check Hopf.toricRotate_deriv
#check Hopf.modelAction_smooth_lift
#check Hopf.spinChart_hamiltonian
#check Hopf.spinChart_commutes
#check Hopf.toricRotate_symplectic
#check Hopf.toricOpen_iff_positive
#check Hopf.toric_differentials_independent
#check Hopf.toricMoment_eq_iff
#check Hopf.model_toric
#check Transport.centralToricSystem
#check Transport.source_action_project
#check Transport.source_action_aux
#check Transport.source_moment_aux
#check Transport.reducedAction_conjugate
#check Transport.reducedMoments_range
#check Transport.commonMoments_continuous
#check Transport.commonMoments_smooth
#check Transport.commonMoments_restriction
#check Transport.commonMoments_range
#check Transport.regularIntegrableSystem
#check Transport.affineMoments_continuous
#check Transport.affineMoments_range
#check Transport.veroneseWeight_iff_regular_image
#check ProjectivePlane.edge_source_moments
#check Transport.GradientRate.integral_speed
#check Transport.GradientRate.integral_le
#check Transport.GradientRate.dist_le
#check Transport.GradientRate.variation_le
#check Transport.uniformGradient_of_local
#check Transport.TailControl.uniform_truncation
#check Transport.TailControl.continuousOn
#check Transport.SpeedBound.remaining_length
#check Transport.SpeedBound.flat_chord
#check Transport.SpeedBound.flat_variation
#check Transport.scaled_pairs
#check Transport.bounded_parameter_lift
#check Transport.positive_gradient_spec
#check Transport.positive_moments
#check Transport.family_gradient_inequality
#check Transport.PositiveFlow
#check Transport.PositiveFlow.speed
#check Transport.PositiveFlow.central
#check Transport.continuous_extension
#check Transport.ContinuousExtension.length
#check Transport.ContinuousExtension.equivariant
#check Transport.ContinuousExtension.regular_moments
#check Transport.regularPaths_uniform
#check Transport.regularPaths_joint
#check Transport.boundary_extension
#check Transport.PositiveFlow.endpoint_boundary
#check Transport.cutLocus_compact_of_slack
#check Transport.CutFlow
#check Transport.CutFlow.extension
#check Transport.CutFlow.onto_of_dense
#check Transport.CutFlow.mem_range_iff
#check Transport.CutFlow.descends
#check Transport.outer_quotient_onto
#check Transport.wallRank_iff_product
#check Transport.arrangement_wallRank
#check Transport.wallField_smooth
#check Transport.cutFlow_exists
#check Transport.CutFlow.positive_homeomorph
#check Transport.central_arc
#check Transport.CutFlow.central_onto
#check Transport.cut_transport
#check Transport.CutTransport.polytope
#check Transport.CutTransport.veronese_iff
#check Transport.CutTransport.sourceInterior_dense
#check Transport.CutTransport.polytope_section
#check Transport.CutTransport.generators
#check Transport.source_isotropic
#check Transport.regularTurn_pullback
#check Transport.sourceTorus_free
#check Transport.theorem31_split
#check Transport.theorem31_arrangement
#check ray_character_lift
#check conePoint_onto
#check conePoint_scale
#check Transport.CutWeights.balanced_lift
#check Transport.CutWeights.point_eq
#check Transport.CutWeights.point_onto
#check Transport.CutFrame.gitMap_eq
#check Transport.CutWeights.quotient
#check Transport.CutWeights.unique_orbit
#check Transport.CutWeights.git_iff_closures
#check Transport.FibreComparison.git_mk
#check Transport.FibreComparison.fibre
#check Transport.FibreComparison.total
#check Transport.FibreComparison.toric
#check Transport.theorem31_git
#check Transport.theorem31_proj
#check ProjSmoothAt
#check ActiveDual.ratio
#check local_rebalance_rows
#check Transport.smooth_lift_through
#check Transport.smooth_git_iff
#check Transport.cut_pullback_eq
#check Transport.quotientForm_comp
#check Transport.quotientForm_closed
#check Transport.regular_comparison
#check Transport.RegularComparisonAt.forms
#check Transport.cut_radical_iff
#check Transport.full_cut_plot
#check Transport.nondegenerate_proj
#check Transport.JointReduction.proj_lifting
#check Transport.projected_reductions
#check Transport.CutTransport.symplectic_proj
#check Transport.theorem31_symplectic
#check Transport.local_phase_normal
#check Transport.level_retraction
#check Transport.retract_chart
#check Transport.OrbitRetraction.rank
#check Transport.regularCut_topology
#check Transport.OrbitAtlas.smooth_iff
#check Transport.OrbitAtlas.independent
#check Transport.regular_cut_atlas
#check Transport.cut_sections
#check Transport.SymplecticAtlas
#check Transport.symplectic_atlas
#check Transport.FibreAtlas
#check Transport.fibre_atlas
#check Transport.ChartPullback
#check Transport.chart_comparison
#check Transport.atlas_endpoint
#check Transport.theorem31_atlas
#check Transport.TangentForm
#check Transport.tangentPull
#check Transport.SmoothTangentForm
#check Transport.tangent_glue
#check Transport.tangentExterior
#check Transport.SmoothCoefficients.exterior_pull
#check Transport.SmoothCoefficients.exterior_twice
#check Transport.TangentSymplectic
#check Transport.TangentSymplectic.duality
#check Transport.OrbitAtlas.reducedForm
#check Transport.SymplecticAtlas.intrinsic
#check Transport.OrbitAtlas.unique_reduction
#check Transport.OrbitAtlas.reduces
#check Transport.ChartPullback.tangent
#check Transport.FibreSymplectic
#check Transport.fibre_symplectic
#check Transport.TangentSymplectic.field_smooth
#check Transport.TangentSymplectic.bracket_deriv
#check Transport.CutTransport.moments_onto
#check Transport.CutTransport.moment_bracket
#check Transport.RegularHamiltonians
#check Transport.GeneratesMoments
#check Transport.CutTransport.generates_moments
#check Transport.theorem31_intrinsic
#print Transport.PartIIData
#print Transport.HyperDualRegular
#print Transport.RotationQuotientRegular
#print Transport.ResidualQuotientRegular
#print Transport.ResidualRegular
#check Transport.hyperLie_weights
#check Transport.hyperDualEquiv
#check Transport.hyperMoment_rank_iff
#check Transport.hyperDualRegular_iff_simple
#check Transport.HyperDualRegular.wallRank
#check Transport.PartIIData.axis
#check Transport.rotationQuotientRegular_iff
#check Transport.HyperDualRegular.cut_iff
#check Transport.originalCutLevel_iff
#check Transport.CombinedCutRegular.isotropy
#check Transport.CombinedCutRegular.finite_family_stabiliser
#check Transport.hyperVertical_tangent
#check Transport.originalVertical_tangent
#check Transport.residualDifferential_onto_iff
#check Transport.residualMoment_image
#check Transport.corePoint_inward
#check Transport.residual_section
#check Transport.originalResidualRegular_iff
#check Transport.PartIIData.residual_iff
#check Transport.PartIIData.family_iff
#check Transport.PartIIData.regularCut_iff
#check Transport.residual_submersion
#check Transport.fibre_residual
#check Transport.theorem31_geometric
#check Transport.SliceAction.slice_returns
#check Transport.finite_slice
#check Transport.FiniteSlice.quotientModel
#check Transport.FiniteSlice.coordStabiliserEquiv
#check Transport.FiniteSlice.changeCoord_comp
#check Transport.SliceOrbifold.transition
#check Transport.FiniteSlice.liftAt_iff_at
#check Transport.FiniteSlice.quotientTangentEquiv
#check Transport.stageMk_eq
#check Transport.stageStab_exact
#check Transport.hyperOrbifold
#check Transport.intermediateOrbifold
#check Transport.stageOrbifold
#check Transport.reductionInStages
#check Transport.secondStage_equivariant
#check Transport.secondStage_submersion
#check Transport.levelRotate_smooth
#check Transport.secondStage_lift
#check Transport.stagedCutHomeo
#check Transport.stagedCutHomeo_lift
#check Transport.stageTangentEquiv
#check Transport.hyperChartTangent
#check Transport.intermediateChartTangent
#check Transport.stageChartTangent
#check Transport.stagedResidualMoment_chart
#check Transport.stageChartResidual_fderiv
#check Transport.stageChartRegular_iff
#check Transport.staged_smooth_iff
#check Transport.staged_symplectic
#check Transport.theorem31_stages
#check ProjectivePlane.planeData
#check ProjectivePlane.plane_parameter_regular
#check ProjectivePlane.plane_rotation_regular
#check ProjectivePlane.plane_residual_tests
#check ProjectivePlane.plane_critical_attained
#check Transport.theorem31_geometric (n := 1) ProjectivePlane.planeWeights
  (ProjectivePlane.lift 1) ProjectivePlane.planeData (by decide)
  ProjectivePlane.plane_parameter_regular 1 (by decide)
  (ProjectivePlane.plane_rotation_regular zero_lt_one)
#check Transport.theorem31_stages (n := 1) ProjectivePlane.planeWeights
  (ProjectivePlane.lift 1) ProjectivePlane.planeData (by decide)
  ProjectivePlane.plane_parameter_regular 1 (by decide)
  (ProjectivePlane.plane_rotation_regular zero_lt_one)
#print axioms centralFibreEquiv_basis
#print axioms theorem21_projective
#print axioms ProjectivePlane.embedding17
#print axioms puncturedProductIso
#print axioms theorem21_family
#print axioms ProjectivePlane.planeCoordinate_product
#print axioms centralTorusAction
#print axioms centralTorusAction_assoc
#print axioms centralTorusAction_extends
#print axioms theorem21_toric
#print axioms mem_pairSemiInvariants_iff_points
#print axioms Scaled.embedding_transition
#print axioms Twist.gluing
#print axioms Twist.sectionEquiv
#print axioms family_polarisation
#print axioms theorem21
#print axioms ProjectivePlane.planeCoordinate_coaction
#print axioms reducedForm_lifts
#print axioms pair_level_orbit
#print axioms centralPairForm_integrableOn
#print axioms remark32
#print axioms radialProduct_pullback
#print axioms radialProduct_levels
#print axioms ProjectivePlane.barycentre_form_zero
#print axioms Hopf.quotient_smooth_iff
#print axioms Hopf.central_pairing
#print axioms Hopf.centralReduction
#print axioms Hopf.centralLine_area
#print axioms ProjectivePlane.barycentre_reduction
#print axioms ProjectivePlane.outer_reduction
#print axioms Transport.upstairsSubmersion
#print axioms Transport.jointSubmersion
#print axioms Transport.joint_local_section
#print axioms Transport.regularFamily
#print axioms Transport.regularLevel_iff_rank
#print axioms Transport.regularFamily_of_rank_at_one
#print axioms ProjectivePlane.edge_local_section
#print axioms Transport.inducedKahler
#print axioms Transport.gradientHamiltonian_identities
#print axioms Transport.gradientHamiltonianAt
#print axioms Transport.regular_field_bounds
#print axioms Transport.regularGradientTransport
#print axioms Transport.regularLocusHomeomorph
#print axioms ProjectivePlane.edge_transport
#print axioms Transport.localSmoothODE
#print axioms Transport.SmoothTransportAt.symplectic
#print axioms Transport.regularEndpoint_symplectic
#print axioms Transport.regularEndpoint_symm_symplectic
#print axioms Transport.regularLocus_symplectic
#print axioms Transport.regularEndpoint_pullback
#print axioms Transport.regularLocus_pullback
#print axioms ProjectivePlane.edge_symplectic
#print axioms Transport.central_joint_free
#print axioms Transport.original_joint_free
#print axioms Transport.central_projection_split
#print axioms Transport.source_projection_split
#print axioms Transport.sourcePresentation_pullback
#print axioms Transport.regularReducedTransport
#print axioms ProjectivePlane.barycentre_descent
#print axioms ProjectivePlane.outer_descent
#print axioms ProjectivePlane.edge_source_presentation
#print axioms Hopf.model_toric
#print axioms Transport.reducedMoments_range
#print axioms Transport.commonMoments_smooth
#print axioms Transport.commonMoments_range
#print axioms Transport.regularIntegrableSystem
#print axioms Transport.affineMoments_range
#print axioms Transport.veroneseWeight_iff_regular_image
#print axioms ProjectivePlane.edge_source_moments
#print axioms Transport.GradientRate.integral_speed
#print axioms Transport.uniformGradient_of_local
#print axioms Transport.SpeedBound.flat_variation
#print axioms Transport.family_gradient_inequality
#print axioms Transport.positive_moments
#print axioms Transport.continuous_extension
#print axioms Transport.regularPaths_uniform
#print axioms Transport.regularPaths_joint
#print axioms Transport.CutFlow.onto_of_dense
#print axioms Transport.CutFlow.descends
#print axioms Transport.outer_quotient_onto
#print axioms Transport.wallRank_iff_product
#print axioms Transport.arrangement_wallRank
#print axioms Transport.wallField_smooth
#print axioms Transport.cutFlow_exists
#print axioms Transport.CutFlow.positive_homeomorph
#print axioms Transport.central_arc
#print axioms Transport.CutFlow.central_onto
#print axioms Transport.cut_transport
#print axioms Transport.CutTransport.polytope
#print axioms Transport.CutTransport.veronese_iff
#print axioms Transport.CutTransport.sourceInterior_dense
#print axioms Transport.CutTransport.polytope_section
#print axioms Transport.CutTransport.generators
#print axioms Transport.source_isotropic
#print axioms Transport.regularTurn_pullback
#print axioms Transport.sourceTorus_free
#print axioms Transport.theorem31_split
#print axioms Transport.theorem31_arrangement
#print axioms Transport.CutWeights.unique_orbit
#print axioms Transport.CutWeights.git_iff_closures
#print axioms Transport.FibreComparison.git_mk
#print axioms Transport.FibreComparison.fibre
#print axioms Transport.FibreComparison.total
#print axioms Transport.FibreComparison.toric
#print axioms Transport.theorem31_git
#print axioms Transport.theorem31_proj
#print axioms Transport.regular_comparison
#print axioms Transport.quotientForm_comp
#print axioms Transport.cut_radical_iff
#print axioms Transport.nondegenerate_proj
#print axioms Transport.projected_reductions
#print axioms Transport.CutTransport.symplectic_proj
#print axioms Transport.theorem31_symplectic
#print axioms Transport.OrbitAtlas.independent
#print axioms Transport.regular_cut_atlas
#print axioms Transport.cut_sections
#print axioms Transport.symplectic_atlas
#print axioms Transport.fibre_atlas
#print axioms Transport.chart_comparison
#print axioms Transport.atlas_endpoint
#print axioms Transport.theorem31_atlas
#print axioms Transport.tangent_glue
#print axioms Transport.SmoothCoefficients.exterior_pull
#print axioms Transport.SmoothCoefficients.exterior_twice
#print axioms Transport.TangentSymplectic.duality
#print axioms Transport.SymplecticAtlas.intrinsic
#print axioms Transport.OrbitAtlas.unique_reduction
#print axioms Transport.fibre_symplectic
#print axioms Transport.TangentSymplectic.field_smooth
#print axioms Transport.CutTransport.moment_bracket
#print axioms Transport.CutTransport.moments_onto
#print axioms Transport.CutTransport.generates_moments
#print axioms Transport.theorem31_intrinsic
#print axioms Transport.hyperLie_weights
#print axioms Transport.hyperDualEquiv
#print axioms Transport.hyperMoment_rank_iff
#print axioms Transport.hyperDualRegular_iff_simple
#print axioms Transport.HyperDualRegular.wallRank
#print axioms Transport.PartIIData.axis
#print axioms Transport.rotationQuotientRegular_iff
#print axioms Transport.HyperDualRegular.cut_iff
#print axioms Transport.originalCutLevel_iff
#print axioms Transport.CombinedCutRegular.isotropy
#print axioms Transport.CombinedCutRegular.finite_family_stabiliser
#print axioms Transport.hyperVertical_tangent
#print axioms Transport.originalVertical_tangent
#print axioms Transport.residualDifferential_onto_iff
#print axioms Transport.residualMoment_image
#print axioms Transport.corePoint_inward
#print axioms Transport.residual_section
#print axioms Transport.originalResidualRegular_iff
#print axioms Transport.PartIIData.residual_iff
#print axioms Transport.PartIIData.family_iff
#print axioms Transport.PartIIData.regularCut_iff
#print axioms Transport.residual_submersion
#print axioms Transport.fibre_residual
#print axioms Transport.theorem31_geometric
#print axioms Transport.SliceAction.slice_returns
#print axioms Transport.finite_slice
#print axioms Transport.FiniteSlice.quotientModel
#print axioms Transport.FiniteSlice.coordStabiliserEquiv
#print axioms Transport.FiniteSlice.changeCoord_comp
#print axioms Transport.SliceOrbifold.transition
#print axioms Transport.FiniteSlice.liftAt_iff_at
#print axioms Transport.FiniteSlice.quotientTangentEquiv
#print axioms Transport.stageMk_eq
#print axioms Transport.stageStab_exact
#print axioms Transport.hyperOrbifold
#print axioms Transport.intermediateOrbifold
#print axioms Transport.stageOrbifold
#print axioms Transport.reductionInStages
#print axioms Transport.secondStage_equivariant
#print axioms Transport.secondStage_submersion
#print axioms Transport.levelRotate_smooth
#print axioms Transport.secondStage_lift
#print axioms Transport.stagedCutHomeo
#print axioms Transport.stagedCutHomeo_lift
#print axioms Transport.stageTangentEquiv
#print axioms Transport.hyperChartTangent
#print axioms Transport.intermediateChartTangent
#print axioms Transport.stageChartTangent
#print axioms Transport.stagedResidualMoment_chart
#print axioms Transport.stageChartResidual_fderiv
#print axioms Transport.stageChartRegular_iff
#print axioms Transport.staged_smooth_iff
#print axioms Transport.staged_symplectic
#print axioms Transport.theorem31_stages
#print axioms ProjectivePlane.planeData
#print axioms ProjectivePlane.plane_parameter_regular
#print axioms ProjectivePlane.plane_rotation_regular
#print axioms ProjectivePlane.plane_residual_tests
#print axioms ProjectivePlane.plane_critical_attained
```
