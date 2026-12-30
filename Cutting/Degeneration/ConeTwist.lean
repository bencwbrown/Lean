module

public import Cutting.Degeneration.TwistFractions
public import Cutting.Degeneration.LaurentGluing
public import Cutting.Degeneration.ConeNormal

/-!
# Global sections on the toric central fibre

The canonical map from forms to sections is linear over the base. To
prove surjectivity, represent each chart coordinate by a fraction. The
finite system of cone inequalities then recovers a common numerator.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration.Twist

set_option backward.isDefEq.respectTransparency false

variable {R A I : Type} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {N : ℕ}
  (f : I → 𝒜 N) (m : ℕ) {U V W : (Proj 𝒜).Opens}

open HomogeneousLocalization

/-- Constants on Proj come from degree zero via the open D₊(1). -/
def constants (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    R →+* Γ(Proj 𝒜, ⊤) :=
  (res (Proj.basicOpen_one 𝒜).ge).comp
    ((Proj.awayToSection 𝒜 1).hom.comp (chartScalars 𝒜 1))

abbrev baseModule : Module R (sections f m ⊤) :=
  Module.compHom (sections f m ⊤) (constants 𝒜)

/-- The homogeneous-section map is linear for the action by constants. -/
def ofFormLinear :
    letI := baseModule f m
    𝒜 (m * N) →ₗ[R] sections f m ⊤ :=
  letI := baseModule f m
  { toFun := ofForm f m
    map_add' := by
      intro a b
      apply global_ext
      intro i
      refine Subtype.ext (funext fun x => val_injective _ ?_)
      let d : x.val.asHomogeneousIdeal.toIdeal.primeCompl :=
        ⟨(f i).val ^ m, le_den (f i) m x.property⟩
      change Localization.mk (a.val + b.val) d =
        (HomogeneousLocalization.mk ⟨_, a, power (f i) m, d.property⟩ +
        HomogeneousLocalization.mk ⟨_, b, power (f i) m, d.property⟩ :
        HomogeneousLocalization 𝒜 x.val.asHomogeneousIdeal.toIdeal.primeCompl).val
      rw [val_add, val_mk, val_mk]
      change _ = Localization.mk a.val d + Localization.mk b.val d
      rw [Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [Submonoid.coe_mul]
      ring
    map_smul' := by
      intro r a
      apply global_ext
      intro i
      refine Subtype.ext (funext fun x => val_injective _ ?_)
      let d : x.val.asHomogeneousIdeal.toIdeal.primeCompl :=
        ⟨(f i).val ^ m, le_den (f i) m x.property⟩
      change Localization.mk (r • a.val) d =
        (fromZeroRingHom 𝒜 _ (algebraMap R (𝒜 0) r) *
          HomogeneousLocalization.mk ⟨_, a, power (f i) m, d.property⟩ :
          HomogeneousLocalization 𝒜 x.val.asHomogeneousIdeal.toIdeal.primeCompl).val
      rw [val_mul, val_mk]
      change _ = Localization.mk (algebraMap R A r) 1 * Localization.mk a.val d
      rw [Localization.mk_mul, one_mul, Algebra.smul_def] }

theorem ofForm_surjective [IsDomain A] (hn : 0 < N) (hf : ∀ i, (f i).val ≠ 0)
    (hglue : ∀ (k : I → ℕ) (a : ∀ i, 𝒜 (k i * N)),
      (∀ i j, (a i).val * (f i).val ^ m * (f j).val ^ k j =
        (a j).val * (f j).val ^ m * (f i).val ^ k i) →
      ∃ x : 𝒜 (m * N), ∀ i, x.val * (f i).val ^ k i = (a i).val * (f i).val ^ m) :
    Function.Surjective (ofForm f m) := by
  intro s
  obtain ⟨k, a, ha, hc⟩ := fractions_compatible f m hn hf s
  obtain ⟨x, hx⟩ := hglue k a hc
  refine ⟨x, global_ext f m (fun i => ?_)⟩
  rw [ha]
  exact ratio_eq_of_cross x _ _ _ (le_den (f i) m) _ (hx i)

def sectionEquiv (hb : Function.Bijective (ofForm f m)) :
    letI := baseModule f m
    𝒜 (m * N) ≃ₗ[R] sections f m ⊤ :=
  letI := baseModule f m
  LinearEquiv.ofBijective (ofFormLinear f m) hb

end Cutting.Degeneration.Twist

namespace Cutting.Degeneration

open Twist

variable {ι M : Type} [Fintype ι] [AddCommGroup M] (L : M →+ (ι → ℤ))
  (lam : ι → ℤ) (d : ℤ) (n : ℕ) (K : Type) [Field K]

/-- In every sufficiently divisible degree the homogeneous-section
map on the monomial charts is bijective for all powers. -/
theorem exists_cone_section_bijection (hL : Function.Injective L)
    (p : labelCone L lam d n) (hp : StrictLabel L lam d n p) :
    ∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, 0 < N → D ∣ N →
      ∀ m, Function.Bijective (ofForm (coneSectionMonomial L lam d n K N) m) := by
  let _ := labelCone_domain K L lam d n hL
  obtain ⟨D, hD, h⟩ := exists_cone_gluing_degree L lam d n p hp K
  refine ⟨D, hD, fun N hN hdiv m => ?_⟩
  obtain ⟨⟨i⟩, hg⟩ := h N hN hdiv
  have hf (j) : (coneSectionMonomial L lam d n K N j).val ≠ 0 :=
    AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
  exact ⟨ofForm_injective _ m hN i (hf i), ofForm_surjective _ m hN hf (hg m)⟩

end Cutting.Degeneration
