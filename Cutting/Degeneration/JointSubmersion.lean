module

public import Cutting.Degeneration.JointRank
public import Cutting.Degeneration.RegularNormal
public import Cutting.Degeneration.TransportCompact
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Return the submersion charts to the original metric coordinates

The graph variable (q,v) was useful for computing the rank. It is
a smooth function of (τ,z,w,U,y) on the family. We remove it before
constructing the atlas on the actual joint level.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d : ℝ}

variable {R : (ι → ℂ) →L[ℂ] Axis κ}

omit [Fintype ι] [Fintype κ] in
/-- The graph constraint in the second slot is precisely (1-τ)v = τU. -/
theorem link_zero_iff (x : Graph ι κ) :
    link x = 0 ↔ (1 - x.1.1) • x.2.2 = x.1.1 • x.1.2.2.2.1 := by
  rw [link, sub_eq_zero, smul_add, sub_smul, one_smul, sub_eq_iff_eq_add']

def graphJoint (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (d : ℝ) : Set (Graph ι κ) :=
  {x | (systemMap L x).1 = (0, 0, ℓ, d)}

theorem graphJoint_iff (x : Graph ι κ) :
    x ∈ graphJoint L ℓ d ↔
    products x.1 = L x.2 ∧ link x = 0 ∧ balance x.1 = ℓ ∧ amount x.1 = d := by
  change (products x.1 - L x.2, link x, balance x.1, amount x.1) = (0, 0, ℓ, d) ↔ _
  simp only [Prod.mk.injEq, sub_eq_zero]

theorem attach_joint (hR : Function.LeftInverse R L) {a : Ambient ι κ} (ha : a ∈ joint L ℓ d) :
    attach R a ∈ graphJoint L ℓ d :=
  (graphJoint_iff _).mpr ⟨(recover hR ha.1).1, (link_zero_iff _).mpr (recover hR ha.1).2, ha.2⟩

theorem forget_joint (hR : Function.LeftInverse R L) {x : Graph ι κ}
    (hx : x ∈ graphJoint L ℓ d) : x.1 ∈ joint L ℓ d ∧ attach R x.1 = x := by
  obtain ⟨hp, ht, hm⟩ := (graphJoint_iff x).mp hx
  exact ⟨⟨⟨x.2, hp, (link_zero_iff x).mp ht⟩, hm⟩,
    Prod.ext rfl ((congrArg R hp).trans (hR x.2))⟩

theorem forget_slice (hR : Function.LeftInverse R L) {a : Ambient ι κ} {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (hs : NormalSlice (attach R a) (graphJoint L ℓ d) (fun x => x.1.1) K) :
    NormalSlice a (joint L ℓ d) Prod.fst K := by
  obtain ⟨U, D, f, k, ho, hx, hd, hf, hk, hπ, hF, hK, hleft, hright⟩ := hs
  have hi := (attach_smooth R).restrict_scalars ℝ
  have hI : Set.MapsTo (attach R) (attach R ⁻¹' U ∩ joint L ℓ d) (U ∩ graphJoint L ℓ d) :=
    fun _ hy => ⟨hy.1, attach_joint hR hy.2⟩
  refine ⟨attach R ⁻¹' U, D, f ∘ attach R, Prod.fst ∘ k, ho.preimage hi.continuous,
    hx, hd, hf.comp hi.contDiffOn (fun _ h => h), hk.fst, fun y hy => hπ _ hy,
    hF.comp hI, ?_, ?_, ?_⟩
  · intro t ht
    have hr := forget_joint hR (hK ht).2
    exact ⟨show attach R (k t).1 ∈ U by rw [hr.2]; exact (hK ht).1, hr.1⟩
  · intro y hy
    exact congrArg Prod.fst (hleft (hI hy))
  · intro t ht
    exact (congrArg f (forget_joint hR (hK ht).2).2).trans (hright ht)

/-- Vertical real dimension upstairs, before taking any compact quotient. -/
def verticalDim (ι κ : Type*) [Fintype ι] [Fintype κ] : ℕ :=
  Fintype.card ι + 2 * Fintype.card κ + 3

theorem vertical_rank (D : Graph ι κ →L[ℝ] (Equations ι κ × ℂ)) (hs : Function.Surjective D) :
    Module.finrank ℝ D.ker = verticalDim ι κ := by
  have h := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h
  apply Nat.add_left_cancel (n := Module.finrank ℝ (Equations ι κ × ℂ))
  rw [h]
  simp [Equations, Graph, Ambient, Axis, Module.finrank_prod,
    Module.finrank_pi_fintype, Complex.finrank_real_complex, verticalDim]
  omega

theorem joint_slice (hR : Function.LeftInverse R L) (h : RegularLevel ℓ d)
    {a : Ambient ι κ} (ha : a ∈ joint L ℓ d) :
    let D := fderiv ℝ (systemMap L) (attach R a)
    Module.finrank ℝ D.ker = verticalDim ι κ ∧ NormalSlice a (joint L ℓ d) Prod.fst D.ker := by
  have hg := attach_joint hR ha
  obtain ⟨he, ht, _⟩ := (graphJoint_iff _).mp hg
  have hs := joint_surjective (x := attach R a) h ha he ht
  have hn := regularSlice (systemMap_smooth L) (attach R a) hs
  have hm : (systemMap L (attach R a)).1 = (0, 0, ℓ, d) := hg
  rw [hm] at hn
  exact ⟨vertical_rank _ hs, forget_slice hR hn⟩

end Cutting.Degeneration.Transport

/-!
## Submersion on the joint real moment level

The parameter is still complex, viewed as a two-dimensional real
space. Both endpoints have open neighbourhoods, since we restrict the
parameter to the closed real interval only after constructing the atlas.
-/

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open scoped Manifold
open Filter Topology
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d : ℝ}

abbrev JointModel (ι κ : Type*) [Fintype ι] [Fintype κ] :=
  ℂ × (Fin (verticalDim ι κ) → ℝ)

/-- The joint level itself admits a smooth structure in its subspace
topology, with smooth inclusion and a submersion to the full parameter plane. -/
theorem jointSubmersion (hL : Function.Injective L) (h : RegularLevel ℓ d) :
    ∃ cs : ChartedSpace (JointModel ι κ) (joint L ℓ d), letI := cs
      IsManifold 𝓘(ℝ, JointModel ι κ) ∞ (joint L ℓ d) ∧
      Manifold.IsSubmersion 𝓘(ℝ, JointModel ι κ) 𝓘(ℝ, ℂ) ∞
        (fun a : joint L ℓ d => a.val.1) ∧
      ContMDiff 𝓘(ℝ, JointModel ι κ) 𝓘(ℝ, Ambient ι κ) ∞
        (Subtype.val : joint L ℓ d → Ambient ι κ) := by
  obtain ⟨R, hR⟩ := decoder_exists hL
  apply normalAtlas (joint L ℓ d) Prod.fst (verticalDim ι κ)
  intro a ha
  exact ⟨(fderiv ℝ (systemMap L) (attach R a)).ker, inferInstance, inferInstance,
    inferInstance, joint_slice hR h ha⟩

/-- A local right inverse through each prescribed point, staying on
the actual level. Its derivative lifts every complex velocity. -/
theorem joint_local_section (hL : Function.Injective L) (h : RegularLevel ℓ d)
    {a : Ambient ι κ} (ha : a ∈ joint L ℓ d) :
    ∃ (D : Set ℂ) (σ : ℂ → Ambient ι κ), IsOpen D ∧ a.1 ∈ D ∧
      ContDiffOn ℝ ∞ σ D ∧ σ a.1 = a ∧ Set.MapsTo σ D (joint L ℓ d) ∧
      (∀ t ∈ D, (σ t).1 = t) ∧ ∀ t ∈ D, ∀ u, (fderiv ℝ σ t u).1 = u := by
  obtain ⟨R, hR⟩ := decoder_exists hL
  obtain ⟨D, σ, ho, hx, hd, he, hm, hp⟩ := (joint_slice hR h ha).2.localSection ha
  refine ⟨D, σ, ho, hx, hd, he, hm, hp, ?_⟩
  intro t ht u
  have hs := ((hd.contDiffAt (ho.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.fst
  have hi : (fun w => (σ w).1) =ᶠ[𝓝 t] id :=
    Filter.eventually_of_mem (ho.mem_nhds ht) fun w hw => hp w hw
  exact DFunLike.congr_fun ((hs.congr_of_eventuallyEq hi.symm).unique (hasFDerivAt_id _)) u

end Cutting.Degeneration.Transport
