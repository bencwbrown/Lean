module

public import Cutting.Degeneration.InteriorSection
public import Cutting.Degeneration.CutPolytopeImage
import Cutting.Degeneration.RegularCutHomeo
import Cutting.Degeneration.RegularPullback

/-!
# Local right inverses on the original cut

The inverse regular transport acts smoothly along a family whose
balance varies. Apply it to the central section and use agreement with
the global endpoint. In the affine case we can then prescribe directly
the residual label and every tail moment in polytope order.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Filter Topology Set

variable [Nonempty ι]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ} {c : ι → ℂ}
variable {F : ℝ → cutLocus L A d 1 → Ambient ι κ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
variable {b : E → ι → ℝ} {k : E → Option κ → ℝ}

/-- Through the specified source point, realise any smooth variations
of the tail moments and allowed balances. -/
theorem CutFlow.interior_section (H : CutFlow L A d F) (hL : Function.Injective L)
    (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0) (x : cutLocus L A d 1)
    (hx : (H.toCentral hL haxis hc x).val ∈ centralInterior L A d)
    (hb : ContDiff ℝ ∞ b) (hk : ContDiff ℝ ∞ k)
    (ha : ∀ t, b t ∈ A) (hb₀ : b u = balance (H.toCentral hL haxis hc x).val)
    (hk₀ : k u = tailMoment (H.toCentral hL haxis hc x).val) :
    ∃ g : E → cutLocus L A d 1, g u = x ∧
      (∀ t, (H.toCentral hL haxis hc (g t)).val ∈ centralInterior L A d) ∧
      ∀ᶠ t in 𝓝 u, ContDiffAt ℝ ∞ (fun y => (g y).val) t ∧
        balance (H.toCentral hL haxis hc (g t)).val = b t ∧
        tailMoment (H.toCentral hL haxis hc (g t)).val = k t := by
  obtain ⟨s,hs₀,hs,hs'⟩ := Transport.interior_section _ hx hb hk ha hb₀ hk₀
  let a := fun t => (⟨(s t).val,(s t).property.1⟩ : levelAt L (balance (s t).val) d 0)
  let g := fun t => cutInclusion (s t).property.2
    ((regularEndpoint hL (hs t).2.1).symm (a t))
  have hg (t) : H.toCentral hL haxis hc (g t) = s t := by
    let e := regularEndpoint hL (hs t).2.1
    have he := H.positive.agrees hL (hs t).2.1 (g t) (e.symm (a t)) (H.start _)
    exact Subtype.ext (he.trans (congrArg Subtype.val (e.apply_symm_apply (a t))))
  have hr : RegularLevel (balance x.val) d := by
    rw [← (H.preserves hL haxis hc x).1]
    exact hx.2.1
  refine ⟨g,H.toCentral_injective_regular hL haxis hc hr ((hg u).trans hs₀),
    fun t => by rw [hg]; exact hs t,?_⟩
  let q := fun t => (⟨(s t).val,(s t).property.1,(hs t).2.1⟩ : regularLocus L d 0)
  filter_upwards [hs'] with t ht
  rw [hg]
  exact ⟨(regularLocus_pullback hL d (s := 0) (r := 1) ⟨le_rfl,zero_le_one⟩
    ⟨zero_le_one,le_rfl⟩ q ht.1).1,ht.2⟩

end Cutting.Degeneration.Transport

namespace Cutting.Degeneration.Transport

open Filter Topology

variable {ι σ : Type} [Fintype ι] [Nonempty ι] [Fintype σ] {n : ℕ}
variable {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)} (lam : ι → ℤ) (hU : Function.Injective U)
variable {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {d : ℝ} {c : ι → ℂ}
variable {hL : Function.Injective L} {haxis : L (1,0) = c} {hc : ∀ i, c i ≠ 0}
variable {K : Subgroup (ι → Circle)}
variable {F : ℝ → cutLocus L (affineBalances U lam) d 1 → Ambient ι (Fin n)}
variable {H : CutFlow L (affineBalances U lam) d F}
variable {f : CutOrbit L (affineBalances U lam) d 1 K → CutOrbit L (affineBalances U lam) d 0 K}

/-- A smooth family of source representatives through x whose moment
map in the full polytope coordinates is locally the identity. -/
theorem CutTransport.polytope_section (h : CutTransport hL haxis hc K H f)
    (x : cutLocus L (affineBalances U lam) d 1)
    (hx : (H.toCentral hL haxis hc x).val ∈ centralInterior L (affineBalances U lam) d) :
    let M := fun z => polytopeCoordinates lam hU
      (cutMomentMap L (affineBalances U lam) d K (f (cutMk K z)))
    ∃ g : ((σ → ℝ) × (Fin (n+1) → ℝ)) → cutLocus L (affineBalances U lam) d 1,
      g (M x) = x ∧ ∀ᶠ t in 𝓝 (M x), ContDiffAt ℝ ∞ (fun u => (g u).val) t ∧ M (g t) = t := by
  intro M
  let b := fun t : (σ → ℝ) × (Fin (n+1) → ℝ) => fun i => U t.1 i + (lam i : ℝ)
  let k := fun t : (σ → ℝ) × (Fin (n+1) → ℝ) => fun j => t.2 ((finSuccEquiv n).symm j)
  have hb : ContDiff ℝ ∞ b :=
    (U.toContinuousLinearMap.contDiff.comp contDiff_fst).add contDiff_const
  have hk : ContDiff ℝ ∞ k := by unfold k; fun_prop
  have hm (z) : M z = polytopeCoordinates lam hU
      (balance (H.toCentral hL haxis hc z).val,tailMoment (H.toCentral hL haxis hc z).val) := by
    unfold M
    rw [h.represents,cutMomentMap_mk]
  have hb₀ : b (M x) = balance (H.toCentral hL haxis hc x).val := by
    rw [hm]
    obtain ⟨a,ha⟩ := (H.toCentral hL haxis hc x).property.2
    change (fun i => U a i + (lam i : ℝ)) = _ at ha
    simp only [b,polytopeCoordinates,← ha,residualLabel_apply]
  have hk₀ : k (M x) = tailMoment (H.toCentral hL haxis hc x).val := by
    rw [hm]
    funext j
    simp [k,polytopeCoordinates]
  obtain ⟨g,hg,_,hs⟩ := H.interior_section hL haxis hc x hx hb hk
    (fun t => ⟨t.1,rfl⟩) hb₀ hk₀
  refine ⟨g,hg,?_⟩
  filter_upwards [hs] with t ht
  refine ⟨ht.1,?_⟩
  rw [hm,ht.2.1,ht.2.2]
  exact Prod.ext (residualLabel_apply lam hU t.1) (funext fun j => by
    simp [polytopeCoordinates,k])

end Cutting.Degeneration.Transport

