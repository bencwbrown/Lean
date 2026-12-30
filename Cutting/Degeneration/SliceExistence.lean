module

public import Cutting.Degeneration.FiniteSlice

/-!
# Construction of the local uniformising slice

An affine equation cuts out the required complement to the orbit
inside the level. Shrink its coordinate neighbourhood equivariantly
under the finite stabiliser. The normalisation need only map points
sufficiently near the slice back into this smaller neighbourhood.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E A G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CommGroup G] [TopologicalSpace G]

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {R : SliceAction E A G} {Z : Set E} {p q : Z} {m : ℕ}

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ E]
  [IsTopologicalGroup G] [CompactSpace G]
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem finite_slice (R : SliceAction E A G) (Z : Set E) (p : Z) (m : ℕ)
    (F : E → H) (hs : ContDiff ℝ ∞ F)
    (hz : ∀ x, x ∈ Z ↔ F x = F p.val)
    (hinv : ∀ g, MapsTo (R.act g) Z Z)
    (ho : Function.Surjective (fderiv ℝ F p.val))
    (hf : Finite (R.stabiliser p.val))
    (hi : Function.Injective (R.velocity p.val))
    (hk : ∀ a, fderiv ℝ F p.val (R.velocity p.val a) = 0)
    (hd : ∀ B : E →L[ℝ] A, Function.Surjective
      (fderiv ℝ (fun x => (F x,B x)) p.val) →
      Module.finrank ℝ (fderiv ℝ (fun x => (F x,B x)) p.val).ker = m) :
    Nonempty (FiniteSlice R Z p m) := by
  classical
  obtain ⟨B,hB,hB'⟩ := R.observation p.val hi
  let J := fun x => (F x,B x)
  have hJ : Function.Surjective (fderiv ℝ J p.val) :=
    slice_surjective F p.val B (R.velocity p.val) (hs.differentiable (by simp) _) ho hk hB
  obtain ⟨V,hV,hp,hchart⟩ :=
    slice_domain J p.val (hs.prodMk B.contDiff) hJ (hd B hJ)
  have h0 (x : E) : R.act (R.exp 0) x = x := by rw [R.exp_zero,R.one]
  obtain ⟨u,_,hu,hu',hu''⟩ := slice_normal (fun a => R.act (R.exp a)) R.smooth h0 p.val B hB
  obtain ⟨N,hN,hret⟩ := R.slice_returns p.val B hB' u hu''
  have hfix : ∀ᶠ x in 𝓝 p.val, B x = B p.val → u x = 0 := by
    have hc : Continuous (fun x : E => ((0 : A),x)) := continuous_const.prodMk continuous_id
    filter_upwards [(hc.continuousAt (x := p.val)).eventually hu''] with x hx
    exact fun h => hx ((congrArg B (h0 x)).trans h)
  obtain ⟨O,hO,hop,hpo⟩ := mem_nhds_iff.mp
    (inter_mem (hV.mem_nhds hp) (inter_mem hN (hu.and (hu'.and hfix))))
  let U := ⋂ g : R.stabiliser p.val, R.act g.val ⁻¹' O
  have hU : IsOpen U := isOpen_iInter_of_finite fun g => hop.preimage (R.act g.val).continuous
  have hsub : U ⊆ O := by
    intro x hx
    have h : R.act 1 x ∈ O := mem_iInter.mp hx 1
    rwa [R.one] at h
  let P := U ∩ {x | J x = J p.val}
  have hmem (x : E) : x ∈ P ↔ x ∈ U ∧ x ∈ Z ∧ B x = B p.val := by
    simp only [P,mem_inter_iff,mem_ofPred_eq,J,Prod.mk.injEq,hz]
  obtain ⟨c⟩ := hchart U hU (fun _ hx => (hO (hsub hx)).1)
  have hzero (x : E) (hx : x ∈ P) : u x = 0 :=
    (hO (hsub hx.1)).2.2.2.2 ((hmem x).mp hx).2.2
  refine ⟨⟨P,?_,fun x h => ((hmem x).mp h).2.1,c,hf,?_,?_,u,?_,hzero,?_⟩⟩
  · refine ⟨mem_iInter.mpr fun g => ?_,rfl⟩
    change R.act g.val p.val ∈ O
    rwa [show R.act g.val p.val = p.val from g.property]
  · intro g hg x hx
    obtain ⟨h₁,h₂,h₃⟩ := (hmem x).mp hx
    refine (hmem _).mpr ⟨mem_iInter.mpr fun k => ?_,hinv g h₂,(hB' g hg x).trans h₃⟩
    change R.act k.val (R.act g x) ∈ O
    rw [← R.mul]
    exact mem_iInter.mp h₁ (k * ⟨g,hg⟩)
  · intro x hx g hg
    exact hret x (hO (hsub hx.1)).2.1 _ (hO (hsub hg.1)).2.1
      ((hmem x).mp hx).2.2 ((hmem _).mp hg).2.2 g rfl
  · exact fun _ hx => (hO (hsub hx.1)).2.2.1
  intro x hx
  have hu₀ : ContDiffAt ℝ ∞ u x := (hO (hsub hx.1)).2.2.1
  have hc : ContDiffAt ℝ ∞ (fun y => R.act (R.exp (u y)) y) x :=
    R.smooth.contDiffAt.comp x (hu₀.prodMk contDiffAt_id)
  have hx' : R.act (R.exp (u x)) x ∈ U := by rw [hzero x hx,h0]; exact hx.1
  filter_upwards [hU.eventually_mem hx.1,
    hc.continuousAt.eventually (hU.eventually_mem hx')] with y hy hy'
  exact fun h => (hmem _).mpr ⟨hy',hinv _ h,(hO (hsub hy)).2.2.2.1⟩

end Cutting.Degeneration.Transport
