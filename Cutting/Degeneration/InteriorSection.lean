module

public import Cutting.Degeneration.InteriorSubmersion
import Cutting.Degeneration.RegularNormal
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A local section for the full list of moments

Keep the kernel coordinate of a normal chart fixed. Along the other
coordinates we keep the product equations, link, cutting value and time
fixed, leaving both the residual balance and the tail moments free.
The section can be pulled back along any smooth parametrisation of
the allowed balances.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem normal_lift {B D : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {g : B → D} {j : E → D} {x : B} {u : E}
    (hg : ContDiff ℝ ∞ g) (hs : Function.Surjective (fderiv ℝ g x))
    (hj : ContDiff ℝ ∞ j) (hu : j u = g x) :
    ∃ f : E → B, f u = x ∧ ∀ᶠ t in 𝓝 u, ContDiffAt ℝ ∞ f t ∧ g (f t) = j t := by
  obtain ⟨φ,hx,hφ,_,hi⟩ := regularNormal hg x hs
  let v := fun t => (j t,(φ x).2)
  have hv : ContDiff ℝ ∞ v := hj.prodMk contDiff_const
  have he : v u = φ x := Prod.ext (hu.trans (hφ _ hx).symm) rfl
  have hvu : v u ∈ φ.target := he.symm ▸ φ.map_source hx
  refine ⟨φ.symm ∘ v,(congrArg φ.symm he).trans (φ.left_inv hx),?_⟩
  filter_upwards [hv.continuous.continuousAt.eventually
    (φ.open_target.eventually_mem hvu)] with t ht
  exact ⟨(hi.contDiffAt (φ.open_target.mem_nhds ht)).comp t hv.contDiffAt,
    (hφ _ (φ.map_target ht)).symm.trans (congrArg Prod.fst (φ.right_inv ht))⟩

variable [Nonempty ι]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ} {u : E}
variable {b : E → ι → ℝ} {k : E → Option κ → ℝ}

/-- Local section through any representative. Outside its neighbourhood
of definition we can use the original point, giving a function into the
central cut whose values are all on the interior. -/
theorem interior_section (p : cutLocus L A d 0) (hp : p.val ∈ centralInterior L A d)
    (hb : ContDiff ℝ ∞ b) (hk : ContDiff ℝ ∞ k)
    (ha : ∀ t, b t ∈ A) (hb₀ : b u = balance p.val) (hk₀ : k u = tailMoment p.val) :
    ∃ g : E → cutLocus L A d 0, g u = p ∧
      (∀ t, (g t).val ∈ centralInterior L A d) ∧
      ∀ᶠ t in 𝓝 u, ContDiffAt ℝ ∞ (fun y => (g y).val) t ∧
        balance (g t).val = b t ∧ tailMoment (g t).val = k t := by
  classical
  obtain ⟨a,hp₁,hp₂⟩ := p.property.1.1.1
  let x : Graph ι κ := (p.val,a)
  have ht : link x = 0 := (link_zero_iff x).mpr hp₂
  have hD := interiorMap_surjective (x := x) hp hp₁ ht
  let j : E → (Equations ι κ × ℂ) × (Option κ → ℝ) :=
    fun t => (((0,0,b t,d),0),k t)
  have hj : ContDiff ℝ ∞ j := by unfold j; fun_prop
  have hu : j u = interiorMap L x := by
    have hgraph : x ∈ graphJoint L (balance p.val) d :=
      (graphJoint_iff _).mpr ⟨hp₁,ht,rfl,p.property.1.1.2.2⟩
    refine Prod.ext (Prod.ext ?_ ?_) hk₀
    · change (0,0,b u,d) = (systemMap L x).1
      rw [hb₀]
      exact Eq.symm hgraph
    · exact (p.property.1.2.trans Complex.ofReal_zero).symm
  obtain ⟨f,hf₀,hf⟩ := normal_lift (interiorMap_smooth L) hD hj hu
  obtain ⟨V,hV,hV'⟩ := centralInterior_open L A d
  have hv : (f u).1 ∈ V := by
    rw [hf₀]
    exact (show p.val ∈ cutLocus L A d 0 ∩ V from hV' ▸ hp).2
  have he : ∀ᶠ t in 𝓝 u, (f t).1 ∈ centralInterior L A d ∧
      balance (f t).1 = b t ∧ tailMoment (f t).1 = k t := by
    filter_upwards [hf,hf.self_of_nhds.1.continuousAt.fst.eventually
      (hV.eventually_mem hv)] with t ht' hv'
    have hgraph : f t ∈ graphJoint L (b t) d :=
      congrArg (fun y : (Equations ι κ × ℂ) × (Option κ → ℝ) => y.1.1) ht'.2
    obtain ⟨hprod,hlink,hbal,ham⟩ := (graphJoint_iff _).mp hgraph
    have htime : (f t).1.1 = 0 := congrArg (fun y : (Equations ι κ × ℂ) × (Option κ → ℝ) => y.1.2) ht'.2
    rw [hV']
    exact ⟨⟨⟨⟨⟨⟨(f t).2,hprod,(link_zero_iff _).mp hlink⟩,rfl,ham⟩,
      htime.trans Complex.ofReal_zero.symm⟩,hbal.symm ▸ ha t⟩,hv'⟩,
      hbal,congrArg Prod.snd ht'.2⟩
  let g := fun t => if h : (f t).1 ∈ centralInterior L A d then
      (⟨(f t).1,h.1⟩ : cutLocus L A d 0) else p
  have heq : (fun t => (g t).val) =ᶠ[𝓝 u] fun t => (f t).1 :=
    he.mono fun t h => by simp [g,h.1]
  refine ⟨g,Subtype.ext (heq.eq_of_nhds.trans (congrArg Prod.fst hf₀)),?_,?_⟩
  · intro t
    unfold g
    split
    · exact ‹(f t).1 ∈ centralInterior L A d›
    · exact hp
  filter_upwards [hf,he,heq.eventually_nhds] with t hf' he' ht'
  refine ⟨hf'.1.fst.congr_of_eventuallyEq ht',?_⟩
  have hgt : (g t).val = (f t).1 := ht'.self_of_nhds
  rw [hgt]
  exact he'.2

end Cutting.Degeneration.Transport

