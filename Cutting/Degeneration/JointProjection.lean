module

public import Cutting.Degeneration.JointCoordinates
public import Cutting.Degeneration.JointSection
public import Cutting.Degeneration.JointOrbit
public import Cutting.Degeneration.PairReduction

/-!
# The pair quotient of the full central joint level

Forgetting pair phases gives a point of the last circle level. The
section restores representatives with the prescribed moments. This
recovers the full joint orbit even at q = 0.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology
namespace Cutting.Degeneration.Transport

open Hopf Cutting.Hypertoric

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d s : ℝ} {c : ι → ℂ}

variable (hL : Function.Injective L) (h : RegularLevel ℓ d) (haxis : L (1,0) = c)

/-- Retain (q,y,U) on the central level. -/
def jointForget (hL : Function.Injective L) (h : RegularLevel ℓ d) (haxis : L (1,0) = c)
    (a : levelAt L ℓ d 0) : centralLevel (Option κ) ℓ c d :=
  ⟨jointCoords hL a.val, joint_central_mem h a _ (jointCoords_product hL haxis a)
    rfl (fun _ => rfl)⟩

theorem continuous_jointForget : Continuous (jointForget hL h haxis) :=
  continuous_induced_rng.mpr ((jointCoords_smooth hL).continuous.comp continuous_subtypeVal)

theorem jointForget_section (p : centralLevel (Option κ) ℓ c d) :
    jointForget hL h haxis (jointSection h haxis p) = p := by
  let a := jointSection h haxis p
  have hp : products a.val = L (p.val.1 • ((1,0) : Axis κ)) := by
    rw [map_smul, haxis]
    funext i
    exact (section_product (h.2 i) (c i) p.val.1).trans (mul_comm _ _)
  have he := (decoder_exists hL).choose_spec (p.val.1 • ((1,0) : Axis κ))
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun j => ?_)
  · change ((decoder_exists hL).choose (products a.val)).1 = p.val.1
    rw [hp, he, Prod.smul_fst, smul_eq_mul, mul_one]
  · cases j <;> rfl

theorem jointMk_section_forget (a : levelAt L ℓ d 0) :
    jointMk (jointSection h haxis (jointForget hL h haxis a)) = jointMk a := by
  obtain ⟨r,hr⟩ := (pair_level_orbit h.2
    (fun i => congrFun a.property.1.2.1 i) (jointCoords_product hL haxis a)).exists
  apply (jointMk_eq _ _).mpr
  refine ⟨r,1,fun i => (hr i).1, map_one _, ?_⟩
  refine Prod.ext (Complex.ofReal_zero.symm.trans a.property.2.symm)
    (Prod.ext (funext fun i => (hr i).2.1.symm) (Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)))
  · have he := (hr i).2.2.symm
    rw [← one_div] at he
    exact he
  · exact one_smul ℂ a.val.2.2.2.1
  · exact one_smul ℂ a.val.2.2.2.2

/-- Two representatives are in one full orbit exactly when their
images differ by a single common phase. -/
theorem jointMk_iff_phase (a b : levelAt L ℓ d 0) :
    jointMk a = jointMk b ↔
      Phase (jointForget hL h haxis a).val (jointForget hL h haxis b).val := by
  constructor
  · intro he
    obtain ⟨r,γ,hr,hγ,hab⟩ := (jointMk_eq a b).mp he
    refine ⟨γ,hγ,?_⟩
    change γ • jointCoords hL a.val = jointCoords hL b.val
    rw [← hab, jointCoords_rotate hL hr]
  rintro ⟨γ,hγ,hp⟩
  have h1 : ∀ i : ι, Complex.normSq ((fun _ => 1 : ι → ℂ) i) = 1 :=
    fun _ => map_one _
  let a' := rotateLevel h1 hγ hγ a
  have he : jointForget hL h haxis a' = jointForget hL h haxis b :=
    Subtype.ext ((jointCoords_rotate hL h1 γ a.val).trans hp)
  have hr : jointMk a = jointMk a' := (jointMk_eq _ _).mpr ⟨_,γ,h1,hγ,rfl⟩
  exact hr.trans ((jointMk_section_forget hL h haxis a').symm.trans
    ((congrArg (jointMk ∘ jointSection h haxis) he).trans (jointMk_section_forget hL h haxis b)))

end Cutting.Degeneration.Transport
