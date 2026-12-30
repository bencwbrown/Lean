module

public import Cutting.Degeneration.CutTransport
public import Cutting.Degeneration.RegularTurn
public import Cutting.Degeneration.RegularCut

/-!
# Transport of regular plots before taking the quotient

A plot regular at a point stays in the regular locus near that point.
The already constructed transfer and its inverse preserve the ambient
form on this neighbourhood, even as the residual balance varies.
The endpoint formula identifies these plots with the given map on
the cut quotient.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d t : ℝ}
variable {K : Subgroup (ι → Circle)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}

private theorem regular_germ (K : Subgroup (ι → Circle)) (p : V → cutLocus L A d t)
    (hr : RegularLevel (balance (p x).val) d) (hp : ContDiffAt ℝ ∞ (fun y => (p y).val) x) :
    ∃ a : V → regularLocus L d t, (∀ y, balance (a y).val ∈ A) ∧
      (fun y => (a y).val) =ᶠ[𝓝 x] fun y => (p y).val := by
  classical
  have hp' : ContinuousAt p x := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hp.continuousAt
  have he : ∀ᶠ y in 𝓝 x, RegularLevel (balance (p y).val) d :=
    ((continuous_cutMk K).continuousAt.comp hp').eventually
      ((isOpen_regularCut L A d t K).eventually_mem
        (show cutMk K (p x) ∈ regularCut L A d t K from hr))
  let a (y : V) : regularLocus L d t :=
    if hy : RegularLevel (balance (p y).val) d then ⟨(p y).val,(p y).property.1,hy⟩
    else ⟨(p x).val,(p x).property.1,hr⟩
  refine ⟨a,?_,?_⟩
  · intro y
    unfold a
    split
    · exact (p y).property.2
    exact (p x).property.2
  filter_upwards [he] with y hy
  simp only [a,dite_eq_left hy]

variable [Nonempty ι]
variable {F : ℝ → cutLocus L A d 1 → Ambient ι κ} {c : ι → ℂ}
  {hL : Function.Injective L} {haxis : L (1,0) = c} {hc : ∀ i, c i ≠ 0}
  {H : CutFlow L A d F} {f : CutOrbit L A d 1 K → CutOrbit L A d 0 K}

private theorem CutTransport.transfer_eq (hf : CutTransport hL haxis hc K H f)
    (a : regularLocus L d 1) (p : cutLocus L A d 1) (q : cutLocus L A d 0)
    (hp : p.val = a.val) (hq : q.val = (transfer hL d a).val) :
    f (cutMk K p) = cutMk K q := by
  have hb : balance a.val ∈ A := by rw [← hp]; exact p.property.2
  let z : levelAt L (balance a.val) d 1 := ⟨a.val,a.property.1⟩
  have hz : p = cutInclusion hb z := Subtype.ext hp
  rw [hz,hf.represents]
  exact congrArg (cutMk K) (Subtype.ext ((hf.regular hb a.property.2 z).1.trans hq.symm))

theorem CutTransport.regular_plot (hf : CutTransport hL haxis hc K H f)
    (p : V → cutLocus L A d 1) (hr : RegularLevel (balance (p x).val) d)
    (hp : ContDiffAt ℝ ∞ (fun y => (p y).val) x) :
    ∃ q : V → cutLocus L A d 0, ContDiffAt ℝ ∞ (fun y => (q y).val) x ∧
      (∀ᶠ y in 𝓝 x, cutMk K (q y) = f (cutMk K (p y))) ∧
      ∀ u v : V, flatForm ι κ ![fderiv ℝ (fun y => (q y).val) x u,fderiv ℝ (fun y => (q y).val) x v] =
        flatForm ι κ ![fderiv ℝ (fun y => (p y).val) x u,fderiv ℝ (fun y => (p y).val) x v] := by
  obtain ⟨a,ha,he⟩ := regular_germ K p hr hp
  let q (y : V) : cutLocus L A d 0 := ⟨(transfer hL d (a y)).val,
    (transfer hL d (a y)).property.1, by rw [transfer_balance]; exact ha y⟩
  have hb := transfer_pullback hL d a (hp.congr_of_eventuallyEq he)
  refine ⟨q,hb.1,?_,?_⟩
  · filter_upwards [he] with y hy
    exact (hf.transfer_eq (a y) (p y) (q y) hy.symm rfl).symm
  intro u v
  rw [← he.fderiv_eq (𝕜 := ℝ)]
  exact hb.2 u v

theorem CutTransport.reverse_plot (hf : CutTransport hL haxis hc K H f)
    (p : V → cutLocus L A d 0) (hr : RegularLevel (balance (p x).val) d)
    (hp : ContDiffAt ℝ ∞ (fun y => (p y).val) x) :
    ∃ q : V → cutLocus L A d 1, ContDiffAt ℝ ∞ (fun y => (q y).val) x ∧
      (∀ᶠ y in 𝓝 x, f (cutMk K (q y)) = cutMk K (p y)) ∧
      ∀ u v : V, flatForm ι κ ![fderiv ℝ (fun y => (q y).val) x u,fderiv ℝ (fun y => (q y).val) x v] =
        flatForm ι κ ![fderiv ℝ (fun y => (p y).val) x u,fderiv ℝ (fun y => (p y).val) x v] := by
  obtain ⟨a,ha,he⟩ := regular_germ K p hr hp
  let b (y : V) := (transfer hL d).symm (a y)
  have hba (y : V) : transfer hL d (b y) = a y := (transfer hL d).apply_symm_apply _
  let q (y : V) : cutLocus L A d 1 := ⟨(b y).val,(b y).property.1,by
    rw [← transfer_balance hL d,hba]; exact ha y⟩
  have hb := transfer_symm_pullback hL d a (hp.congr_of_eventuallyEq he)
  refine ⟨q,hb.1,?_,?_⟩
  · filter_upwards [he] with y hy
    exact hf.transfer_eq (b y) (q y) (p y) rfl (by rw [hba]; exact hy.symm)
  intro u v
  rw [← he.fderiv_eq (𝕜 := ℝ)]
  exact hb.2 u v

end Cutting.Degeneration.Transport
