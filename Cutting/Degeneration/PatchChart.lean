module

public import Cutting.Degeneration.OrbitAtlas
public import Cutting.Degeneration.OrbitPatch

/-!
# Chart on an open set of orbits

Read the coordinates from any nearby representative. Openness of
the projection gives continuity downstairs. A constant change of
representative lets us test smoothness on arbitrary smooth lifts.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E Q F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Set E} {π : S → Q} {A : Set Q} {a : S}

set_option maxHeartbeats 800000

theorem OrbitPatch.chart (P : OrbitPatch π A a F) (hc : Continuous π) (ho : IsOpenMap π)
    (move : ∀ p q : S, π p = π q → ∃ (g : S → S) (R : E →L[ℝ] E),
      g p = q ∧ (∀ b, (g b).val = R b.val) ∧ ∀ b, π (g b) = π b)
    (x : A) (hx : π a = x.val) :
    ∃ e : OpenPartialHomeomorph A F, x ∈ e.source ∧ OrbitChart π e := by
  classical
  let V := (Subtype.val : S → E) ⁻¹' P.V
  let B := π '' V
  have hv : IsOpen V := P.openV.preimage continuous_subtypeVal
  have hb : IsOpen B := ho V hv
  let C (b : Q) := if h : b ∈ B then P.read h.choose.val else 0
  have read (p : S) (h : p ∈ V) : C (π p) = P.read p.val := by
    have hm : π p ∈ B := ⟨p,h,rfl⟩
    simp only [C,dite_eq_left hm]
    exact P.same _ _ hm.choose_spec.1 h hm.choose_spec.2
  have hC : ContinuousOn C B := by
    rintro _ ⟨p,hp,rfl⟩
    have hh : ContinuousAt (C ∘ π) p :=
      (P.smooth.continuousOn.continuousAt (P.openV.mem_nhds hp)
        |>.comp continuous_subtypeVal.continuousAt).congr
          ((hv.eventually_mem hp).mono fun q hq => (read q hq).symm)
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt,← ho.map_nhds_eq (hc.continuousAt (x := p))]
    exact tendsto_map'_iff.mpr hh
  let k (z : F) : S := if hz : z ∈ P.D then ⟨P.lift z,(P.back hz).2⟩ else a
  have hk (z) (hz : z ∈ P.D) : (k z).val = P.lift z := by simp only [k,dite_eq_left hz]
  have hkv (z) (hz : z ∈ P.D) : k z ∈ V := by
    change (k z).val ∈ P.V
    rw [hk z hz]
    exact (P.back hz).1
  have hkr (z) : π (k z) ∈ A := by
    by_cases hz : z ∈ P.D
    · exact P.regular _ (hkv z hz)
    simp only [k,dite_eq_right hz,hx,x.property]
  let g := fun z => (⟨π (k z),hkr z⟩ : A)
  have hks : ContDiffOn ℝ ∞ (fun y => (k y).val) P.D := P.section_smooth.congr hk
  have hkc : ContinuousOn k P.D :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hks.continuousOn
  have hf (p : S) (hp : p ∈ V) : π (k (P.read p.val)) = π p :=
    (congrArg π (Subtype.ext (hk _ (P.forward p hp)))).trans (P.left p hp)
  let e : OpenPartialHomeomorph A F :=
    { toFun := C ∘ Subtype.val
      invFun := g
      source := Subtype.val ⁻¹' B
      target := P.D
      map_source' := by
        rintro b ⟨p,hp,he⟩
        change C b.val ∈ P.D
        rw [← he,read p hp]
        exact P.forward p hp
      map_target' := fun z hz => ⟨k z,hkv z hz,rfl⟩
      left_inv' := by
        rintro b ⟨p,hp,he⟩
        apply Subtype.ext
        change π (k (C b.val)) = b.val
        rw [← he,read p hp,hf p hp]
      right_inv' := by
        intro z hz
        change C (π (k z)) = z
        rw [read _ (hkv z hz),hk z hz,P.right hz]
      open_source := hb.preimage continuous_subtypeVal
      open_target := P.openD
      continuousOn_toFun := hC.comp continuous_subtypeVal.continuousOn (fun _ h => h)
      continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        (hc.comp_continuousOn hkc) }
  refine ⟨e,⟨a,P.base,hx⟩,?_,?_⟩
  · intro Y _ _ f z h hz
    obtain ⟨q,hq,hq'⟩ := h
    obtain ⟨p,hp,he⟩ := hz
    obtain ⟨γ,R,hγ,hR,hπ⟩ := move (p z) q (he.self_of_nhds.trans hq'.symm)
    have hm : ContDiffAt ℝ ∞ (fun y => (γ (p y)).val) z := by
      simp only [hR]
      exact R.contDiff.contDiffAt.comp z hp
    have hs : (γ (p z)).val ∈ P.V := by rw [hγ]; exact hq
    apply ((P.smooth.contDiffAt (P.openV.mem_nhds hs)).comp z hm).congr_of_eventuallyEq
    filter_upwards [hm.continuousAt.eventually (P.openV.eventually_mem hs),he] with y hy hey
    change C (f y).val = P.read (γ (p y)).val
    rw [← hey,← hπ (p y)]
    exact read _ hy
  intro z hz
  exact ⟨k,hks.contDiffAt (P.openD.mem_nhds hz),Eventually.of_forall fun _ => rfl⟩

end Cutting.Degeneration.Transport
