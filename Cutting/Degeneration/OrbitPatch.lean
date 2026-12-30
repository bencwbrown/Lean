module

public import Cutting.Degeneration.OrbitRetraction
public import Cutting.Degeneration.RetractChart

/-!
# Restricting slice coordinates to a quotient neighbourhood

A chart on the fixed locus of the normalisation gives coordinates
on all nearby representatives. Shrink its domain so the section
remains in the chosen ambient open set and over the regular locus.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E Q F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Set E} {π : S → Q} {A : Set Q} {a : S}

structure OrbitPatch (π : S → Q) (A : Set Q) (a : S) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  V : Set E
  D : Set F
  read : E → F
  lift : F → E
  base : a.val ∈ V
  openV : IsOpen V
  openD : IsOpen D
  smooth : ContDiffOn ℝ ∞ read V
  section_smooth : ContDiffOn ℝ ∞ lift D
  regular : ∀ p : S, p.val ∈ V → π p ∈ A
  same : ∀ p q : S, p.val ∈ V → q.val ∈ V → π p = π q → read p.val = read q.val
  forward : ∀ p : S, p.val ∈ V → read p.val ∈ D
  back : MapsTo lift D (V ∩ S)
  left : ∀ (p : S) (h : p.val ∈ V), π ⟨lift (read p.val),(back (forward p h)).2⟩ = π p
  right : RightInvOn lift read D

theorem OrbitRetraction.patch [FiniteDimensional ℝ E] {O : Set E} {r : E → E}
    (h : OrbitRetraction π a r O) (hπ : Continuous π) (ho : IsOpen A) (ha : π a ∈ A) :
    Nonempty (OrbitPatch π A a (LinearMap.range (fderiv ℝ r a.val).toLinearMap)) := by
  have hd : ∀ᶠ y in 𝓝 a.val, ContDiffAt ℝ ∞ r y :=
    (h.openSet.eventually_mem h.base).mono fun _ hy => h.smooth.contDiffAt (h.openSet.mem_nhds hy)
  obtain ⟨U,D,f,k,hU,hx,hD,hf,hk,hF,hK,hl,hr⟩ :=
    retract_chart r a.val hd h.fixed h.idempotent
  obtain ⟨G,hG,he⟩ := isOpen_induced_iff.mp (ho.preimage hπ)
  have hg (p : S) : p.val ∈ G ↔ π p ∈ A := Set.ext_iff.mp he p
  let B := O ∩ U ∩ G
  have hb : IsOpen B := (h.openSet.inter hU).inter hG
  have hb' : a.val ∈ B := ⟨⟨h.base,hx⟩,(hg a).mpr ha⟩
  let V := B ∩ r ⁻¹' B
  have hv : IsOpen V := (h.smooth.mono (show B ⊆ O from fun _ hy => hy.1.1)).continuousOn.isOpen_inter_preimage hb hb
  have hsmall (p : S) (hp : p.val ∈ V) : r (r p.val) = r p.val :=
    h.unique ⟨_,h.lands hp.1.1.1⟩ p (show r p.val ∈ B from hp.2).1.1 hp.1.1.1 (h.orbit p hp.1.1.1)
  have hm (p : S) (hp : p.val ∈ V) : r p.val ∈ U ∩ {z | r z = z} :=
    ⟨(show r p.val ∈ B from hp.2).1.2,hsmall p hp⟩
  have hin (p : S) (hp : p.val ∈ V) : r p.val ∈ V :=
    ⟨hp.2,show r (r p.val) ∈ B by rw [hsmall p hp]; exact hp.2⟩
  have hout (z) (hz : z ∈ D ∩ k ⁻¹' V) : k z ∈ V ∩ S := by
    have he' : r (k z) = k z := (hK hz.1).2
    have hm : r (k z) ∈ S := h.lands (show k z ∈ V from hz.2).1.1.1
    rw [he'] at hm
    exact ⟨hz.2,hm⟩
  refine ⟨⟨V,D ∩ k ⁻¹' V,f ∘ r,k,⟨hb',by change r a.val ∈ B; rwa [h.fixed]⟩,
    hv,hk.continuousOn.isOpen_inter_preimage hD hv,
    hf.comp (h.smooth.mono (fun _ hy => hy.1.1.1)) (fun p hp => (show r p ∈ B from hp.2).1.2),
    hk.mono inter_subset_left,fun p hp => (hg p).mp hp.1.2,
    fun p q hp hq he' => congrArg f (h.unique p q hp.1.1.1 hq.1.1.1 he'),?_,
    fun _ => hout _,?_,?_⟩⟩
  · intro p hp
    refine ⟨hF (hm p hp),?_⟩
    change k (f (r p.val)) ∈ V
    rw [hl (hm p hp)]
    exact hin p hp
  · intro p hp
    exact (congrArg π (Subtype.ext (hl (hm p hp)))).trans (h.orbit p hp.1.1.1)
  intro z hz
  exact (congrArg f (show r (k z) = k z from (hK hz.1).2)).trans (hr hz.1)

end Cutting.Degeneration.Transport
