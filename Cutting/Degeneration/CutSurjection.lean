module

public import Cutting.Degeneration.CutEndpoint
public import Cutting.Degeneration.CentralApproximation

/-!
# Surjectivity from positive-time transport

The positive approximation of a given central point stays at its own
balance. Since positive-time transport preserves this balance, every
initial condition needed to reach the approximants lies in one compact
fibre, even when the set of all allowed balances is unbounded.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Set Cutting.Hypertoric

variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ}
variable {F : ℝ → cutLocus L A d 1 → Ambient ι κ} {c : ι → ℂ}

/-- Every central point is reached, including points on interior walls.
There is no compactness or density assumption on the balances. -/
theorem CutFlow.onto_of_positive (H : CutFlow L A d F) (hL : Function.Injective L)
    (haxis : L (1,0) = c) (hc : ∀ i, c i ≠ 0)
    (honto : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z : cutLocus L A d t, ∃ x, F t x = z.val) :
    Function.Surjective (H.toCentral hL haxis hc) := by
  intro y
  let B : Set (ι → ℝ) := {balance y.val}
  have hsub : B ⊆ A := singleton_subset_iff.mpr y.property.2
  let j : cutLocus L B d 1 → cutLocus L A d 1 :=
    fun x => ⟨x.val,x.property.1,hsub x.property.2⟩
  have hj : Continuous j := continuous_subtypeVal.subtype_mk _
  let G := fun t x => F t (j x)
  have HG : CutFlow L B d G := {
    start := fun x => H.start (j x)
    family_mem := fun x => H.family_mem (j x)
    parameter := fun x => H.parameter (j x)
    derivative := fun x => H.derivative (j x)
    continuous := H.continuous.comp
      (continuous_fst.prodMk (hj.comp continuous_snd)).continuousOn
      (fun _ hz => ⟨hz.1,mem_univ _⟩)
  }
  let y' : cutLocus L B d 0 := ⟨y.val,y.property.1,rfl⟩
  have hB : IsCompact (B ∩ {ℓ | realSlack ℓ ≤ d}) :=
    ((finite_singleton _).inter_of_left _).isCompact
  have ha : Approachable G y'.val := by
    intro ε hε
    obtain ⟨t,ht,hle,z,hz⟩ := central_approximation y' ε hε
    obtain ⟨x,hx⟩ := honto t ht ⟨z.val,z.property.1,hsub z.property.2⟩
    change F t x = z.val at hx
    have hb := (H.positive.moments hL x ht).1
    rw [H.start,hx] at hb
    have hxB : balance x.val ∈ B := hb ▸ z.property.2
    refine ⟨t,⟨ht.1,hle⟩,⟨x.val,x.property.1,hxB⟩,?_⟩
    change dist y'.val (F t x) < ε
    rwa [hx]
  obtain ⟨x,hx⟩ := (HG.mem_range_iff hL haxis hc hB y').mpr ha
  have he := congrArg Subtype.val hx
  exact ⟨j x,Subtype.ext he⟩

end Cutting.Degeneration.Transport

