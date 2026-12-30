module

public import Cutting.Degeneration.HopfHermitian
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Tactic.Linarith

/-!
# The diagonal circle quotient of a positive level

On a fixed level, nonzero complex rescaling preserves length precisely
when the scalar has modulus one. In the reverse direction, rescale any
nonzero vector to the required length. The two quotient topologies
make both constructions continuous.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Hopf

variable {κ : Type*}

/-- The diagonal circle rotates all coordinates by the same phase. -/
def Phase (z w : V κ) : Prop :=
  ∃ γ : ℂ, Complex.normSq γ = 1 ∧ γ • z = w

/-- Restrict the ambient orbit relation to a subset, in particular to
either of the two cutting levels. -/
def orbitSetoid (S : Set (V κ)) : Setoid S where
  r z w := Phase z.val w.val
  iseqv := by
    constructor
    · exact fun z => ⟨1, map_one _, one_smul ℂ z.val⟩
    · rintro z w ⟨γ, hγ, he⟩
      have hn : γ ≠ 0 := by
        rintro rfl
        simp at hγ
      exact ⟨γ⁻¹, by rw [map_inv₀, hγ, inv_one], by rw [← he, inv_smul_smul₀ hn]⟩
    · rintro z w v ⟨γ, hγ, he⟩ ⟨δ, hδ, hf⟩
      exact ⟨δ * γ, by rw [map_mul, hδ, hγ, one_mul], by rw [mul_smul, he, hf]⟩

/-- Circle orbits with the quotient topology. -/
abbrev Orbit (S : Set (V κ)) := Quotient (orbitSetoid S)

variable {S : Set (V κ)}

def orbitMk (z : S) : Orbit S := Quotient.mk _ z

theorem orbitMk_eq (z w : S) : orbitMk z = orbitMk w ↔ Phase z.val w.val :=
  Quotient.eq

theorem continuous_orbitMk : Continuous (orbitMk (S := S)) :=
  continuous_quotient_mk'

variable [Fintype κ] {r : ℝ}

/-- Standard cutting level for the period-one moment. -/
def level (κ : Type*) [Fintype κ] (r : ℝ) : Set (V κ) := {z | sq z = 2 * r}

theorem level_ne_zero (hr : 0 < r) (z : level κ r) : z.val ≠ 0 := by
  intro hz
  have he : sq z.val = 2 * r := z.property
  rw [hz, sq_zero] at he
  exact (mul_pos zero_lt_two hr).ne he

/-- There is no stabiliser on the sphere, even at a coordinate axis. -/
theorem level_action_free (hr : 0 < r) (z : level κ r) {γ : ℂ}
    (hγ : γ • z.val = z.val) : γ = 1 :=
  smul_left_injective ℂ (level_ne_zero hr z) (hγ.trans (one_smul ℂ z.val).symm)

/-- On a positive level, belonging to the same line and differing by
a phase are equivalent. -/
theorem level_mk_eq_iff (hr : 0 < r) (z w : level κ r) :
    Projectivization.mk ℂ z.val (level_ne_zero hr z) =
      Projectivization.mk ℂ w.val (level_ne_zero hr w) ↔ Phase z.val w.val := by
  rw [eq_comm, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨γ, he⟩
    refine ⟨γ, ?_, he⟩
    apply mul_right_cancel₀ (sq_pos (level_ne_zero hr z)).ne'
    rw [← sq_smul, he, one_mul]
    exact (show sq w.val = 2 * r from w.property).trans
      (show sq z.val = 2 * r from z.property).symm
  · rintro ⟨γ, _, he⟩
    exact ⟨γ, he⟩

/-- The line through an orbit on the level. -/
def hopfProjection (hr : 0 < r) : Orbit (level κ r) → Projectivization ℂ (V κ) :=
  Quotient.lift (fun z : level κ r => Projectivization.mk ℂ z.val (level_ne_zero hr z))
    (fun z w => (level_mk_eq_iff hr z w).mpr)

theorem hopfProjection_injective (hr : 0 < r) :
    Function.Injective (hopfProjection (κ := κ) hr) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  exact fun z w h => (orbitMk_eq z w).mpr ((level_mk_eq_iff hr z w).mp h)

/-- The real positive homothety putting a nonzero vector on the sphere. -/
def sphereScale (r : ℝ) (z : V κ) : ℂ :=
  (Real.sqrt (2 * r / sq z) : ℂ)

theorem sphereScale_ne_zero (hr : 0 < r) {z : V κ} (hz : z ≠ 0) : sphereScale r z ≠ 0 :=
  Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two hr) (sq_pos hz))).ne'

theorem sphereScale_contDiffAt (hr : 0 < r) {z : V κ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (sphereScale r) z := by
  have hd : ContDiffAt ℝ ∞ (fun w : V κ => 2 * r / sq w) z :=
    contDiffAt_const.div sq_contDiff.contDiffAt (sq_pos hz).ne'
  have hp := div_pos (mul_pos zero_lt_two hr) (sq_pos hz)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z (hd.sqrt hp.ne')

/-- Rescale nonzero representatives to the required radius. -/
def normalizeLevel (hr : 0 < r) (z : {z : V κ // z ≠ 0}) : level κ r :=
  ⟨sphereScale r z.val • z.val, by
    change sq _ = 2 * r
    have hz := sq_pos z.property
    rw [sq_smul, sphereScale, Complex.normSq_ofReal,
      Real.mul_self_sqrt (div_pos (mul_pos zero_lt_two hr) hz).le,
      div_mul_cancel₀ _ hz.ne']⟩

theorem continuous_normalizeLevel (hr : 0 < r) :
    Continuous (normalizeLevel (κ := κ) hr) := by
  have h : Continuous fun z : {z : V κ // z ≠ 0} => 2 * r / sq z.val :=
    continuous_const.div (sq_continuous.comp continuous_subtypeVal)
      (fun z => (sq_pos z.property).ne')
  exact ((Complex.continuous_ofReal.comp h.sqrt).smul continuous_subtypeVal).subtype_mk _

theorem hopfProjection_normalizeLevel (hr : 0 < r) (z : {z : V κ // z ≠ 0}) :
    hopfProjection hr (orbitMk (normalizeLevel hr z)) = Projectivization.mk' ℂ z := by
  change Projectivization.mk ℂ _ (level_ne_zero hr (normalizeLevel hr z)) =
    Projectivization.mk ℂ z.val z.property
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    ⟨sphereScale r z.val, rfl⟩

/-- The diagonal phase quotient at moment r is complex projective space
with its usual quotient topology. -/
def hopfHomeo (κ : Type*) [Fintype κ] {r : ℝ} (hr : 0 < r) :
    Orbit (level κ r) ≃ₜ Projectivization ℂ (V κ) := by
  have hs : Function.Surjective (hopfProjection (κ := κ) hr) := by
    intro p
    exact ⟨orbitMk (normalizeLevel hr ⟨p.rep, p.rep_ne_zero⟩),
      (hopfProjection_normalizeLevel hr _).trans p.mk_rep⟩
  let e := Equiv.ofBijective (hopfProjection (κ := κ) hr) ⟨hopfProjection_injective hr, hs⟩
  refine ⟨e, ?_, ?_⟩
  · apply (isQuotientMap_quotient_mk' (s := orbitSetoid (level κ r))).continuous_iff.mpr
    exact Projectivization.continuous_mk (K := ℂ) continuous_subtypeVal
      (level_ne_zero (κ := κ) hr)
  · apply Projectivization.continuous_iff.mpr
    change Continuous (⇑e.symm ∘ Projectivization.mk' ℂ)
    have he : ⇑e.symm ∘ Projectivization.mk' ℂ = orbitMk ∘ normalizeLevel hr := by
      funext z
      exact e.symm_apply_eq.mpr (hopfProjection_normalizeLevel hr z).symm
    rw [he]
    exact continuous_orbitMk.comp (continuous_normalizeLevel hr)

theorem hopfHomeo_mk (hr : 0 < r) (z : level κ r) :
    hopfHomeo κ hr (orbitMk z) = Projectivization.mk ℂ z.val (level_ne_zero hr z) := rfl

theorem hopfHomeo_symm_mk (hr : 0 < r) (z : V κ) (hz : z ≠ 0) :
    (hopfHomeo κ hr).symm (Projectivization.mk ℂ z hz) =
      orbitMk (normalizeLevel hr ⟨z, hz⟩) := by
  apply (hopfHomeo κ hr).injective
  rw [Homeomorph.apply_symm_apply]
  exact (hopfProjection_normalizeLevel hr ⟨z, hz⟩).symm

end Cutting.Degeneration.Hopf

/-! ## The orbit space in the original coordinates of Remark 3.2

On the level left after reducing the pairs, send (q,U,y) to the line
through (Ψ(q),U,y). The radial map intertwines the circle actions on
the full levels, including the face q = 0.
-/

open scoped ContDiff
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

open Cutting.Hypertoric

variable {ι : Type*} [Fintype ι] [Nonempty ι] {ℓ : ι → ℝ} {c : ι → ℂ} {d : ℝ}

/-- The last level before changing the radial coordinate. -/
def centralLevel (κ : Type*) [Fintype κ] (ℓ : ι → ℝ) (c : ι → ℂ) (d : ℝ) : Set (V κ) :=
  {p | cuttingMoment κ (centralMoment ℓ c ∘ Complex.normSq) p = d}

variable (h : RegularLevel ℓ d) (hc : ∀ i, c i ≠ 0)

include h hc in
theorem radial_mem_level (p : V κ) :
    radialProduct κ h.2 hc p ∈ level κ (d - realSlack ℓ) ↔ p ∈ centralLevel κ ℓ c d := by
  change sq (radialProduct κ h.2 hc p) = 2 * (d - realSlack ℓ) ↔ cuttingMoment κ (centralMoment ℓ c ∘ Complex.normSq) p = d
  have he := radialProduct_moment (κ := κ) h.2 hc p
  rw [cuttingMoment_standard] at he
  constructor <;> intro hp <;> linarith

/-- Restrict the radial diffeomorphism and its inverse. -/
def levelHomeo (κ : Type*) [Fintype κ] (h : RegularLevel ℓ d) (hc : ∀ i, c i ≠ 0) :
    centralLevel κ ℓ c d ≃ₜ level κ (d - realSlack ℓ) where
  toFun z := ⟨radialProduct κ h.2 hc z.val, (radial_mem_level h hc _).mpr z.property⟩
  invFun z := ⟨(radialProduct κ h.2 hc).symm z.val, (radial_mem_level h hc _).mp
    (by rw [ (radialProduct κ h.2 hc).apply_symm_apply]; exact z.property)⟩
  left_inv z := Subtype.ext ((radialProduct κ h.2 hc).symm_apply_apply z.val)
  right_inv z := Subtype.ext ((radialProduct κ h.2 hc).apply_symm_apply z.val)
  continuous_toFun := ((radialProduct κ h.2 hc).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((radialProduct κ h.2 hc).symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Equivariance works in both directions since the radial map is injective. -/
theorem phase_iff (z w : centralLevel κ ℓ c d) :
    Phase z.val w.val ↔ Phase (levelHomeo κ h hc z).val (levelHomeo κ h hc w).val := by
  change Phase _ _ ↔ Phase (radialProduct κ h.2 hc z.val) (radialProduct κ h.2 hc w.val)
  constructor
  · rintro ⟨γ, hγ, he⟩
    exact ⟨γ, hγ, by rw [← radialProduct_equivariant (κ := κ) h.2 hc hγ, he]⟩
  · rintro ⟨γ, hγ, he⟩
    exact ⟨γ, hγ, (radialProduct κ h.2 hc).injective
      ((radialProduct_equivariant (κ := κ) h.2 hc hγ z.val).trans he)⟩

/-- The actual topological quotient of the last central level. -/
def centralHomeo (κ : Type*) [Fintype κ] (h : RegularLevel ℓ d) (hc : ∀ i, c i ≠ 0) :
    Orbit (centralLevel κ ℓ c d) ≃ₜ Projectivization ℂ (V κ) :=
  (Homeomorph.Quotient.congr (rX := orbitSetoid (centralLevel κ ℓ c d))
    (rY := orbitSetoid (level κ (d - realSlack ℓ)))
    (levelHomeo κ h hc) (phase_iff h hc)).trans (hopfHomeo κ (sub_pos.mpr h.1))

theorem centralHomeo_mk (p : centralLevel κ ℓ c d) :
    centralHomeo κ h hc (orbitMk p) =
      Projectivization.mk ℂ (radialProduct κ h.2 hc p.val)
        (level_ne_zero (sub_pos.mpr h.1) (levelHomeo κ h hc p)) := rfl

end Cutting.Degeneration.Hopf
