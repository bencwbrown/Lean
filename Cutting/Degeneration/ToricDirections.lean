module

public import Cutting.Degeneration.ToricCoordinates
public import Cutting.Degeneration.ProjectiveMoment
public import Cutting.Degeneration.PhaseAction

/-!
# The open orbit and its angular directions

In any affine chart a common small perturbation avoids all coordinate
hyperplanes. On this open set the first chart is available and the
angular generators are independent, since each has just one nonzero entry.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ContDiff Manifold
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

theorem mk_mem_toricOpen (z : V κ) (hz : z ≠ 0) :
    Projectivization.mk ℂ z hz ∈ toricOpen κ ↔ z.1 ≠ 0 ∧ ∀ j, z.2 j ≠ 0 := by
  simp only [toricOpen, Set.mem_iInter, mk_mem_chartDomain]
  constructor
  · intro h
    exact ⟨h none, fun j => h (some j)⟩
  · rintro ⟨h₁,h₂⟩ (_ | j)
    · exact h₁
    · exact h₂ j

theorem toricOpen_isOpen (κ : Type*) [Fintype κ] : IsOpen (toricOpen κ) :=
  isOpen_iInter_of_finite isOpen_chartDomain

private theorem chartPoint_mem_toricOpen (i : Option κ) {w : κ → ℂ} (hw : ∀ j, w j ≠ 0) :
    chartPoint i w ∈ toricOpen κ := by
  apply (mk_mem_toricOpen _ _).mpr
  cases i with
  | none => exact ⟨one_ne_zero,hw⟩
  | some i =>
    refine ⟨hw i, fun j => ?_⟩
    change (exchange (some i) (1,w)).2 j ≠ 0
    by_cases h : j = i <;> simp [exchange,h,hw]

/-- All homogeneous coordinates can be made nonzero in every neighbourhood. -/
theorem toricOpen_dense (κ : Type*) [Fintype κ] : Dense (toricOpen κ) := by
  intro p
  obtain ⟨i,w,rfl⟩ := chartPoint_surj p
  let f : ℂ → κ → ℂ := fun t j => w j + t
  have hf : Tendsto f (𝓝[≠] 0) (𝓝 w) := by
    have hc : Continuous f := continuous_pi fun _ => continuous_const.add continuous_id
    have h₀ : f 0 = w := funext fun _ => add_zero _
    have ht : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hc.continuousAt.mono_left nhdsWithin_le_nhds
    rwa [h₀] at ht
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ j, f t j ≠ 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : w j = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [f,hj] using (show t ≠ 0 from ht)
    exact ((continuous_apply j).continuousAt.tendsto.comp hf).eventually_ne hj
  exact mem_closure_of_tendsto ((chartPoint_contMDiff i w).continuousAt.tendsto.comp hf)
    (hn.mono fun _ ht => chartPoint_mem_toricOpen i ht)

/-- In the first chart the first homogeneous coordinate stays fixed. -/
theorem spinChart_none (w : κ → ℂ) (j : κ) :
    spinChart none j w = (spin j (1,w)).2 := by
  have hs : (swapCoord none (chartLift none w)).1 ≠ 0 := by simp
  have hd := fderiv_comp w ((dehom_contDiffAt none hs).differentiableAt (by simp))
    ((chartLift_contDiff none).differentiable (by simp) w)
  rw [show dehom none ∘ chartLift (κ := κ) none = id from funext (dehom_chartLift none),
    fderiv_id] at hd
  have h := DFunLike.congr_fun hd.symm (spin j (1,w)).2
  rw [ContinuousLinearMap.comp_apply, chartLift_fderiv] at h
  exact h

/-- Independence of the period-one rotation fields on the open orbit. -/
theorem spinChart_independent {w : κ → ℂ} (hw : chartPoint none w ∈ toricOpen κ) :
    LinearIndependent ℝ (fun j => spinChart none j w) := by
  have hn : ∀ i, w i ≠ 0 := ((mk_mem_toricOpen _ _).mp hw).2
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have hi := congrFun ha i
  simp only [Finset.sum_apply, Pi.smul_apply, spinChart_none, spin, Pi.zero_apply] at hi
  rw [Finset.sum_eq_single i] at hi
  · rw [ite_eq_left rfl] at hi
    exact (smul_eq_zero.mp hi).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero) (hn i))
  · intro j _ hji
    rw [ite_eq_right (Ne.symm hji), smul_zero]
  · simp

end Cutting.Degeneration.Hopf

/-!
## Independence of moment differentials on the open orbit

The Hamiltonian identities identify each differential with contraction
against its rotation field. The first affine chart contains the whole
open orbit, so nondegeneracy there suffices.
-/

namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

theorem toric_differentials_independent {r : ℝ} (hr : 0 < r)
    {w : κ → ℂ} (hw : chartPoint none w ∈ toricOpen κ)
    {D : κ → (κ → ℂ) →L[ℝ] ℝ}
    (hD : ∀ j u, r * fsChart none w ![spinChart none j w,u] = -D j u) :
    LinearIndependent ℝ D := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  apply (Fintype.linearIndependent_iff.mp (spinChart_independent hw)) a
  apply fsChart_nondegenerate none w
  intro v
  let B : (κ → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => fsChart none w ![u,v]
      map_add' := fun u z => (fsChart none w).toAlternatingMap.map_vecCons_add ![v] u z
      map_smul' := fun t u => (fsChart none w).toAlternatingMap.map_vecCons_smul ![v] t u }
  change B (∑ j, a j • spinChart none j w) = 0
  apply mul_left_cancel₀ hr.ne'
  rw [mul_zero]
  have he := DFunLike.congr_fun ha v
  rw [sum_apply] at he
  change ∑ j, a j • D j v = 0 at he
  rw [map_sum, Finset.mul_sum]
  calc
    _ = ∑ j, -(a j • D j v) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul, mul_left_comm]
      change a j * (r * fsChart none w ![spinChart none j w,v]) = _
      rw [hD, mul_neg, smul_eq_mul]
    _ = 0 := by rw [Finset.sum_neg_distrib, he, neg_zero]

end Cutting.Degeneration.Hopf

/-!
## The free projective locus and the simplex interior

The missing barycentric coordinate is the contribution of the fixed
homogeneous entry. Its vanishing detects the outer facet, even if
several other coordinates vanish there as well.
-/

namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ] {r : ℝ}

theorem toricMoment_positive_iff (hr : 0 < r) (p : Projectivization ℂ (V κ)) (j : κ) :
    0 < toricMoment r p j ↔ p.rep.2 j ≠ 0 := by
  unfold toricMoment weight
  rw [lt_div_iff₀ (sq_pos p.rep_ne_zero), zero_mul, ← mul_zero r, mul_lt_mul_iff_right₀ hr,
    Complex.normSq_pos]

theorem toricMoment_strict_iff (hr : 0 < r) (p : Projectivization ℂ (V κ)) :
    ∑ j, toricMoment r p j < r ↔ p.rep.1 ≠ 0 := by
  simp only [toricMoment, weight, ← Finset.sum_div, ← Finset.mul_sum]
  rw [div_lt_iff₀ (sq_pos p.rep_ne_zero), mul_lt_mul_iff_right₀ hr, sq, lt_add_iff_pos_left,
    Complex.normSq_pos]

/-- No entry can vanish above the strict simplex. -/
theorem toricOpen_iff_positive (hr : 0 < r) (p : Projectivization ℂ (V κ)) :
    p ∈ toricOpen κ ↔ (∀ j, 0 < toricMoment r p j) ∧ ∑ j, toricMoment r p j < r := by
  simp only [toricOpen, Set.mem_iInter, toricMoment_positive_iff hr, toricMoment_strict_iff hr]
  constructor
  · exact fun h => ⟨fun j => h (some j), h none⟩
  · rintro ⟨ht,hq⟩ i
    cases i with
    | none => exact hq
    | some j => exact ht j

/-- Conversely every point of the strict simplex occurs on the free locus. -/
theorem toricMoment_image_open (κ : Type*) [Fintype κ] {r : ℝ} (hr : 0 < r) :
    toricMoment r '' toricOpen κ = {m : κ → ℝ | (∀ j, 0 < m j) ∧ ∑ j, m j < r} := by
  ext m
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (toricOpen_iff_positive hr p).mp hp
  · rintro ⟨hm,hs⟩
    have h : m ∈ Set.range (toricMoment (κ := κ) r) := by
      rw [toricMoment_range κ hr]
      exact ⟨fun j => (hm j).le, hs.le⟩
    obtain ⟨p,rfl⟩ := h
    exact ⟨p,(toricOpen_iff_positive hr p).mpr ⟨hm,hs⟩,rfl⟩

end Cutting.Degeneration.Hopf

/-!
## Stabilizers and the invariant moment map

When all entries are nonzero, the fixed homogeneous coordinate
eliminates the common scalar, so the remaining phases are determined.
-/

open scoped ContDiff Manifold
open Filter Topology
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ]

theorem toricRotate_free {p : Projectivization ℂ (V κ)} (hp : p ∈ toricOpen κ)
    {g : κ → Circle} (hg : toricRotate g p = p) : g = 1 := by
  have hm := (mk_mem_toricOpen p.rep p.rep_ne_zero).mp (by rwa [p.mk_rep])
  obtain ⟨a,ha⟩ :=
    (Projectivization.mk_eq_mk_iff' ℂ (turn g p.rep) p.rep
      (turn_ne_zero g p.rep_ne_zero) p.rep_ne_zero).mp (hg.trans p.mk_rep.symm)
  have he : a * p.rep.1 = p.rep.1 := congrArg Prod.fst ha
  have h1 : a = 1 := mul_right_cancel₀ hm.1 (he.trans (one_mul _).symm)
  rw [h1, one_smul] at ha
  funext j
  have hj : (g j : ℂ) * p.rep.2 j = p.rep.2 j :=
    congrFun (congrArg Prod.snd ha.symm) j
  exact Circle.ext (mul_right_cancel₀ (hm.2 j) (hj.trans (one_mul _).symm))

theorem toricRotate_effective {g : κ → Circle}
    (h : ∀ p, toricRotate g p = p) : g = 1 := by
  let p := chartPoint (none : Option κ) (fun _ => 1)
  have hp : p ∈ toricOpen κ :=
    (mk_mem_toricOpen _ (chartLift_ne_zero none (fun _ : κ => 1))).mpr
      ⟨one_ne_zero, fun _ => one_ne_zero⟩
  exact toricRotate_free hp (h p)

theorem toricMoment_rotate (r : ℝ) (g : κ → Circle) (p : Projectivization ℂ (V κ)) :
    toricMoment r (toricRotate g p) = toricMoment r p := by
  funext j
  rw [toricRotate, toricMoment_mk, weight, turn_sq, turn_apply, map_mul,
    Circle.normSq_coe, one_mul]
  rfl

end Cutting.Degeneration.Hopf

/-!
## Fibres of the projective moment map

Lift two points to the same sphere. Equality of the moments determines
the squared modulus of every rotating coordinate, and the sphere
equation determines the remaining one. A common projective phase
aligns the first coordinates, even if both vanish. The other phases
can then be chosen separately.
-/

open Projectivization
namespace Cutting.Degeneration.Hopf

variable {κ : Type*} [Fintype κ] {r : ℝ}

private theorem phase_exists (z w : ℂ) (he : Complex.normSq z = Complex.normSq w) :
    ∃ γ : Circle, (γ : ℂ) * z = w := by
  by_cases hz : z = 0
  · have hw := Complex.normSq_eq_zero.mp (he.symm.trans (Complex.normSq_eq_zero.mpr hz))
    exact ⟨1, by rw [hz, hw, mul_zero]⟩
  have hu : ‖w / z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_div, ← he, div_self (Complex.normSq_pos.mpr hz).ne',
      Real.sqrt_one]
  exact ⟨⟨w / z, mem_sphere_zero_iff_norm.mpr hu⟩, div_mul_cancel₀ _ hz⟩

private theorem sphere_phase_match (hr : 0 < r) (z w : level κ r)
    (hm : toricMoment r (mk ℂ z.val (level_ne_zero hr z)) =
      toricMoment r (mk ℂ w.val (level_ne_zero hr w))) :
    ∃ g : κ → Circle, toricRotate g (mk ℂ z.val (level_ne_zero hr z)) =
      mk ℂ w.val (level_ne_zero hr w) := by
  have he (j : κ) : Complex.normSq (z.val.2 j) = Complex.normSq (w.val.2 j) := by
    have h := congrFun hm j
    rw [toricMoment_level _ _ _ z.property, toricMoment_level _ _ _ w.property,
      coordMoment, coordMoment] at h
    exact (div_left_inj₀ (two_ne_zero : (2 : ℝ) ≠ 0)).mp h
  have hq : Complex.normSq w.val.1 = Complex.normSq z.val.1 := by
    have h : sq w.val = sq z.val := (show sq w.val = 2 * r from w.property).trans
      (show sq z.val = 2 * r from z.property).symm
    simp only [sq, he] at h
    exact add_right_cancel h
  obtain ⟨a,ha⟩ := phase_exists _ _ hq
  have hs (j : κ) : Complex.normSq (z.val.2 j) = Complex.normSq ((a : ℂ) * w.val.2 j) := by
    rw [map_mul, Circle.normSq_coe, one_mul, he]
  choose g hg using fun j => phase_exists _ _ (hs j)
  refine ⟨g,?_⟩
  rw [toricRotate_mk, mk_eq_mk_iff']
  exact ⟨a,Prod.ext ha (funext fun j => (hg j).symm)⟩

/-- Every fibre is a single torus orbit, including fibres over faces. -/
theorem toricMoment_eq_iff (hr : 0 < r) (p q : Projectivization ℂ (V κ)) :
    toricMoment r p = toricMoment r q ↔ ∃ g : κ → Circle, toricRotate g p = q := by
  constructor
  · let z := normalizeLevel hr ⟨p.rep,p.rep_ne_zero⟩
    let w := normalizeLevel hr ⟨q.rep,q.rep_ne_zero⟩
    have hp : mk ℂ z.val (level_ne_zero hr z) = p :=
      (hopfProjection_normalizeLevel hr ⟨p.rep,p.rep_ne_zero⟩).trans p.mk_rep
    have hq : mk ℂ w.val (level_ne_zero hr w) = q :=
      (hopfProjection_normalizeLevel hr ⟨q.rep,q.rep_ne_zero⟩).trans q.mk_rep
    rw [← hp, ← hq]
    exact sphere_phase_match hr z w
  · rintro ⟨g,rfl⟩
    funext j
    rw [toricRotate, toricMoment_mk, toricMoment, weight, weight, turn_sq, turn_apply,
      map_mul, Circle.normSq_coe, one_mul]

end Cutting.Degeneration.Hopf
