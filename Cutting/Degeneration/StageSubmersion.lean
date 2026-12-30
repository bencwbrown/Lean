module

public import Cutting.Degeneration.StageAtlas

/-!
# The remaining circle quotient in local charts

Choose the intermediate and simultaneous slices through the same
representative. Normalising from one to the other lifts the quotient
map. The reverse normalisation gives a smooth section germ in the
uniformising spaces. Indeed, the two successive corrections return to
the simultaneous slice, and at the centre their product is one. The
finite return group forces that product to stay one near the centre.
-/

@[expose] public noncomputable section

open Filter Topology Set
open scoped ContDiff
namespace Cutting.Degeneration.Transport

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace FiniteSlice

variable {E A B G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
  {R : SliceAction E A G} {S : SliceAction E B H}
  {Z : Set E} {p : Z} {m n : ℕ} (C : FiniteSlice R Z p m) (D : FiniteSlice S Z p n)

/-- Move to a second slice for a possibly different group on the same level. -/
def projectTo (t : Fin m → ℝ) : Fin n → ℝ :=
  D.coords.read (D.normalise (C.coords.lift t))

theorem projectTo_center : C.projectTo D (C.coords.read p.val) = D.coords.read p.val := by
  rw [projectTo,C.coords.left C.center,D.fixes D.center]

theorem projectTo_smooth : ContDiffAt ℝ ∞ (C.projectTo D) (C.coords.read p.val) := by
  have h : C.coords.lift (C.coords.read p.val) ∈ D.P := by
    rw [C.coords.left C.center]
    exact D.center
  have h' : D.normalise (C.coords.lift (C.coords.read p.val)) ∈ D.P := by
    rwa [D.fixes h]
  exact (D.coords.smooth _ h').comp (C.coords.read p.val) ((D.normalise_smooth h).comp _
    (C.coords.lift_smooth _ (C.coords.forward C.center)))

theorem projectTo_lift :
    ∀ᶠ t in 𝓝 (C.coords.read p.val), t ∈ C.coords.D ∧ C.projectTo D t ∈ D.coords.D ∧
      D.coords.lift (C.projectTo D t) = D.normalise (C.coords.lift t) := by
  have hc : Tendsto C.coords.lift (𝓝 (C.coords.read p.val)) (𝓝 p.val) := by
    have h := (C.coords.lift_smooth _ (C.coords.forward C.center)).continuousAt.tendsto
    rwa [C.coords.left C.center] at h
  filter_upwards [C.coords.openD.eventually_mem (C.coords.forward C.center),
    hc.eventually (D.correct _ D.center)] with t ht h
  have hm : D.normalise (C.coords.lift t) ∈ D.P := h (C.level (C.coords.back ht))
  exact ⟨ht,D.coords.forward hm,D.coords.left hm⟩

theorem projectTo_angle :
    ContinuousAt (fun t => S.exp (D.angle (C.coords.lift t))) (C.coords.read p.val) := by
  have h : C.coords.lift (C.coords.read p.val) ∈ D.P := by
    rw [C.coords.left C.center]
    exact D.center
  exact S.exp_cont.continuousAt.comp ((D.smooth _ h).continuousAt.comp
    (C.coords.lift_smooth _ (C.coords.forward C.center)).continuousAt)

variable [IsTopologicalGroup H] [T2Space H]

/-- If the first group acts through the second, the reverse projection
is a right inverse in the germ at the centre of the second chart. -/
theorem projectTo_section (j : G → H) (hj : Continuous j) (h₁ : j 1 = 1)
    (ha : ∀ g x, S.act (j g) x = R.act g x) :
    C.projectTo D ∘ D.projectTo C =ᶠ[𝓝 (D.coords.read p.val)] id := by
  let k := D.projectTo C
  have hk : Tendsto k (𝓝 (D.coords.read p.val)) (𝓝 (C.coords.read p.val)) := by
    have h := (D.projectTo_smooth C).continuousAt.tendsto
    rwa [D.projectTo_center C] at h
  let a := fun t => S.exp (D.angle (C.coords.lift (k t))) *
    j (R.exp (C.angle (D.coords.lift t)))
  have ht := D.projectTo_lift C
  have ht' := hk.eventually (C.projectTo_lift D)
  have he : ∀ᶠ t in 𝓝 (D.coords.read p.val),
      S.act (a t) (D.coords.lift t) = D.coords.lift (C.projectTo D (k t)) := by
    filter_upwards [ht,ht'] with t h h'
    rw [h'.2.2]
    change S.act (_ * _) _ = S.act _ (C.coords.lift (D.projectTo C t))
    rw [S.mul,ha,h.2.2]
    rfl
  have huniq : a =ᶠ[𝓝 (D.coords.read p.val)] fun _ => 1 := by
    refine D.arrow_unique ?_ continuousAt_const ?_ (x := D.coords.lift) ?_
    · have hc : ContinuousAt (fun t => S.exp (D.angle (C.coords.lift (k t))))
          (D.coords.read p.val) := by
        unfold ContinuousAt k
        simp only [D.projectTo_center C]
        exact (C.projectTo_angle D).tendsto.comp hk
      exact hc.mul (hj.continuousAt.comp (D.projectTo_angle C))
    · simp only [a,k,D.projectTo_center C,C.coords.left C.center,D.coords.left D.center,
        D.zero _ D.center,C.zero _ C.center,R.exp_zero,S.exp_zero,h₁,one_mul]
    filter_upwards [ht,ht',he] with t h h' he'
    rw [he',S.one]
    exact ⟨D.coords.back h'.2.1,D.coords.back h.1⟩
  filter_upwards [ht,ht',he,huniq] with t h h' he' ha'
  rw [ha',S.one] at he'
  exact (D.coords.right h'.2.1).symm.trans ((congrArg D.coords.read he'.symm).trans
    (D.coords.right h.1))

theorem projectTo_submersive (j : G → H) (hj : Continuous j) (h₁ : j 1 = 1)
    (ha : ∀ g x, S.act (j g) x = R.act g x) :
    ∀ᶠ t in 𝓝 (C.coords.read p.val), Function.Surjective (fderiv ℝ (C.projectTo D) t) := by
  have hd : DifferentiableAt ℝ (C.projectTo D) (D.projectTo C (D.coords.read p.val)) := by
    rw [D.projectTo_center C]
    exact (C.projectTo_smooth D).differentiableAt (by simp)
  have he := (C.projectTo_section D j hj h₁ ha).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hd ((D.projectTo_smooth C).differentiableAt (by simp)),
    D.projectTo_center C,fderiv_id] at he
  let L := fderiv ℝ (D.projectTo C) (D.coords.read p.val)
  have hi : ((fderiv ℝ (C.projectTo D) (C.coords.read p.val)).comp L).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ _,he.symm⟩
  have hc := ((C.projectTo_smooth D).continuousAt_fderiv (by simp)).clm_comp
    (continuousAt_const (y := L))
  filter_upwards [hc.eventually hi.eventually_nhds] with t ht
  obtain ⟨e,he⟩ := ht
  intro y
  refine ⟨L (e.symm y),?_⟩
  exact (DFunLike.congr_fun he.symm _).trans (e.apply_symm_apply y)

/-- The same return argument also applies when the parameter space
has a different dimension from the target of the correction. -/
private theorem correction_unique {X : Type} [TopologicalSpace X] {x : X} {y : X → E}
    {a b : X → H} (ha : ContinuousAt a x) (hb : ContinuousAt b x) (he : a x = b x)
    (hs : ∀ᶠ t in 𝓝 x, S.act (a t) (y t) ∈ D.P ∧ S.act (b t) (y t) ∈ D.P) :
    a =ᶠ[𝓝 x] b := by
  have hf : Set.Finite (S.stabiliser p.val : Set H) := Set.finite_coe_iff.mp D.finite
  have ho := (show Set.Finite ((S.stabiliser p.val : Set H) \ {1}) from hf.sdiff).isClosed.isOpen_compl
  have h₁ : a x * (b x)⁻¹ ∈ ((S.stabiliser p.val : Set H) \ {1})ᶜ := by
    rw [he,mul_inv_cancel]
    exact fun h => h.2 rfl
  filter_upwards [(ha.mul hb.inv).eventually (ho.eventually_mem h₁),hs] with t ht hm
  have hr : a t * (b t)⁻¹ ∈ S.stabiliser p.val := by
    apply D.returns _ hm.2
    rw [← S.mul,inv_mul_cancel_right]
    exact hm.1
  exact mul_inv_eq_one.mp (by
    by_contra hn
    exact ht ⟨hr,hn⟩)

/-- Smoothness throughout a neighbourhood follows by freezing the
correction at each point and normalising again in the target slice. -/
theorem projectTo_smooth_near (hi : ∀ g, MapsTo (S.act g) Z Z) :
    ∀ᶠ t in 𝓝 (C.coords.read p.val), ContDiffAt ℝ ∞ (C.projectTo D) t := by
  have h : C.coords.lift (C.coords.read p.val) ∈ D.P := by
    rw [C.coords.left C.center]
    exact D.center
  have hd := (D.smooth _ h).comp (C.coords.read p.val)
    (C.coords.lift_smooth _ (C.coords.forward C.center))
  have hm : ∀ᶠ t in 𝓝 (C.coords.read p.val), D.normalise (C.coords.lift t) ∈ D.P := by
    filter_upwards [C.projectTo_lift D] with t ht
    rw [← ht.2.2]
    exact D.coords.back ht.2.1
  filter_upwards [C.coords.openD.eventually_mem (C.coords.forward C.center),
    (hd.of_le (m := 1) (by simp)).eventually (by simp),eventually_eventually_nhds.mpr hm]
    with t ht hd' hm'
  let a := fun u => S.exp (D.angle (C.coords.lift u))
  let f := fun u => S.act (a t) (C.coords.lift u)
  let b := fun u => S.exp (D.angle (f u)) * a t
  have hf : ContDiffAt ℝ ∞ f t :=
    (S.act (a t)).contDiff.contDiffAt.comp t (C.coords.lift_smooth _ ht)
  have hft : f t ∈ D.P := hm'.self_of_nhds
  have ha : ContinuousAt a t := S.exp_cont.continuousAt.comp hd'.continuousAt
  have hb : ContinuousAt b t := (S.exp_cont.continuousAt.comp
    ((D.smooth _ hft).continuousAt.comp hf.continuousAt)).mul continuousAt_const
  have he : a =ᶠ[𝓝 t] b := by
    refine D.correction_unique (y := C.coords.lift) ha hb ?_ ?_
    · simp only [b,D.zero _ hft,S.exp_zero,one_mul]
    filter_upwards [hm',C.coords.openD.eventually_mem ht,
      hf.continuousAt.eventually (D.correct _ hft)] with u hu hu' hcor
    refine ⟨hu,?_⟩
    rw [show b u = S.exp (D.angle (f u)) * a t from rfl,S.mul]
    exact hcor (hi (a t) (C.level (C.coords.back hu')))
  have hs : ContDiffAt ℝ ∞ (D.coords.read ∘ D.normalise ∘ f) t := by
    have hp : D.normalise (f t) ∈ D.P := by rwa [D.fixes hft]
    exact (D.coords.smooth _ hp).comp t ((D.normalise_smooth hft).comp t hf)
  apply hs.congr_of_eventuallyEq
  filter_upwards [he] with u hu
  change D.coords.read (S.act (a u) (C.coords.lift u)) = _
  rw [hu,show b u = S.exp (D.angle (f u)) * a t from rfl,S.mul]
  rfl

/-- The local submersion intertwines the source stabiliser with its image
in the target stabiliser. This statement concerns the chosen lifts, even
at points where the action of the stabiliser is ineffective. -/
theorem projectTo_equivariant (k : R.stabiliser p.val) (g : S.stabiliser p.val)
    (hg : ∀ y, S.act g.val y = R.act k.val y) :
    C.projectTo D ∘ C.coordTurn k =ᶠ[𝓝 (C.coords.read p.val)] D.coordTurn g ∘ C.projectTo D := by
  let x := C.coords.read p.val
  let a := fun t => S.exp (D.angle (C.coords.lift t))
  have hx : x ∈ C.coords.D := C.coords.forward C.center
  have hk : C.coordTurn k x = x := by
    unfold x coordTurn
    rw [C.coords.left C.center,show R.act k.val p.val = p.val from k.property]
  have ht : Tendsto (C.coordTurn k) (𝓝 x) (𝓝 x) := by
    have h := (C.coordTurn_smooth k x hx).continuousAt.tendsto
    rwa [hk] at h
  have hc : ContinuousAt (a ∘ C.coordTurn k) x := by
    unfold ContinuousAt
    rw [Function.comp_apply,hk]
    exact (C.projectTo_angle D).tendsto.comp ht
  have hm : ∀ᶠ t in 𝓝 x, D.normalise (C.coords.lift t) ∈ D.P := by
    filter_upwards [C.projectTo_lift D] with t h
    rw [← h.2.2]
    exact D.coords.back h.2.1
  have he : ∀ᶠ t in 𝓝 x,
      S.act (a (C.coordTurn k t) * g.val) (C.coords.lift t) =
        D.normalise (C.coords.lift (C.coordTurn k t)) := by
    filter_upwards [C.coords.openD.eventually_mem hx] with t h
    rw [S.mul,hg,← show C.coords.lift (C.coordTurn k t) = R.act k.val (C.coords.lift t) from
      C.coords.left (C.invariant _ k.property (C.coords.back h))]
    rfl
  have hu : (fun t => a (C.coordTurn k t) * g.val) =ᶠ[𝓝 x] fun t => g.val * a t := by
    refine D.correction_unique (y := C.coords.lift) (hc.mul continuousAt_const)
      (continuousAt_const.mul (C.projectTo_angle D)) ?_ ?_
    · rw [hk,mul_comm]
    filter_upwards [he,hm,ht.eventually hm] with t e h h'
    rw [e,S.mul]
    exact ⟨h',D.invariant _ g.property h⟩
  filter_upwards [he,hu,C.projectTo_lift D] with t e h hl
  rw [h,S.mul] at e
  change D.coords.read (D.normalise (C.coords.lift (C.coordTurn k t))) =
    D.coords.read (S.act g.val (D.coords.lift (C.projectTo D t)))
  rw [← e,hl.2.2]
  rfl

end FiniteSlice

variable {ι σ : Type} [Fintype ι] [Fintype σ] (W : σ → ι → ℤ)
  {lam : ι → ℤ} {d : ℝ} {p : originalLevel W lam d} {m n : ℕ}
  (C : FiniteSlice (intermediateAction W) (originalLevel W lam d) p m)
  (D : FiniteSlice (stageAction W) (originalLevel W lam d) p n)

theorem secondStage_projects :
    ∀ᶠ t in 𝓝 (C.coords.read p.val), ∃ ht : t ∈ C.coords.D,
      ∃ hf : C.projectTo D t ∈ D.coords.D,
        secondStage W (C.coordProj (firstStage W) ⟨t,ht⟩) =
          D.coordProj (stageMk W) ⟨C.projectTo D t,hf⟩ := by
  filter_upwards [C.projectTo_lift D] with t h
  refine ⟨h.1,h.2.1,?_⟩
  exact (stageMk_eq W _ _).mpr ⟨stageExp W (D.angle (C.coords.lift t)),h.2.2.symm⟩

theorem secondStage_section :
    C.projectTo D ∘ D.projectTo C =ᶠ[𝓝 (D.coords.read p.val)] id :=
  C.projectTo_section D (fun g => (g,1)) (continuous_id.prodMk continuous_const) rfl
    (fun _ _ => rfl)

theorem secondStage_submersive :
    ∀ᶠ t in 𝓝 (C.coords.read p.val), Function.Surjective (fderiv ℝ (C.projectTo D) t) :=
  C.projectTo_submersive D (fun g => (g,1)) (continuous_id.prodMk continuous_const) rfl
    (fun _ _ => rfl)

/-- A local smooth submersion with a section on the uniformising charts.
The section lives in the charts and need not descend through isotropy. -/
theorem secondStage_submersion :
    let f := C.projectTo D
    let k := D.projectTo C
    let z := C.coords.read p.val
    let w := D.coords.read p.val
    f z = w ∧ k w = z ∧ f ∘ k =ᶠ[𝓝 w] id ∧
    (∀ᶠ t in 𝓝 z, ContDiffAt ℝ ∞ f t ∧ Function.Surjective (fderiv ℝ f t) ∧
      ∃ ht : t ∈ C.coords.D, ∃ hf : f t ∈ D.coords.D,
        secondStage W (C.coordProj (firstStage W) ⟨t,ht⟩) =
          D.coordProj (stageMk W) ⟨f t,hf⟩) ∧
    (∀ᶠ t in 𝓝 w, ContDiffAt ℝ ∞ k t ∧ t ∈ D.coords.D ∧ k t ∈ C.coords.D) := by
  refine ⟨C.projectTo_center D,D.projectTo_center C,secondStage_section W C D,
    (C.projectTo_smooth_near D (stageAction_mem W)).and
      ((secondStage_submersive W C D).and (secondStage_projects W C D)),?_⟩
  filter_upwards [D.projectTo_smooth_near C (intermediateAction_mem W),
    D.projectTo_lift C] with t h h'
  exact ⟨h,h'.1,h'.2.1⟩

theorem secondStage_equivariant (k : (intermediateAction W).stabiliser p.val) :
    C.projectTo D ∘ C.coordTurn k =ᶠ[𝓝 (C.coords.read p.val)]
      D.coordTurn ⟨(k.val,1),k.property⟩ ∘ C.projectTo D :=
  C.projectTo_equivariant D k ⟨(k.val,1),k.property⟩ (fun _ => rfl)


end Cutting.Degeneration.Transport
