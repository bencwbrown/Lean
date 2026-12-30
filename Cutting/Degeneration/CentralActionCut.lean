module

public import Cutting.Degeneration.CutMoments
public import Cutting.Degeneration.CentralOpenOrbit
import Mathlib.Topology.CompactOpen

/-!
# The diagonal torus of the central cut

On the central fibre the link no longer constrains the phases of U.
Rotate the pairs inversely and rotate the auxiliary and transverse
coordinates independently. These transformations preserve the
products and all retained moment coordinates.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d : ℝ}

abbrev CentralPhases (ι κ : Type*) := (ι → Circle) × (Option κ → Circle)

def centralTurnAmbient (θ : CentralPhases ι κ) (p : Ambient ι κ) : Ambient ι κ :=
  (p.1, fun i => (θ.1 i : ℂ) * p.2.1 i, fun i => (1 : ℂ) / θ.1 i * p.2.2.1 i,
    fun j => (θ.2 (some j) : ℂ) * p.2.2.2.1 j, (θ.2 none : ℂ) * p.2.2.2.2)

omit [Fintype ι] [Fintype κ] in
theorem products_centralTurnAmbient (θ : CentralPhases ι κ) (p : Ambient ι κ) :
    products (centralTurnAmbient θ p) = products p := by
  funext i
  change (θ.1 i : ℂ) * p.2.1 i * (1 / θ.1 i * p.2.2.1 i) = p.2.1 i * p.2.2.1 i
  rw [mul_mul_mul_comm, mul_div_cancel₀ _ (Circle.coe_ne_zero _), one_mul]

private theorem moment_phase (r : Circle) (z : ℂ) :
    coordMoment ((r : ℂ) * z) = coordMoment z := by
  rw [coordMoment, map_mul, Circle.normSq_coe, one_mul, coordMoment]

private theorem moment_phase_inv (r : Circle) (z : ℂ) :
    coordMoment ((1 : ℂ) / r * z) = coordMoment z := by
  rw [coordMoment, map_mul, Complex.normSq_div, Circle.normSq_coe, map_one, div_one, one_mul,
    coordMoment]

omit [Fintype ι] [Fintype κ] in
theorem balance_centralTurnAmbient (θ : CentralPhases ι κ) (p : Ambient ι κ) :
    balance (centralTurnAmbient θ p) = balance p := by
  funext i
  simp only [balance, centralTurnAmbient, moment_phase, moment_phase_inv]

omit [Fintype ι] [Fintype κ] in
theorem tailMoment_centralTurnAmbient (θ : CentralPhases ι κ) (p : Ambient ι κ) :
    tailMoment (centralTurnAmbient θ p) = tailMoment p := by
  funext j
  cases j <;> exact moment_phase _ _

theorem centralTurnAmbient_mem (θ : CentralPhases ι κ) (x : cutLocus L A d 0) :
    centralTurnAmbient θ x.val ∈ cutLocus L A d 0 := by
  have ht : x.val.1 = 0 := x.property.1.2.trans Complex.ofReal_zero
  have hm : amount (centralTurnAmbient θ x.val) = amount x.val := by
    simp only [amount, centralTurnAmbient, moment_phase_inv, moment_phase]
  obtain ⟨v,hp,hv⟩ := x.property.1.1.1
  refine ⟨⟨⟨⟨v,(products_centralTurnAmbient θ x.val).trans hp,?_⟩,rfl,
      hm.trans x.property.1.1.2.2⟩, x.property.1.2⟩, ?_⟩
  · simp only [centralTurnAmbient, ht, zero_smul] at hv ⊢
    exact hv
  · rw [balance_centralTurnAmbient]
    exact x.property.2

def centralTurnCut (θ : CentralPhases ι κ) (x : cutLocus L A d 0) : cutLocus L A d 0 :=
  ⟨centralTurnAmbient θ x.val, centralTurnAmbient_mem θ x⟩

theorem centralTurnCut_interior (θ : CentralPhases ι κ) (x : cutLocus L A d 0)
    (hx : x.val ∈ centralInterior L A d) : (centralTurnCut θ x).val ∈ centralInterior L A d := by
  refine ⟨(centralTurnCut θ x).property, ?_, ?_,
    mul_ne_zero (Circle.coe_ne_zero _) hx.2.2.2.1,
    fun j => mul_ne_zero (Circle.coe_ne_zero _) (hx.2.2.2.2 j)⟩
  · change RegularLevel (balance (centralTurnAmbient θ x.val)) d
    rw [balance_centralTurnAmbient]
    exact hx.2.1
  · change ∀ i, products (centralTurnAmbient θ x.val) i ≠ 0
    rw [products_centralTurnAmbient]
    exact hx.2.2.1

theorem centralTurnCut_one (x : cutLocus L A d 0) : centralTurnCut 1 x = x := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext (funext fun i => one_mul _)
    (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => one_mul _) (one_mul _)))))
  change (1 : ℂ) / 1 * x.val.2.2.1 i = x.val.2.2.1 i
  rw [div_one, one_mul]

theorem centralTurnCut_mul (θ φ : CentralPhases ι κ) (x : cutLocus L A d 0) :
    centralTurnCut (θ * φ) x = centralTurnCut θ (centralTurnCut φ x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext (funext fun i => mul_assoc _ _ _)
    (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun j => mul_assoc _ _ _) (mul_assoc _ _ _)))))
  change (1 : ℂ) / ((θ.1 i : ℂ) * φ.1 i) * x.val.2.2.1 i =
    1 / θ.1 i * (1 / φ.1 i * x.val.2.2.1 i)
  rw [← mul_assoc, div_mul_div_comm, one_mul]

theorem continuous_centralTurnCut :
    Continuous (fun z : CentralPhases ι κ × cutLocus L A d 0 => centralTurnCut z.1 z.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun z : CentralPhases ι κ × cutLocus L A d 0 =>
    centralTurnAmbient z.1 z.2.val)
  unfold centralTurnAmbient
  fun_prop (disch := intro z; exact Circle.coe_ne_zero _)

variable (K : Subgroup (ι → Circle))

theorem centralTurnCut_rel (θ : CentralPhases ι κ) (x y : cutLocus L A d 0)
    (h : cutMk K x = cutMk K y) :
    cutMk K (centralTurnCut θ x) = cutMk K (centralTurnCut θ y) := by
  obtain ⟨r,hr,γ,he⟩ := (cutMk_eq K x y).mp h
  refine (cutMk_eq K _ _).mpr ⟨r,hr,γ,?_⟩
  change rotateAmbient κ (fun i => r i) γ γ (centralTurnAmbient θ x.val) =
    centralTurnAmbient θ y.val
  rw [← he]
  exact Prod.ext rfl (Prod.ext (funext fun _ => mul_left_comm _ _ _)
    (Prod.ext (funext fun _ => mul_left_comm _ _ _)
      (Prod.ext (funext fun _ => mul_left_comm _ _ _) (mul_left_comm _ _ _))))

def centralTurnOrbit (θ : CentralPhases ι κ) : CutOrbit L A d 0 K → CutOrbit L A d 0 K :=
  Quotient.lift (cutMk K ∘ centralTurnCut θ)
    (fun x y h => centralTurnCut_rel K θ x y (Quotient.sound h))

theorem centralTurnOrbit_mk (θ : CentralPhases ι κ) (x : cutLocus L A d 0) :
    centralTurnOrbit K θ (cutMk K x) = cutMk K (centralTurnCut θ x) := rfl

theorem centralTurnOrbit_one (u : CutOrbit L A d 0 K) : centralTurnOrbit K 1 u = u := by
  obtain ⟨x,rfl⟩ := cutMk_surjective K u
  rw [centralTurnOrbit_mk, centralTurnCut_one]

theorem centralTurnOrbit_mul (θ φ : CentralPhases ι κ) (u : CutOrbit L A d 0 K) :
    centralTurnOrbit K (θ * φ) u = centralTurnOrbit K θ (centralTurnOrbit K φ u) := by
  obtain ⟨x,rfl⟩ := cutMk_surjective K u
  rw [centralTurnOrbit_mk, centralTurnOrbit_mk, centralTurnOrbit_mk, centralTurnCut_mul]

theorem continuous_centralTurnOrbit :
    Continuous (fun z : CentralPhases ι κ × CutOrbit L A d 0 K => centralTurnOrbit K z.1 z.2) :=
  (cutMk_isQuotientMap K).continuous_lift_prod_right
    ((continuous_cutMk K).comp continuous_centralTurnCut)

theorem cutMomentMap_centralTurnOrbit (θ : CentralPhases ι κ) (u : CutOrbit L A d 0 K) :
    cutMomentMap L A d K (centralTurnOrbit K θ u) = cutMomentMap L A d K u := by
  obtain ⟨x,rfl⟩ := cutMk_surjective K u
  exact Prod.ext (balance_centralTurnAmbient θ x.val) (tailMoment_centralTurnAmbient θ x.val)

theorem centralTurnOrbit_mem (θ : CentralPhases ι κ) {u : CutOrbit L A d 0 K}
    (hu : u ∈ centralOpenOrbit L A d K) : centralTurnOrbit K θ u ∈ centralOpenOrbit L A d K := by
  obtain ⟨x,hx,rfl⟩ := hu
  exact ⟨_,centralTurnCut_interior θ x hx,rfl⟩

theorem centralTurnOrbit_trivial (θ : CentralPhases ι κ) (hr : θ.1 ∈ K) (hg : θ.2 = 1)
    (u : CutOrbit L A d 0 K) : centralTurnOrbit K θ u = u := by
  obtain ⟨x,rfl⟩ := cutMk_surjective K u
  rw [centralTurnOrbit_mk]
  refine ((cutMk_eq K _ _).mpr ⟨θ.1,hr,1,?_⟩).symm
  change rotateAmbient κ (fun i => θ.1 i) 1 1 x.val = centralTurnAmbient θ x.val
  unfold centralTurnAmbient
  rw [hg]
  rfl

/-- With nonvanishing products the common cutting phase is forced
to be one. Nonzero tail coordinates then detect all tail rotations. -/
theorem centralTurnOrbit_free [Nonempty ι] (θ : CentralPhases ι κ)
    (x : cutLocus L A d 0) (hp : ∀ i, products x.val i ≠ 0) (hy : x.val.2.2.2.2 ≠ 0)
    (hU : ∀ j, x.val.2.2.2.1 j ≠ 0) :
    centralTurnOrbit K θ (cutMk K x) = cutMk K x ↔ θ.1 ∈ K ∧ θ.2 = 1 := by
  refine ⟨fun h => ?_, fun h => centralTurnOrbit_trivial K θ h.1 h.2 _⟩
  obtain ⟨r,hr,γ,he⟩ := (cutMk_eq K x (centralTurnCut θ x)).mp h.symm
  change rotateAmbient κ (fun i => r i) γ γ x.val = centralTurnAmbient θ x.val at he
  have hγ : (γ : ℂ) = 1 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hf := congrFun ((congrArg products he).trans (products_centralTurnAmbient θ x.val)) i
    change (r i : ℂ) * x.val.2.1 i * ((γ : ℂ) / r i * x.val.2.2.1 i) =
      x.val.2.1 i * x.val.2.2.1 i at hf
    rw [mul_mul_mul_comm, mul_div_cancel₀ _ (Circle.coe_ne_zero _)] at hf
    exact mul_right_cancel₀ (hp i) (hf.trans (one_mul _).symm)
  have hθ : θ.1 = r := by
    funext i
    have hz : x.val.2.1 i ≠ 0 := left_ne_zero_of_mul (hp i)
    exact Circle.ext (mul_right_cancel₀ hz
      (congrArg (fun p : Ambient ι κ => p.2.1 i) he.symm))
  rw [hγ] at he
  refine ⟨hθ.symm ▸ hr, funext fun j => ?_⟩
  cases j with
  | none => exact Circle.ext (mul_right_cancel₀ hy
      (congrArg (fun p : Ambient ι κ => p.2.2.2.2) he.symm))
  | some j => exact Circle.ext (mul_right_cancel₀ (hU j)
      (congrArg (fun p : Ambient ι κ => p.2.2.2.1 j) he.symm))

theorem centralTurnOrbit_free_on [Nonempty ι] (θ : CentralPhases ι κ)
    {u : CutOrbit L A d 0 K} (hu : u ∈ centralOpenOrbit L A d K) :
    centralTurnOrbit K θ u = u ↔ θ.1 ∈ K ∧ θ.2 = 1 := by
  obtain ⟨x,hx,rfl⟩ := hu
  exact centralTurnOrbit_free K θ x hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2

end Cutting.Degeneration.Transport
