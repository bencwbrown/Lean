module

public import Cutting.Degeneration.ChartSubmersion
public import Cutting.Degeneration.TransportCompact
public import Cutting.Degeneration.TransportFamily
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Ring

/-! # One coordinate neighbourhood of the entire regular joint level

In the free coordinates (τ,u,(q,s),y) only the chosen entries u have
to be nonzero. In particular the chart never divides by τ, 1 - τ or q.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d : ℝ}

variable {R : (ι → ℂ) →L[ℂ] Axis κ}

/-- Read s as the sum of the transverse part of the inverse image and U. -/
def readChart (R : (ι → ℂ) →L[ℂ] Axis κ) (ℓ : ι → ℝ) (a : Ambient ι κ) : Model ι κ :=
  (a.1, chosen ℓ a, ((R (products a)).1, (R (products a)).2 + a.2.2.2.1), a.2.2.2.2)

def domain (ι κ : Type*) := {b : Model ι κ | ∀ i, b.2.1 i ≠ 0}

def axisPoint (b : Model ι κ) : Axis κ := (b.2.2.1.1, b.1 • b.2.2.1.2)

/-- Recover the missing entry of every pair and put U = (1 - τ)s. -/
def writeChart (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (b : Model ι κ) : Ambient ι κ :=
  (b.1, fun i => if 0 < ℓ i then b.2.1 i else L (axisPoint b) i / b.2.1 i,
    fun i => if 0 < ℓ i then L (axisPoint b) i / b.2.1 i else b.2.1 i,
    (1 - b.1) • b.2.2.1.2, b.2.2.2)

theorem domain_open (ι κ : Type*) [Fintype ι] [Fintype κ] :
    IsOpen (domain ι κ) := by
  simp only [domain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (show Continuous fun b : Model ι κ => b.2.1 i by fun_prop) continuous_const

theorem readChart_smooth (R : (ι → ℂ) →L[ℂ] Axis κ) (ℓ : ι → ℝ) :
    ContDiff ℂ ∞ (readChart R ℓ) := by
  have hp := R.contDiff.comp (products_smooth (ι := ι) (κ := κ))
  exact contDiff_fst.prodMk ((chosen_smooth ℓ).prodMk
    ((hp.fst.prodMk (hp.snd.add (by fun_prop))).prodMk (by fun_prop)))

theorem writeChart_smooth (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    {b : Model ι κ} (hb : b ∈ domain ι κ) : ContDiffAt ℂ ∞ (writeChart L ℓ) b := by
  have hp : ContDiff ℂ ∞ (fun t : Model ι κ => L (axisPoint t)) := by
    unfold axisPoint
    fun_prop
  have hu (i : ι) : ContDiff ℂ ∞ (fun t : Model ι κ => t.2.1 i) := by fun_prop
  have hq (i : ι) : ContDiffAt ℂ ∞
      (fun t : Model ι κ => L (axisPoint t) i / t.2.1 i) b :=
    (contDiff_pi.mp hp i).contDiffAt.div (hu i).contDiffAt (hb i)
  unfold writeChart
  refine contDiffAt_fst.prodMk (ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ (by fun_prop)))
  · refine contDiffAt_pi.mpr fun i => ?_
    by_cases hi : 0 < ℓ i
    · simp only [ite_eq_left hi]
      exact (hu i).contDiffAt
    · simp only [ite_eq_right hi]
      exact hq i
  · refine contDiffAt_pi.mpr fun i => ?_
    by_cases hi : 0 < ℓ i
    · simp only [ite_eq_left hi]
      exact hq i
    · simp only [ite_eq_right hi]
      exact (hu i).contDiffAt

omit [Fintype ι] [Fintype κ] in
theorem chart_products (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ)
    {b : Model ι κ} (hb : b ∈ domain ι κ) :
    products (writeChart L ℓ b) = L (axisPoint b) := by
  funext i
  simp only [products, writeChart]
  split
  · exact mul_div_cancel₀ _ (hb i)
  · exact div_mul_cancel₀ _ (hb i)

omit [Fintype ι] [Fintype κ] in
theorem chart_chosen (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) (b : Model ι κ) :
    chosen ℓ (writeChart L ℓ b) = b.2.1 := by
  funext i
  by_cases h : 0 < ℓ i <;> simp [chosen, writeChart, h]

omit [Fintype ι] [Fintype κ] in
theorem write_maps (L : Axis κ →L[ℂ] (ι → ℂ)) (ℓ : ι → ℝ) :
    Set.MapsTo (writeChart L ℓ) (domain ι κ) (patch L ℓ) := by
  intro b hb
  refine ⟨⟨axisPoint b, chart_products L ℓ hb, ?_⟩, ?_⟩
  · exact smul_comm (1 - b.1) b.1 b.2.2.1.2
  · intro i
    rw [chart_chosen]
    exact hb i

omit [Fintype ι] [Fintype κ] in
theorem read_write (hR : Function.LeftInverse R L) (ℓ : ι → ℝ)
    {b : Model ι κ} (hb : b ∈ domain ι κ) :
    readChart R ℓ (writeChart L ℓ b) = b := by
  rw [readChart, chart_chosen, chart_products L ℓ hb, hR]
  dsimp only [writeChart, axisPoint]
  rw [← add_smul, add_sub_cancel, one_smul]

omit [Fintype ι] [Fintype κ] in
theorem write_read (hR : Function.LeftInverse R L) {a : Ambient ι κ} (ha : a ∈ patch L ℓ) :
    writeChart L ℓ (readChart R ℓ a) = a := by
  obtain ⟨hp, hv⟩ := recover hR ha.1
  have ha₁ : a.1 • ((R (products a)).2 + a.2.2.2.1) = (R (products a)).2 := by
    rw [smul_add, ← hv, ← add_smul, add_sub_cancel, one_smul]
  have ha₂ : (1 - a.1) • ((R (products a)).2 + a.2.2.2.1) = a.2.2.2.1 := by
    rw [smul_add, hv, ← add_smul, add_sub_cancel, one_smul]
  have he : L (axisPoint (readChart R ℓ a)) = products a := by
    dsimp only [axisPoint, readChart]
    rw [ha₁]
    exact hp.symm
  rw [writeChart, he]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
    (Prod.ext ha₂ rfl)))
  · have hn := ha.2 i
    dsimp only [readChart, chosen, products] at hn ⊢
    by_cases hi : 0 < ℓ i
    · simp [hi]
    · simp only [ite_eq_right hi] at hn ⊢
      exact mul_div_cancel_right₀ _ hn
  · have hn := ha.2 i
    dsimp only [readChart, chosen, products] at hn ⊢
    by_cases hi : 0 < ℓ i
    · simp only [ite_eq_left hi] at hn ⊢
      exact mul_div_cancel_left₀ _ hn
    · simp [hi]

end Cutting.Degeneration.Transport

/-!
## Holomorphic submersion on a neighbourhood of a regular level

The same chart works for every complex parameter. The free parameter
curve witnesses surjectivity of the differential explicitly. It is a
curve in the family, without the real moment constraints.
-/

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open scoped Manifold
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d : ℝ}

variable {R : (ι → ℂ) →L[ℂ] Axis κ}

theorem ambientChart (hR : Function.LeftInverse R L) (ℓ : ι → ℝ) :
    ∃ e : OpenPartialHomeomorph (patch L ℓ) (Model ι κ), e.source = Set.univ ∧
      e.target = domain ι κ ∧ (∀ x, e x = readChart R ℓ x.val) ∧
      ∀ y ∈ domain ι κ, (e.symm y).val = writeChart L ℓ y := by
  have hm : Set.MapsTo (readChart R ℓ) (patch L ℓ) (domain ι κ) := fun _ hx => hx.2
  have hi : ContinuousOn (writeChart L ℓ) (domain ι κ) :=
    fun _ hy => (writeChart_smooth L ℓ hy).continuousAt.continuousWithinAt
  apply chartFromAmbient (domain_open ι κ) _ _ (readChart_smooth R ℓ).continuous hi hm
    (write_maps L ℓ) (fun _ => write_read hR) (fun _ => read_write hR ℓ)
  have hn : (0, (fun _ => 1), 0, 0) ∈ domain ι κ := fun _ => one_ne_zero
  exact ⟨_, write_maps L ℓ hn⟩

/-- The open part of the family selected by the signs, in the actual
ambient topology. The smooth structure agrees with the ambient one. -/
theorem upstairsSubmersion (hL : Function.Injective L) (ℓ : ι → ℝ) :
    ∃ cs : ChartedSpace (Model ι κ) (patch L ℓ), letI := cs
      IsManifold 𝓘(ℂ, Model ι κ) ∞ (patch L ℓ) ∧
      Manifold.IsSubmersion 𝓘(ℂ, Model ι κ) 𝓘(ℂ, ℂ) ∞
        (fun a : patch L ℓ => a.val.1) ∧
      ContMDiff 𝓘(ℂ, Model ι κ) 𝓘(ℂ, Ambient ι κ) ∞
        (Subtype.val : patch L ℓ → Ambient ι κ) ∧
      ∀ (p : Model ι κ → patch L ℓ) (b : Model ι κ),
        ContMDiffAt 𝓘(ℂ, Model ι κ) 𝓘(ℂ, Model ι κ) ∞ p b ↔
          ContDiffAt ℂ ∞ (fun x => (p x).val) b := by
  obtain ⟨R, hR⟩ := decoder_exists hL
  obtain ⟨e, hs, ht, hf, hg⟩ := ambientChart hR ℓ
  obtain ⟨cs, hm, hp, ha⟩ := chartSubmersion ℂ e hs (fun a => a.val.1)
    (fun a => congrArg Prod.fst (hf a))
  have hi : ContDiffOn ℂ ∞ (writeChart L ℓ) e.target := by
    rw [ht]
    exact fun _ hy => (writeChart_smooth L ℓ hy).contDiffWithinAt
  rw [← ht] at hg
  exact ⟨cs, hm, hp, chartSmoothInclusion hs ha hi hg,
    chartSmooth_iff hs ha hi hg (readChart_smooth R ℓ) hf⟩

/-- Vary only the parameter in the chart. This gives an actual smooth
right inverse through the specified point, even on the face q = 0. -/
theorem parameter_section (hL : Function.Injective L) {a : Ambient ι κ}
    (ha : a ∈ patch L ℓ) :
    ∃ p : ℂ → Ambient ι κ, ContDiff ℂ ∞ p ∧ p a.1 = a ∧
      (∀ t, p t ∈ patch L ℓ) ∧ (∀ t, (p t).1 = t) ∧
      ∀ t u, (fderiv ℂ p t u).1 = u := by
  obtain ⟨R, hR⟩ := decoder_exists hL
  let c : ℂ → Model ι κ := fun t => (t, (readChart R ℓ a).2)
  let p := writeChart L ℓ ∘ c
  have hc (t : ℂ) : c t ∈ domain ι κ := ha.2
  have hd : ContDiff ℂ ∞ p := contDiff_iff_contDiffAt.mpr fun t =>
    (writeChart_smooth L ℓ (hc t)).comp t (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨p, hd, write_read hR ha, fun t => write_maps L ℓ (hc t), fun _ => rfl, ?_⟩
  intro t u
  have he := (hd.differentiable (by simp) t).hasFDerivAt.fst
  have hi : (fun t => (p t).1) = id := rfl
  rw [hi] at he
  exact DFunLike.congr_fun (he.unique (hasFDerivAt_id _)) u

end Cutting.Degeneration.Transport

/-!
## A uniform bound for the lifts of the unit parameter velocity

A single choice of the sign chart covers the compact joint level over
the closed real segment. Varying only the first chart coordinate gives
a lift whose velocity is continuous there. The norm below is the product
norm in the original ambient coordinates. The curves lie in the complex
family and need not preserve the real moments away from the marked point.
-/

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {L : Axis κ →L[ℂ] (ι → ℂ)} {ℓ : ι → ℝ} {d : ℝ}

/-- Uniform right-inverse estimate through both endpoint fibres at a
fixed regular residual value. -/
theorem uniform_lift (hL : Function.Injective L) (h : RegularLevel ℓ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ segment L ℓ d, ∃ p : ℂ → Ambient ι κ,
      ContDiff ℂ ∞ p ∧ p a.1 = a ∧ (∀ t, p t ∈ patch L ℓ) ∧
      (∀ t, (p t).1 = t) ∧ (fderiv ℂ p a.1 1).1 = 1 ∧ ‖fderiv ℂ p a.1 1‖ ≤ C := by
  obtain ⟨R, hR⟩ := decoder_exists hL
  let v : Model ι κ := (1, 0)
  let lift := fun a => fderiv ℂ (writeChart L ℓ) (readChart R ℓ a) v
  have ht : ContinuousOn lift (segment L ℓ d) := by
    intro a ha
    have he : readChart R ℓ a ∈ domain ι κ := (joint_subset_patch h ha.1).2
    have hw := (writeChart_smooth L ℓ he).continuousAt_fderiv (by simp)
    have hc := hw.comp (readChart_smooth R ℓ).continuous.continuousAt
    exact (hc.clm_apply (continuousAt_const (y := v))).continuousWithinAt
  obtain ⟨C, hC⟩ := (segment_compact hL ℓ d).exists_bound_of_continuousOn ht
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha
  have hp := joint_subset_patch h ha.1
  let c : ℂ → Model ι κ := fun t => (t, (readChart R ℓ a).2)
  let p := writeChart L ℓ ∘ c
  have hc (t : ℂ) : c t ∈ domain ι κ := hp.2
  have hd : ContDiff ℂ ∞ p := contDiff_iff_contDiffAt.mpr fun t =>
    (writeChart_smooth L ℓ (hc t)).comp t (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨p, hd, write_read hR hp, fun t => write_maps L ℓ (hc t), fun _ => rfl, ?_, ?_⟩
  · have he := (hd.differentiable (by simp) a.1).hasFDerivAt.fst
    have hi : (fun t => (p t).1) = id := rfl
    rw [hi] at he
    exact DFunLike.congr_fun (he.unique (hasFDerivAt_id _)) 1
  · have hdw := ((writeChart_smooth L ℓ (hc a.1)).differentiableAt (by simp)).hasFDerivAt
    have hdc := (hasFDerivAt_id (𝕜 := ℂ) a.1).prodMk
      (hasFDerivAt_const (𝕜 := ℂ) (readChart R ℓ a).2 a.1)
    have he : fderiv ℂ p a.1 1 = lift a :=
      DFunLike.congr_fun (hdw.comp a.1 hdc).fderiv 1
    rw [he]
    exact (hC a ha).trans (le_max_left _ _)

end Cutting.Degeneration.Transport
