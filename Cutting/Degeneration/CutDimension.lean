module

public import Cutting.Degeneration.GraphDimension
public import Cutting.Degeneration.GaugeDimension

/-!
# Common dimension of the local quotient models

Varying the residual balance adds one real direction per independent
normal row. Removing the compact orbit retains one more direction
per row and removes the cutting circle. This leaves a space of even
dimension independent of the representative and parameter.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration.Transport

variable {ι σ κ : Type} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {U : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {W : σ → ι → ℤ} {p : Ambient ι κ} {ℓ : ι → ℝ} {t d : ℝ}
variable [Fintype σ] [DecidableEq σ]

omit [Fintype κ] in
theorem split_real_ranks (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0) :
    Function.Injective U ∧ Function.Surjective (angularMap W) := by
  have hs (j k) : ∑ i, (W j i : ℝ) * (B k i : ℝ) = if j = k then 1 else 0 := by
    exact_mod_cast hsplit j k
  have hleft (y : σ → ℝ) (k : σ) : ∑ i, U y i * (B k i : ℝ) = y k := by
    simp only [hw, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hs]
  constructor
  · intro y z he
    funext k
    rw [← hleft y k,he,hleft]
  intro y
  refine ⟨fun i => ∑ k, y k * (B k i : ℝ),funext fun j => ?_⟩
  change ∑ i, (W j i : ℝ) * (∑ k, y k * (B k i : ℝ)) = y j
  simp only [Finset.mul_sum]
  simp_rw [mul_left_comm (W j _ : ℝ) (y _)]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum,hs]

theorem cut_dimension (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hL : Function.Injective L) (hp : p ∈ levelAt L ℓ d t) (hr : RegularLevel ℓ d) :
    Module.finrank ℝ (graphPlane U L (graphLift hL p)) =
      2 * (Fintype.card σ + Fintype.card κ + 1) + Module.finrank ℝ (gaugePlane W p) := by
  obtain ⟨hi,hs⟩ := split_real_ranks hw B hsplit
  have hv := gaugePlane_dimension hs hL hp hr
  rw [graphPlane_dimension hi hL hp hr,verticalDim]
  omega

/-- A retraction onto the local representatives has the expected rank
when its differential on the level kills exactly the gauge plane. -/
theorem graph_rank (hw : ∀ y i, U y i = ∑ j, y j * (W j i : ℝ))
    (B : σ → ι → ℤ) (hsplit : ∀ j k, ∑ i, W j i * B k i = if j = k then 1 else 0)
    (hL : Function.Injective L) (hp : p ∈ levelAt L ℓ d t) (hr : RegularLevel ℓ d)
    (D : Ambient ι κ →L[ℝ] Ambient ι κ)
    (hker : ∀ u : graphPlane U L (graphLift hL p), D u.val.1 = 0 ↔ u.val.1 ∈ gaugePlane W p)
    (hin : ∀ b ∈ gaugePlane W p, ∃ u : graphPlane U L (graphLift hL p), u.val.1 = b)
    (honto : ∀ b, ∃ u : graphPlane U L (graphLift hL p), D u.val.1 = D b) :
    Module.finrank ℝ (LinearMap.range D.toLinearMap) =
      2 * (Fintype.card σ + Fintype.card κ + 1) := by
  let S := graphPlane U L (graphLift hL p)
  let P : S →ₗ[ℝ] Ambient ι κ := (LinearMap.fst ℝ (Ambient ι κ) (Axis κ)).comp S.subtype
  let F := D.toLinearMap.comp P
  have hF : LinearMap.range F = LinearMap.range D.toLinearMap := by
    ext b
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨P u,rfl⟩
    rintro ⟨a,rfl⟩
    exact honto a
  let G := P.domRestrict F.ker
  have hG : LinearMap.range G = gaugePlane W p := by
    ext b
    constructor
    · rintro ⟨u,rfl⟩
      exact (hker u.val).mp u.property
    intro hb
    obtain ⟨u,hu⟩ := hin b hb
    exact ⟨⟨u,(hker u).mpr (hu.symm ▸ hb)⟩,hu⟩
  have hi : Function.Injective G := fun _ _ h => Subtype.ext (graphPlane_fst_injective U hL p h)
  have hk : Module.finrank ℝ F.ker = Module.finrank ℝ (gaugePlane W p) := by
    rw [← hG,LinearMap.finrank_range_of_inj hi]
  have h := F.finrank_range_add_finrank_ker
  rw [hF,hk] at h
  exact Nat.add_right_cancel (h.trans (cut_dimension hw B hsplit hL hp hr))

end Cutting.Degeneration.Transport
