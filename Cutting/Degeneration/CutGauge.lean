module

public import Cutting.Degeneration.CutOrbit
public import Cutting.Degeneration.HorizontalMoments

/-!
# Varying phases between lifts on the regular cut

Each pair has at least one nonzero entry. Strict slack makes some
product, transverse entry or auxiliary coordinate nonzero as well.
Thus all compensating phases are differentiable when the lifts are,
even at points mapping to faces of a reduced simplex.
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology Set
namespace Cutting.Degeneration.Transport

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {L : Axis κ →L[ℂ] (ι → ℂ)} {A : Set (ι → ℝ)} {d t : ℝ}
variable {x : V}

private theorem differential_factor {a b c : V → ℂ}
    (hb : DifferentiableAt ℝ b x) (hc : DifferentiableAt ℝ c x)
    (hn : b x ≠ 0) (he : ∀ᶠ y in 𝓝 x, a y * b y = c y) :
    DifferentiableAt ℝ a x := by
  have hd : DifferentiableAt ℝ (fun y => c y / b y) x := by
    simp only [div_eq_mul_inv]
    exact hc.mul (hb.inv hn)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hb.continuousAt.eventually_ne hn,he] with y hy h
  exact (eq_div_iff hy).mpr h

private theorem active_anchor {p : Ambient ι κ} (hr : RegularLevel (balance p) d)
    (hc : amount p = d) :
    p.2.2.2.2 ≠ 0 ∨ (∃ j, p.2.2.2.1 j ≠ 0) ∨ ∃ i, p.2.1 i * p.2.2.1 i ≠ 0 := by
  by_contra! he
  have hpairs (i : ι) : coordMoment (p.2.1 i) = 0 ∨ coordMoment (p.2.2.1 i) = 0 := by
    rcases mul_eq_zero.mp (he.2.2 i) with hz|hw
    · exact .inl (by rw [hz,coordMoment_zero])
    · exact .inr (by rw [hw,coordMoment_zero])
  have hsl := (Cutting.Hypertoric.realSlack_eq_sum_iff (a := fun i => coordMoment (p.2.1 i))
    (b := fun i => coordMoment (p.2.2.1 i)) (fun _ => coordMoment_nonneg _)
    (fun _ => coordMoment_nonneg _)).mpr hpairs
  exact hr.1.ne (hsl.trans (by simpa [amount,he.1,he.2.1] using hc))

theorem cut_gauge (K : Subgroup (ι → Circle)) (p q : V → cutLocus L A d t)
    (hr : RegularLevel (balance (p x).val) d)
    (hp : DifferentiableAt ℝ (fun y => (p y).val) x)
    (hq : DifferentiableAt ℝ (fun y => (q y).val) x)
    (he : ∀ᶠ y in 𝓝 x, cutMk K (p y) = cutMk K (q y)) :
    ∃ (r : V → ι → Circle) (g : V → Circle), (∀ y, r y ∈ K) ∧
      (∀ᶠ y in 𝓝 x, rotateAmbient κ (fun i => r y i) (g y) (g y) (p y).val = (q y).val) ∧
      DifferentiableAt ℝ (fun y => (g y : ℂ)) x ∧
      ∀ i, DifferentiableAt ℝ (fun y => (r y i : ℂ)) x := by
  classical
  have hall (y : V) : ∃ (r : ι → Circle) (g : Circle), r ∈ K ∧
      (cutMk K (p y) = cutMk K (q y) →
        rotateAmbient κ (fun i => r i) g g (p y).val = (q y).val) := by
    by_cases h : cutMk K (p y) = cutMk K (q y)
    · obtain ⟨r,hk,g,ha⟩ := (cutMk_eq K _ _).mp h
      exact ⟨r,g,hk,fun _ => ha⟩
    exact ⟨1,1,K.one_mem,fun ha => (h ha).elim⟩
  choose r g hK h using hall
  have hgauge := he.mono h
  have h₁ := hp.hasFDerivAt
  have h₂ := hq.hasFDerivAt
  have pz (i : ι) := (hasFDerivAt_pi'.mp h₁.snd.fst i).differentiableAt
  have pw (i : ι) := (hasFDerivAt_pi'.mp h₁.snd.snd.fst i).differentiableAt
  have qz (i : ι) := (hasFDerivAt_pi'.mp h₂.snd.fst i).differentiableAt
  have qw (i : ι) := (hasFDerivAt_pi'.mp h₂.snd.snd.fst i).differentiableAt
  have hz (i : ι) : ∀ᶠ y in 𝓝 x, (r y i : ℂ) * (p y).val.2.1 i = (q y).val.2.1 i :=
    hgauge.mono fun _ hy => congrArg (fun a => a.2.1 i) hy
  have hw (i : ι) : ∀ᶠ y in 𝓝 x,
      (g y : ℂ) * (p y).val.2.2.1 i = (r y i : ℂ) * (q y).val.2.2.1 i := by
    filter_upwards [hgauge] with y hy
    rw [← hy]
    change _ = (r y i : ℂ) * ((g y : ℂ) / r y i * (p y).val.2.2.1 i)
    rw [← mul_assoc,mul_div_cancel₀ _ (Circle.coe_ne_zero _)]
  have hg : DifferentiableAt ℝ (fun y => (g y : ℂ)) x := by
    rcases active_anchor hr (p x).property.1.1.2.2 with hy|⟨j,hU⟩|⟨i,hp'⟩
    · exact differential_factor h₁.snd.snd.snd.snd.differentiableAt
        h₂.snd.snd.snd.snd.differentiableAt hy
        (hgauge.mono fun _ hy' => congrArg (fun a => a.2.2.2.2) hy')
    · exact differential_factor (hasFDerivAt_pi'.mp h₁.snd.snd.snd.fst j).differentiableAt
        (hasFDerivAt_pi'.mp h₂.snd.snd.snd.fst j).differentiableAt hU
        (hgauge.mono fun _ hy' => congrArg (fun a => a.2.2.2.1 j) hy')
    · apply differential_factor ((pz i).mul (pw i)) ((qz i).mul (qw i)) hp'
      filter_upwards [hz i,hw i] with y hzy hwy
      change (g y : ℂ) * ((p y).val.2.1 i * (p y).val.2.2.1 i) =
        (q y).val.2.1 i * (q y).val.2.2.1 i
      rw [mul_left_comm,hwy,← mul_assoc,mul_comm _ (r y i : ℂ),hzy]
  refine ⟨r,g,hK,hgauge,hg,fun i => ?_⟩
  rcases active_pair hr (p x).property.1.1 i with hzi|hwi
  · exact differential_factor (pz i) (qz i) hzi (hz i)
  have hn : (q x).val.2.2.1 i ≠ 0 :=
    right_ne_zero_of_mul ((hw i).self_of_nhds.symm.trans_ne (mul_ne_zero (Circle.coe_ne_zero _) hwi))
  exact differential_factor (qw i) (hg.mul (pw i)) hn ((hw i).mono fun _ h' => h'.symm)

end Cutting.Degeneration.Transport
