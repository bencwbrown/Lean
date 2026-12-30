module

public import Cutting.Degeneration.AnalyticProj
public import Cutting.Degeneration.ConePointOnto

/-!
# Separation in the complex topology of Proj

For two distinct closed points choose positive-degree sections vanishing
at just one of them, in opposite orders. Raising them to equal degree
gives a single ratio coordinate with values zero and one.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {R : Type} [CommRing R] [Algebra ℂ R]
  {𝒜 : ℕ → Submodule ℂ R} [GradedAlgebra 𝒜]
  {f g : R →ₐ[ℂ] ℂ} {hf : ConeNonzero 𝒜 f} {hg : ConeNonzero 𝒜 g}

/-- Closedness rules out every strict specialisation. Multiplying by
an element nonzero at the second point ensures positive degree. -/
private theorem positive_separator (h : conePoint 𝒜 f hf ≠ conePoint 𝒜 g hg) :
    ∃ m : ℕ, 0 < m ∧ ∃ a ∈ 𝒜 m, f a = 0 ∧ g a ≠ 0 := by
  have ⟨n,hn,b,hb,hne⟩ := hg
  by_contra! hs
  apply h
  have hl : conePrime 𝒜 f hf ≤ conePrime 𝒜 g hg := by
    intro x hx
    change x ∈ (conePrime 𝒜 f hf).asHomogeneousIdeal.toIdeal at hx
    change x ∈ (conePrime 𝒜 g hg).asHomogeneousIdeal.toIdeal
    rw [(conePrime 𝒜 f hf).asHomogeneousIdeal.isHomogeneous.mem_iff] at hx
    rw [(conePrime 𝒜 g hg).asHomogeneousIdeal.isHomogeneous.mem_iff]
    intro i
    have hi := (DirectSum.decompose 𝒜 x i).property
    rw [HomogeneousIdeal.mem_iff, mem_conePrime 𝒜 g hg hi]
    have he := (mem_conePrime 𝒜 f hf hi).mp (hx i)
    have hz := hs (i+n) (Nat.add_pos_right i hn) _ (SetLike.mul_mem_graded hi hb)
      (by rw [map_mul,he,zero_mul])
    rw [map_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_right hne
  have he := (ProjectiveSpectrum.le_iff_mem_closure 𝒜 _ _).mp hl
  rw [(conePrime_closed 𝒜 f hf).closure_eq, Set.mem_singleton_iff] at he
  exact Subtype.ext he.symm

theorem projRatio_separates (h : conePoint 𝒜 f hf ≠ conePoint 𝒜 g hg) :
    ∃ m : ℕ, ∃ a ∈ 𝒜 m, ∃ b ∈ 𝒜 m,
      f b ≠ 0 ∧ g b ≠ 0 ∧ f a / f b = 0 ∧ g a / g b = 1 := by
  obtain ⟨m,hm,a,ha,hfa,hga⟩ := positive_separator h
  obtain ⟨n,hn,b,hb,hgb,hfb⟩ := positive_separator h.symm
  have hb' : b ^ m ∈ 𝒜 (n • m) := by
    rw [show n • m = m • n by simp [mul_comm]]
    exact SetLike.pow_mem_graded _ hb
  have ha' := SetLike.pow_mem_graded n ha
  refine ⟨n • m,a^n,ha',a^n+b^m,Submodule.add_mem _ ha' hb',?_⟩
  simp only [map_add, map_pow, hfa, hgb, zero_pow hn.ne', zero_pow hm.ne',
    zero_add, add_zero, zero_div]
  exact ⟨pow_ne_zero _ hfb,pow_ne_zero _ hga,trivial,div_self (pow_ne_zero _ hga)⟩

variable (𝒜) [Algebra.FiniteType ℂ R]

instance : T2Space (AnalyticProj 𝒜) where
  t2 := by
    rintro ⟨p⟩ ⟨q⟩ h
    obtain ⟨f,hf,rfl⟩ := conePoint_onto 𝒜 p
    obtain ⟨g,hg,rfl⟩ := conePoint_onto 𝒜 q
    obtain ⟨m,a,ha,b,hb,hfb,hgb,hzero,hone⟩ :=
      projRatio_separates (show conePoint 𝒜 f hf ≠ conePoint 𝒜 g hg from
        fun he => h (congrArg AnalyticProj.mk he))
    obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation (zero_ne_one : (0 : ℂ) ≠ 1)
    refine ⟨projRatioSet 𝒜 a b U, projRatioSet 𝒜 a b V,
      isOpen_projRatioSet 𝒜 ha hb hU, isOpen_projRatioSet 𝒜 ha hb hV,
      ⟨f,hf,rfl,hfb,hzero.symm ▸ hu⟩, ⟨g,hg,rfl,hgb,hone.symm ▸ hv⟩, ?_⟩
    refine Set.disjoint_left.mpr ?_
    rintro ⟨r⟩ hr hs
    obtain ⟨e,he,rfl⟩ := conePoint_onto 𝒜 r
    exact Set.disjoint_left.mp hd ((mem_projRatioSet 𝒜 ha hb U e he).mp hr).2
      ((mem_projRatioSet 𝒜 ha hb V e he).mp hs).2

end Cutting.Degeneration
