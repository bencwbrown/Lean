module

public import Cutting.Degeneration.ConePoint
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Equality of projective points and the grading action

The supported degrees need not contain one. The least positive
difference d of supported degrees divides every supported degree.
Comparing two elements whose degrees differ by d determines the
desired scalar up to a d-th root of unity.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

variable {𝒜 : ℕ → Submodule K R} [GradedAlgebra 𝒜] {f g : R →ₐ[K] K}

omit [GradedAlgebra 𝒜] in
private theorem cone_compare (he : ∀ m : ℕ, ∀ a ∈ 𝒜 m, f a = 0 ↔ g a = 0)
    {m : ℕ} {x y : R} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 m) :
    f x * g y = f y * g x := by
  have h : f (f x • y - f y • x) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, mul_comm (f x), sub_self]
  have hg := (he m _
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx))).mp h
  simpa only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] using hg

private def DegreeGap (𝒜 : ℕ → Submodule K R) (f : R →ₐ[K] K) (d : ℕ) : Prop :=
  0 < d ∧ ∃ m : ℕ, (∃ a ∈ 𝒜 (m+d), f a ≠ 0) ∧ (∃ b ∈ 𝒜 m, f b ≠ 0)

private theorem gap_dvd {d : ℕ} (hd : DegreeGap 𝒜 f d)
    (hmin : ∀ j, DegreeGap 𝒜 f j → d ≤ j)
    {k : ℕ} {x : R} (hx : x ∈ 𝒜 k) (hn : f x ≠ 0) : d ∣ k := by
  obtain ⟨hpos,m,⟨a,ha,hfa⟩,⟨b,hb,hfb⟩⟩ := hd
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  let q := k/d
  have h : DegreeGap 𝒜 f (k%d) := by
    refine ⟨Nat.pos_of_ne_zero hne,q*(m+d),⟨x * b^q,?_,?_⟩,⟨a^q,?_,?_⟩⟩
    · have he : q*(m+d)+k%d = k+q•m := by
        rw [mul_add, mul_comm q d, add_assoc, add_comm (d*q), Nat.mod_add_div,
          add_comm, smul_eq_mul]
      rw [he]
      exact SetLike.mul_mem_graded hx (SetLike.pow_mem_graded q hb)
    · rw [map_mul,map_pow]
      exact mul_ne_zero hn (pow_ne_zero _ hfb)
    · exact SetLike.pow_mem_graded q ha
    · rw [map_pow]
      exact pow_ne_zero _ hfa
  exact (Nat.mod_lt k hpos).not_ge (hmin _ h)

theorem conePoint_scale [IsAlgClosed K] {hf : ConeNonzero 𝒜 f} {hg : ConeNonzero 𝒜 g}
    (h : conePoint 𝒜 f hf = conePoint 𝒜 g hg) :
    ∃ c : K, c ≠ 0 ∧ ∀ m : ℕ, ∀ a ∈ 𝒜 m, f a = c^m * g a := by
  classical
  have he := conePoint_eq_iff.mp h
  have hex : ∃ d, DegreeGap 𝒜 f d := by
    obtain ⟨m,hm,a,ha,hn⟩ := hf
    exact ⟨m,hm,0,⟨a,by rwa [zero_add],hn⟩,⟨1,SetLike.one_mem_graded _,by simp⟩⟩
  let d := Nat.find hex
  have hd : DegreeGap 𝒜 f d := Nat.find_spec hex
  have hdvd : ∀ {k : ℕ} {x : R}, x ∈ 𝒜 k → f x ≠ 0 → d ∣ k :=
    gap_dvd hd (fun _ hj => Nat.find_min' hex hj)
  obtain ⟨hpos,m,⟨a,ha,hfa⟩,⟨b,hb,hfb⟩⟩ := hd
  have hga : g a ≠ 0 := (he _ a ha).not.mp hfa
  have hgb : g b ≠ 0 := (he _ b hb).not.mp hfb
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (f a * g b / (f b * g a)) hpos
  have hc' : c ≠ 0 := by
    intro hz
    rw [hz,zero_pow hpos.ne'] at hc
    exact (div_ne_zero (mul_ne_zero hfa hgb) (mul_ne_zero hfb hga)) hc.symm
  refine ⟨c,hc',fun k x hx => ?_⟩
  by_cases hn : f x = 0
  · rw [hn,(he k x hx).mp hn,mul_zero]
  obtain ⟨q,rfl⟩ := hdvd hx hn
  have hv : x * b^q ∈ 𝒜 (q • (m+d)) := by
    rw [smul_eq_mul,mul_add,mul_comm q d,add_comm]
    exact SetLike.mul_mem_graded hx (SetLike.pow_mem_graded q hb)
  have hr := cone_compare he hv (SetLike.pow_mem_graded q ha)
  simp only [map_mul, map_pow] at hr
  rw [pow_mul,hc,div_pow,mul_pow,mul_pow,div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero (pow_ne_zero _ hfb) (pow_ne_zero _ hga))]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hr

end Cutting.Degeneration
