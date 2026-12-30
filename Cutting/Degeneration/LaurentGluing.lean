module

public import Cutting.Degeneration.ConeSections

/-!
# Gluing sections using Laurent coordinates

Write a local section in the frame given by the mth power of a degree N
element. After applying a map which makes the chart denominators units,
the overlap identities give one common Laurent expression. If each such
expression comes from the homogeneous piece of degree mN, the local
sections arise from a single homogeneous element. For the label cone
the required image criterion follows by testing its walls.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

open AddMonoidAlgebra

/-- Cross multiplication in the homogeneous ring suffices. Only the target
needs to admit inverses of the images of the frame elements. -/
theorem graded_laurent_gluing {R A T I : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing T] [Nonempty I] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (g : A →+* T) (hinj : ∀ r, Set.InjOn g (𝒜 r : Set A))
    (N m : ℕ) (f : I → 𝒜 N) (hunit : ∀ i, IsUnit (g (f i).val))
    (htest : ∀ F : T, (∀ i, ∃ l : ℕ, ∃ x ∈ 𝒜 (m * N + l * N),
        g x = F * g (f i).val ^ l) → ∃ x ∈ 𝒜 (m * N), g x = F)
    (k : I → ℕ) (a : ∀ i, 𝒜 (k i * N))
    (hcompat : ∀ i j, (a i).val * (f i).val ^ m * (f j).val ^ k j =
      (a j).val * (f j).val ^ m * (f i).val ^ k i) :
    ∃ x : 𝒜 (m * N), ∀ i, x.val * (f i).val ^ k i = (a i).val * (f i).val ^ m := by
  obtain ⟨j⟩ := ‹Nonempty I›
  obtain ⟨u, hu⟩ := ((hunit j).pow (k j)).exists_left_inv
  let b (i : I) := (a i).val * (f i).val ^ m
  let F := g (b j) * u
  have he (i : I) : g (b i) = F * g (f i).val ^ k i := by
    have h := congrArg g (hcompat i j)
    change g (b i * (f j).val ^ k j) = g (b j * (f i).val ^ k i) at h
    rw [map_mul g (b i), map_mul g (b j), map_pow, map_pow] at h
    apply ((hunit j).pow (k j)).mul_right_cancel
    rw [h, mul_right_comm F, show F = g (b j) * u from rfl, mul_assoc (g (b j)) u, hu, mul_one]
  have hb (i : I) : b i ∈ 𝒜 (m * N + k i * N) := by
    rw [add_comm]
    exact SetLike.mul_mem_graded (a i).property (SetLike.pow_mem_graded m (f i).property)
  obtain ⟨x, hx, hg⟩ := htest F (fun i => ⟨k i, b i, hb i, he i⟩)
  refine ⟨⟨x, hx⟩, fun i => hinj _ ?_ (hb i) ?_⟩
  · exact SetLike.mul_mem_graded hx (SetLike.pow_mem_graded (k i) (f i).property)
  · change g (x * (f i).val ^ k i) = g (b i)
    rw [map_mul, map_pow, hg, he]

variable {ι M : Type} [Fintype ι] [AddCommGroup M]
  (L : M →+ (ι → ℤ)) (lam : ι → ℤ) (d : ℤ) (n : ℕ)
  (p : labelCone L lam d n) (hp : StrictLabel L lam d n p)
  (K : Type) [CommRing K]

/-- The degree N element defining the standard open of a monomial label. -/
def coneSectionMonomial (N : ℕ) (i : {a : labelCone L lam d n // a.val.1.toNat = N}) :
    coneGrade L lam d n K N :=
  ⟨single i.val 1, by
    simpa only [i.property] using monomial_mem_coneGrade L lam d n K i.val⟩

include hp in
/-- For a sufficiently divisible degree N the monomial frames exist, and
compatible fractions in their mth powers come from the piece of degree mN. -/
theorem exists_cone_gluing_degree :
    ∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, 0 < N → D ∣ N →
      Nonempty {a : labelCone L lam d n // a.val.1.toNat = N} ∧
      ∀ (m : ℕ) (k : {a : labelCone L lam d n // a.val.1.toNat = N} → ℕ)
          (a : ∀ i, coneGrade L lam d n K (k i * N)),
        let f := coneSectionMonomial L lam d n K N
        (∀ i j, (a i).val * (f i).val ^ m * (f j).val ^ k j =
          (a j).val * (f j).val ^ m * (f i).val ^ k i) →
        ∃ x : coneGrade L lam d n K (m * N),
          ∀ i, x.val * (f i).val ^ k i = (a i).val * (f i).val ^ m := by
  obtain ⟨D, hD, H⟩ := exists_cone_section_degree L lam d n p hp K
  have hpos : 0 < p.val.1.toNat := by have := hp.1; omega
  refine ⟨D * p.val.1.toNat, Nat.mul_pos hD hpos, ?_⟩
  intro N hN hdiv
  have hD' := (dvd_mul_right D p.val.1.toNat).trans hdiv
  have hn : Nonempty {a : labelCone L lam d n // a.val.1.toNat = N} := by
    obtain ⟨s, hs⟩ := (dvd_mul_left p.val.1.toNat D).trans hdiv
    refine ⟨⟨s • p, ?_⟩⟩
    change (coneDegree L lam d n) (s • p) = N
    rw [map_nsmul, smul_eq_mul, mul_comm]
    exact hs.symm
  refine ⟨hn, fun m => graded_laurent_gluing (coneGrade L lam d n K)
    (torusMap L lam d n K).toRingHom
    (torusMap_injOn L lam d n K _ (mem_coneGrade L lam d n K)) N m
    (coneSectionMonomial L lam d n K N) (fun i => torusMap_unit L lam d n K i.val) ?_⟩
  intro F hF
  exact (H N hN hD' (m * N) F).mpr fun a ha => hF ⟨a, ha⟩

end Cutting.Degeneration
