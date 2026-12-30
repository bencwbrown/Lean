module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.GradedAlgebra.Radical

/-!
# A nonzero affine cone evaluation gives a closed point of Proj

Take the homogeneous core of its kernel. If another point specialises
from this one, a positive-degree element nonzero at the specialisation
allows us to compare all homogeneous elements by cross multiplication.
No degree-one generation hypothesis is needed.
-/

@[expose] public noncomputable section

namespace Cutting.Degeneration

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

variable (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]

abbrev ClosedProj :=
  {p : ProjectiveSpectrum 𝒜 // IsClosed ({p} : Set (ProjectiveSpectrum 𝒜))}

def ConeNonzero (𝒜 : ℕ → Submodule K R) (f : R →ₐ[K] K) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ a ∈ 𝒜 m, f a ≠ 0

theorem proj_homogeneous_nonzero (p : ProjectiveSpectrum 𝒜) :
    ∃ m : ℕ, 0 < m ∧ ∃ a ∈ 𝒜 m, a ∉ p.asHomogeneousIdeal := by
  by_contra! h
  exact p.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le 𝒜).mpr
    (fun i hi a ha => h i hi a ha))

variable (f : R →ₐ[K] K)

def conePrime (hf : ConeNonzero 𝒜 f) : ProjectiveSpectrum 𝒜 where
  asHomogeneousIdeal := (RingHom.ker f.toRingHom).homogeneousCore 𝒜
  isPrime := Ideal.IsPrime.homogeneousCore (𝒜 := 𝒜) (I := RingHom.ker f.toRingHom)
    (RingHom.ker_isPrime f.toRingHom)
  not_irrelevant_le h := by
    obtain ⟨m, hm, a, ha, hn⟩ := hf
    apply hn
    change a ∈ RingHom.ker f.toRingHom
    apply Ideal.toIdeal_homogeneousCore_le 𝒜 (RingHom.ker f.toRingHom)
    exact h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hm ha)

theorem mem_conePrime (hf : ConeNonzero 𝒜 f) {i : ℕ} {a : R} (ha : a ∈ 𝒜 i) :
    a ∈ (conePrime 𝒜 f hf).asHomogeneousIdeal ↔ f a = 0 :=
  ⟨fun h => Ideal.toIdeal_homogeneousCore_le 𝒜 (RingHom.ker f.toRingHom) h,
    fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨i,ha⟩ h⟩

theorem conePrime_closed (hf : ConeNonzero 𝒜 f) :
    IsClosed ({conePrime 𝒜 f hf} : Set (ProjectiveSpectrum 𝒜)) := by
  apply isClosed_of_closure_subset
  intro p hp
  have hs : (conePrime 𝒜 f hf).asHomogeneousIdeal ≤ p.asHomogeneousIdeal :=
    (ProjectiveSpectrum.le_iff_mem_closure 𝒜 _ p).mpr hp
  obtain ⟨m,hm,a,ha,hn⟩ := proj_homogeneous_nonzero 𝒜 p
  apply Set.mem_singleton_iff.mpr
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro i b hb
  refine ⟨fun h => ?_, fun h => hs h⟩
  rw [mem_conePrime 𝒜 f hf hb]
  have eq : f (f a ^ i • b ^ m - f b ^ m • a ^ i) = 0 := by
    rw [map_sub, map_smul, map_smul, map_pow, map_pow, smul_eq_mul, smul_eq_mul,
      mul_comm, sub_self]
  have hc : f a ^ i • b ^ m - f b ^ m • a ^ i ∈ 𝒜 (m • i) := by
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (SetLike.pow_mem_graded _ hb))
      (Submodule.smul_mem _ _ ?_)
    rw [show m • i = i • m by simp [mul_comm]]
    exact SetLike.pow_mem_graded _ ha
  have hh : f a ^ i • b ^ m - f b ^ m • a ^ i ∈ p.asHomogeneousIdeal.toIdeal :=
    hs ((mem_conePrime 𝒜 f hf hc).mpr eq)
  have hh' : f a ^ i • b ^ m ∈ p.asHomogeneousIdeal.toIdeal :=
    Submodule.smul_of_tower_mem _ _ (Ideal.pow_mem_of_mem _ h m hm)
  have hd := (Submodule.sub_mem_iff_right _ hh').mp hh
  by_contra hne
  have hpow : a ^ i ∈ p.asHomogeneousIdeal.toIdeal := by
    simpa only [inv_smul_smul₀ (pow_ne_zero m hne)] using
      (Submodule.smul_of_tower_mem p.asHomogeneousIdeal.toIdeal (f b ^ m)⁻¹ hd)
  exact hn (p.isPrime.mem_of_pow_mem i hpow)

def conePoint (hf : ConeNonzero 𝒜 f) : ClosedProj 𝒜 :=
  ⟨conePrime 𝒜 f hf, conePrime_closed 𝒜 f hf⟩

theorem conePoint_eq_iff {𝒜 : ℕ → Submodule K R} [GradedAlgebra 𝒜]
    {f g : R →ₐ[K] K} {hf : ConeNonzero 𝒜 f} {hg : ConeNonzero 𝒜 g} :
    conePoint 𝒜 f hf = conePoint 𝒜 g hg ↔
      ∀ m : ℕ, ∀ a ∈ 𝒜 m, f a = 0 ↔ g a = 0 := by
  constructor
  · intro he m a ha
    have hp : conePrime 𝒜 f hf = conePrime 𝒜 g hg := congrArg Subtype.val he
    rw [← mem_conePrime 𝒜 f hf ha, hp, mem_conePrime 𝒜 g hg ha]
  · intro h
    refine Subtype.ext (ProjectiveSpectrum.ext (HomogeneousIdeal.ext' fun m a ha => ?_))
    exact (mem_conePrime 𝒜 f hf ha).trans ((h m a ha).trans (mem_conePrime 𝒜 g hg ha).symm)

end Cutting.Degeneration
