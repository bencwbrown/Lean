module

public import Cutting.Hypertoric.ResidualAction

/-!
# Recognising filtered residual weights by pullback

The exponent difference ℓ and the residual character differ by the lift λ.
Projecting to ℓ preserves the rotation bound. In characteristic zero the
torus points separate the characters, so an eigenvector of residual weight
u has only one possible nonzero component, at ℓ = λ + u.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial Multiplicative

variable {ι K Y : Type*} [Fintype ι] [Field K] [AddCommGroup Y]
  (J : Ideal (MvPolynomial ι K)) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)

local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal J

theorem weightProjector_mem_filteredWeight (d : ℕ) (ℓ : ι → ℤ)
    {p : Q} (hp : p ∈ filteredSemiInvariant J iota lam d) :
    weightProjector J ℓ p ∈ filteredWeight J ℓ d := by
  rw [filteredSemiInvariant, restrictSupport_eq_span, Submodule.map_span, Set.image_image] at hp
  rw [filteredWeight, restrictSupport_eq_span, Submodule.map_span, Set.image_image]
  induction hp using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨m, hm, rfl⟩ := hm
    change weightProjector J ℓ (Ideal.Quotient.mk (extendedIdeal J) (monomial m 1)) ∈ _
    rw [weightProjector_monomial]
    split
    · next he => exact Submodule.subset_span ⟨m, ⟨he, hm.2⟩, rfl⟩
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem weightProjector_ambientPull (ℓ : ι → ℤ) (t : Multiplicative (ι → ℤ) →* Kˣ) (p : Q) :
    weightProjector J ℓ (ambientPull J lam 1 t p) =
      (t (ofAdd (ℓ - lam)) : K) • weightProjector J ℓ p := by
  rw [ambientPull_apply, one_smul, map_smul, weightProjector_torusPull,
    AddMonoidHom.id_apply, smul_smul, ← Units.val_mul, ← map_mul, ← ofAdd_add,
    add_comm, ← sub_eq_add_neg]

/-- The exponent-difference piece is precisely the eigenspace for the
twisted pullback in tensor degree one, within the filtered semi-invariants. -/
theorem mem_filteredWeight_iff_ambient [CharZero K] (u : ι → ℤ) (d : ℕ)
    (hu : iota u = 0) (p : Q) :
    p ∈ filteredWeight J (lam + u) d ↔ p ∈ filteredSemiInvariant J iota lam d ∧
      ∀ t : Multiplicative (ι → ℤ) →* Kˣ, ambientPull J lam 1 t p = (t (ofAdd u) : K) • p := by
  constructor
  · intro hp
    constructor
    · refine Submodule.map_mono (restrictSupport_mono K ?_) hp
      intro m hm
      exact ⟨by rw [hm.1, map_add, hu, add_zero], hm.2⟩
    · intro t
      rw [filteredWeight_eq_map] at hp
      obtain ⟨f, _, rfl⟩ := hp
      rw [ambientPull_weightClass, one_smul, add_sub_cancel_left]
  · rintro ⟨hp, heig⟩
    obtain ⟨s, hs⟩ := exists_weight_sum J p
    rw [← hs]
    apply Submodule.sum_mem
    intro ℓ _
    by_cases hz : weightProjector J ℓ p = 0
    · rw [hz]; exact Submodule.zero_mem _
    have he : ℓ - lam = u := by
      apply separatesWeights_pi K ι
      intro t
      exact smul_left_injective K hz ((weightProjector_ambientPull J lam ℓ t p).symm.trans
        (by rw [heig, map_smul]))
    rw [← he, add_sub_cancel]
    exact weightProjector_mem_filteredWeight J iota lam d ℓ hp

end Cutting.Hypertoric
