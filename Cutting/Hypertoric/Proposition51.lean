module

public import Cutting.Hypertoric.Equivariant
public import Cutting.Hypertoric.ReducedFibre
public import Cutting.Hypertoric.UniversalDescent

/-!
# Part II, Proposition 5.1 — Semi-invariant comparison

The target is the space of sections in the quotient presentation. It uses
the structure sheaf of the semistable open and the character linearisation,
including in the presence of stabilisers. The chart descent equation is
tested over commutative K-algebras in `ChartDescent`.

The matrix g gives the moment equations after scalar extension. The normals
are nonzero and the rows of g are relations among them. The integral
character map ι* may be supplied independently, since the proof works
for every such diagonal action.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open MvPolynomial Multiplicative

variable {ι ρ K V : Type*} [Fintype ι] [Fintype ρ] [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] (g : ρ → ι →₀ K)
  (iota : (ι → ℤ) →+ (ρ → ℤ)) (lam : ι → ℤ)

local notation "J" => momentIdeal g
local notation "Q" => MvPolynomial (ι ⊕ ι) K ⧸ extendedIdeal (momentIdeal g)
local notation "res" => restrictFibre (momentIdeal g) iota lam
local notation "E" => fun m : ℕ => semiInvariant (momentIdeal g) iota (m • iota lam)
local notation "H" => descentSections (momentIdeal g) iota lam

/-- The ideal of the zero fibre, the character condition, unique extension,
the equivariant linear comparison in each degree and the graded comparison.
For the inverse and the action on the subspaces see `restrictionEquiv`,
`restrictionEquiv_ambient` and `restrictionEquiv_rotation`. -/
theorem proposition51 [IsAlgClosed K] (u : ι → V)
    (hsurj : Function.Surjective (momentLinearMap g))
    {n : ℕ} (hdim : Fintype.card ι = Fintype.card ρ + n)
    (hrel : ∀ j, Finsupp.linearCombination K u (g j) = 0) (hu : ∀ i, u i ≠ 0) :
    vanishingIdeal K {x : ι ⊕ ι → K |
        momentLinearMap g (fun i => x (.inl i) * x (.inr i)) = 0} = extendedIdeal J ∧
    (∀ (m : ℕ) (a : Q), a ∈ (E) m ↔ ∀ k : Multiplicative (ρ → ℤ) →* Kˣ,
      torusPull J iota k a = ((k (ofAdd (iota lam)) : K) ^ m) • a) ∧
    (∀ m s, ChartDescent J iota lam m s ↔ ∃! a ∈ (E) m, res a = s) ∧
    (∀ m, ∃ e : (E) m ≃ₗ[K] H m, ∀ a,
      (e a).val = res a.val ∧
      (∀ t, ambientOpenPull J iota lam m t (e a) = res (ambientPull J lam m t a)) ∧
      (∀ c, rotationOpenPull iota lam g c (e a) = res (rotationPull g c a))) ∧
    (∃ (hE : SectionGrades (E)) (hH : SectionGrades H)
        (e : sectionAlgebra (E) hE ≃ₐ[K] sectionAlgebra H hH),
      ∀ p m, (e p).val.coeff m = res (p.val.coeff m)) := by
  have hg := independent_of_moment_surjective hsurj
  have hx := X_notMem_momentIdeal_of_normals u hrel hu
  have hp := extended_momentIdeal_isPrime hg hdim hx
  have hsep := separatesWeights_pi K ρ
  refine ⟨moment_vanishingIdeal hg hdim hx, ?_, ?_, ?_, ?_⟩
  · intro m a
    rw [mem_semiInvariant_iff J iota _ hsep]
    simp only [ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
  · intro m s
    rw [chartDescent_iff J iota lam hsep m s]
    refine ⟨extend_section J iota lam hsep m, ?_⟩
    rintro ⟨a, ⟨ha, rfl⟩, _⟩
    exact restrict_mem J iota lam hsep m ha
  · intro m
    refine ⟨restrictionEquiv J iota lam hsep m, fun a => ?_⟩
    exact ⟨rfl, fun t => ambientOpenPull_restrict J iota lam m t a.val,
      fun c => rotationOpenPull_restrict iota lam g c a.val⟩
  · exact ⟨rayGrades J iota lam hsep, descentGrades J iota lam hsep,
      gradedRestriction J iota lam hsep, gradedRestriction_coeff J iota lam hsep⟩

end Cutting.Hypertoric
