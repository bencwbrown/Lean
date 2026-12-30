module

public import Cutting.Hypertoric.Lemma55
public import Cutting.Hypertoric.CutSemistability
public import Cutting.Hypertoric.CutDescent

/-!
# Part II, Theorem 5.6(i) — sections of the cut

We work on the quotient presentation. The target consists of regular
functions on the cutting-semistable open with the character law of the
line. The proof is specific to H⁰ and uses algebraic extension from charts.
It needs no regularity test on the level or higher-cohomology theorem.
-/

@[expose] public noncomputable section

namespace Cutting.Hypertoric

open Multiplicative

section Comparison

variable {ι ρ K V : Type*} [Fintype ι] [Fintype ρ] [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] (g : ρ → ι →₀ K)
  (iota : (ι → ℤ) →+ (ρ → ℤ)) (lam : ι → ℤ)

local notation "J" => momentIdeal g
local notation "U" => semistableOpen (momentIdeal g) iota lam
local notation "rot" => fun c => AlgHom.toLinearMap (rotationOpenPull iota lam g c)

/-- The comparison Ψ_d, its value on each weight, and equivariance for both
the residual torus and fibre rotation. The last clause makes the torus
action on the target independent of the chosen ambient lift. -/
theorem theorem56i (u : ι → V) (hsurj : Function.Surjective (momentLinearMap g))
    {n : ℕ} (hdim : Fintype.card ι = Fintype.card ρ + n)
    (hrel : ∀ j, Finsupp.linearCombination K u (g j) = 0) (hu : ∀ i, u i ≠ 0)
    (d : ℕ) :
    ∃ e : filteredSections g iota lam 1 d ≃ₗ[K] cutSections g iota lam d 1,
      (∀ (i : ℤ) (x : Regular U) (hi : i ≤ (d : ℤ))
          (hx : x ∈ rotationSpace (descentSections J iota lam 1) (rot) i),
        (e ⟨x, mem_cutFiltration_of_weight _ _ _ hi hx⟩).val =
          cutRestrict J iota lam d
            (cylinderPull U x * auxiliaryY g iota lam ^ ((d : ℤ) - i).toNat)) ∧
      (∀ t (x : filteredSections g iota lam 1 d),
        ∃ y : filteredSections g iota lam 1 d,
          y.val = ambientOpenPull J iota lam 1 t x ∧
          (e y).val = ambientCutPull g iota lam d t (e x).val) ∧
      (∀ c (x : filteredSections g iota lam 1 d),
        ∃ y : filteredSections g iota lam 1 d,
          y.val = rotationOpenPull iota lam g c x ∧
          (e y).val = residualRotationCutPull g iota lam d c (e x).val) ∧
      (∀ t v : Multiplicative (ι → ℤ) →* Kˣ,
        (∀ ℓ ∈ iota.ker, t (ofAdd ℓ) = v (ofAdd ℓ)) →
          ∀ s : cutSections g iota lam d 1, ambientCutPull g iota lam d t s =
            ambientCutPull g iota lam d v s) := by
  have hg := independent_of_moment_surjective hsurj
  have hp := extended_momentIdeal_isPrime hg hdim (X_notMem_momentIdeal_of_normals u hrel hu)
  have hsep := separatesWeights_pi K ρ
  refine ⟨psiD g iota lam d hg hdim hsep, ?_, ?_, ?_,
    ambientCutPull_congr g iota lam d hg hdim hsep⟩
  · exact fun _ _ hi hx => psiD_weight g iota lam d hg hdim hsep hi hx
  · intro t x
    exact ⟨⟨_, ambientOpenPull_filtered g iota lam hsep 1 d t x.property⟩, rfl,
      psiD_ambient g iota lam d hg hdim hsep t x⟩
  · intro c x
    exact ⟨⟨_, rotationOpenPull_filtered g iota lam 1 d c x.property⟩, rfl,
      psiD_rotation g iota lam d hg hdim hsep c x⟩

end Comparison

/-- The polynomial dimension from §6 counts all sections in the cut presentation. -/
theorem finrank_cutSections {ι ρ K Y : Type*} [Fintype ι] [Fintype ρ] [Field K] [CharZero K]
    [AddCommGroup Y] (g : ρ → ι →₀ K) (iota : (ι → ℤ) →+ Y) (lam : ι → ℤ)
    [(extendedIdeal (momentIdeal g)).IsPrime] (hg : LinearIndependent K g)
    {n : ℕ} (hdim : Fintype.card ι = Fintype.card ρ + n) (hsep : SeparatesWeights K Y) (d : ℕ) :
    Module.finrank K (cutSections g iota lam d 1) =
      Module.finrank K (filteredSemiInvariant (momentIdeal g) iota lam d) := by
  refine (psiD g iota lam d hg hdim hsep).finrank_eq.symm.trans ?_
  rw [filteredSections, finrank_cutFiltration g iota lam hsep 1 d, one_smul]

end Cutting.Hypertoric
