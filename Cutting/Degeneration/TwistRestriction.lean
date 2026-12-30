module

public import Cutting.Degeneration.ConeTwist

/-!
# Restricting the twist to a graded quotient

Lift each chosen frame on the closed subscheme. The inverse image of
its lifted chart is the original chart, and the pullback of each ratio
is its image under the quotient. If all sections downstairs are forms,
this also lifts every section in every tensor power.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration.Twist

set_option backward.isDefEq.respectTransparency false

variable {R A I : Type} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {N : ℕ}
  {S B : Type} [CommRing S] [CommRing B] [Algebra S B]
  {ℬ : ℕ → Submodule S B} [GradedAlgebra ℬ]
  (g : 𝒜 →+*ᵍ ℬ) (hg : ontoGrades g)

/-- Coordinate of a global section in a chosen frame. -/
def coordinate {f : I → 𝒜 N} {m : ℕ} (s : sections f m ⊤) (i : I) :
    Γ(Proj 𝒜, chart f i) := onOpen s.val i (chart f i) le_top le_rfl

/-- The frame charts and transition functions specialise along π.
The final two clauses identify the restriction of each homogeneous
section and assert that every section downstairs is obtained this way. -/
def Restricts (π : Proj ℬ ⟶ Proj 𝒜) (f : I → ℬ N) : Prop :=
  ∃ (l : I → 𝒜 N) (h : ∀ i, π ⁻¹ᵁ chart l i = chart f i),
    (∀ i, g.gradedAddHom N (l i) = f i) ∧
    (∀ i j, π.appLE _ _ (h j).ge (ratio (l i) (l j) le_rfl) =
      ratio (f i) (f j) le_rfl) ∧
    (∀ (m : ℕ) (a : 𝒜 (m * N)) (i : I),
      π.appLE _ _ (h i).ge (coordinate (ofForm (id : 𝒜 N → 𝒜 N) m a) (l i)) =
        coordinate (ofForm f m (g.gradedAddHom (m * N) a)) i) ∧
    ∀ (m : ℕ) (s : sections f m ⊤), ∃ a : 𝒜 (m * N), ∀ i,
      π.appLE _ _ (h i).ge (coordinate (ofForm (id : 𝒜 N → 𝒜 N) m a) (l i)) =
        coordinate s i

theorem pull_ratio {U : (Proj 𝒜).Opens} {V : (Proj ℬ).Opens}
    (h : V ≤ Proj.map g (ontoGrades_irrelevant g hg) ⁻¹ᵁ U)
    (a b : 𝒜 N) (c d : ℬ N) (ha : g.gradedAddHom N a = c) (hb : g.gradedAddHom N b = d)
    (hu : U ≤ Proj.basicOpen 𝒜 b.val) (hv : V ≤ Proj.basicOpen ℬ d.val) :
    (Proj.map g (ontoGrades_irrelevant g hg)).appLE _ _ h (ratio a b hu) =
      ratio c d hv := by
  subst c d
  change res h ((Proj.map g (ontoGrades_irrelevant g hg)).app U (ratio a b hu)) = _
  rw [ratio_pullback]
  rfl

theorem restricts_of_surjective (f : I → ℬ N) (hs : ∀ m, Function.Surjective (ofForm f m)) :
    Restricts g (Proj.map g (ontoGrades_irrelevant g hg)) f := by
  have lift (k : ℕ) (b : ℬ k) : ∃ a : 𝒜 k, g.gradedAddHom k a = b := by
    obtain ⟨a, ha, he⟩ := hg k b.val b.property
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  choose l hl using fun i => lift N (f i)
  let π := Proj.map g (ontoGrades_irrelevant g hg)
  have h (i) : π ⁻¹ᵁ chart l i = chart f i := by
    unfold chart
    rw [← hl]
    rfl
  have pull (m : ℕ) (a : 𝒜 (m * N)) (i : I) :
      π.appLE _ _ (h i).ge (coordinate (ofForm (id : 𝒜 N → 𝒜 N) m a) (l i)) =
        coordinate (ofForm f m (g.gradedAddHom (m * N) a)) i := by
    refine pull_ratio g hg (h i).ge a (power (l i) m) _ (power (f i) m)
      rfl ?_ (le_den _ _) (le_den _ _)
    rw [← hl]
    exact Subtype.ext (map_pow g (l i).val m)
  refine ⟨l, h, hl, fun i j => pull_ratio g hg (h j).ge _ _ _ _
    (hl i) (hl j) le_rfl le_rfl, pull, ?_⟩
  intro m s
  obtain ⟨b, rfl⟩ := hs m s
  obtain ⟨a, rfl⟩ := lift _ b
  exact ⟨a, pull m a⟩

end Cutting.Degeneration.Twist
