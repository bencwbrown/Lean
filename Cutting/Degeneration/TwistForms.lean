module

public import Cutting.Degeneration.TwistSheaf
public import Cutting.Degeneration.ProjDomain

/-!
# From a homogeneous form to a global section

All degrees mN, including degree zero, use the same charts.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration.Twist

set_option backward.isDefEq.respectTransparency false

variable {R A I : Type} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {N : ℕ}
  (f : I → 𝒜 N) (m : ℕ) {U V W : (Proj 𝒜).Opens}

open HomogeneousLocalization

theorem le_den (a : 𝒜 N) (m : ℕ) :
    Proj.basicOpen 𝒜 a.val ≤ Proj.basicOpen 𝒜 (power a m).val := by
  rcases m with _ | m
  · change _ ≤ Proj.basicOpen 𝒜 (a.val ^ 0)
    rw [pow_zero, Proj.basicOpen_one]
    exact le_top
  · exact (power_open a (Nat.succ_pos m)).ge

/-- Send a degree-mN element to the section with coordinates b/fᵢᵐ. -/
def ofForm (b : 𝒜 (m * N)) : sections f m ⊤ :=
  ⟨fun i p => ratio b (power (f i) m) (p.sub.trans (le_den _ _)), by
    constructor
    · intro i V h hi W e
      rfl
    · intro i j V h hi hj
      change ratio b (power (f i) m) (hi.trans (le_den _ _)) * _ =
        ratio b (power (f j) m) (hj.trans (le_den _ _))
      rw [← ratio_pow (f i) (f j) hj m (hj.trans (le_den _ _)), ratio_mul]⟩

/-- Two global sections agree if their coordinates agree on the full charts. -/
theorem global_ext {s t : sections f m ⊤}
    (h : ∀ i, onOpen s.val i (chart f i) le_top le_rfl =
      onOpen t.val i (chart f i) le_top le_rfl) : s = t := by
  apply Subtype.ext
  funext i p
  exact ((s.property.1 i _ le_top le_rfl _ p.sub).symm.trans
    (congrArg (res p.sub) (h i))).trans (t.property.1 _ _ _ _ _ _)

theorem ratio_eq_of_cross {k l : ℕ} (a b : 𝒜 k) (c d : 𝒜 l)
    (hb : U ≤ Proj.basicOpen 𝒜 b.val) (hd : U ≤ Proj.basicOpen 𝒜 d.val)
    (h : a.val * d.val = c.val * b.val) : ratio a b hb = ratio c d hd := by
  refine Subtype.ext (funext fun x => val_injective _ ?_)
  change Localization.mk a.val (⟨b.val, hb x.property⟩ :
    x.val.asHomogeneousIdeal.toIdeal.primeCompl) = Localization.mk c.val ⟨d.val, hd x.property⟩
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simpa only [Submonoid.coe_one, one_mul, mul_one, mul_comm] using h

theorem ofForm_injective [IsDomain A] (hn : 0 < N) (i : I) (hi : (f i).val ≠ 0) :
    Function.Injective (ofForm f m) := by
  obtain ⟨x, hx, _⟩ := proj_dense_point 𝒜 (f i).property hn hi
  intro a b h
  let y : chart f i := ⟨x, hx⟩
  let d : x.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨(f i).val ^ m, le_den (f i) m hx⟩
  have he : Localization.mk a.val d = Localization.mk b.val d :=
    congrArg (fun z : sections f m ⊤ =>
      (onOpen z.val i (chart f i) le_top le_rfl).val y |>.val) h
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq',
    (IsLocalization.injective _ x.asHomogeneousIdeal.toIdeal.primeCompl_le_nonZeroDivisors).eq_iff] at he
  exact Subtype.ext (mul_right_cancel₀ (pow_ne_zero m hi) he)

end Cutting.Degeneration.Twist
