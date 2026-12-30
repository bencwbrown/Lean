module

public import Cutting.Degeneration.ProjRatios

/-!
# The sheaf of sections of the degree-N twist and its powers

Use the frames fᵢ on D₊(fᵢ). In the m-th power the coordinate of b
in frame i is b/fᵢᵐ. We keep coordinates on all smaller opens as well,
so that restriction just discards data. The sheaf condition and the
rank-one local trivialisations can then be checked on regular functions.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace Cutting.Degeneration.Twist

set_option backward.isDefEq.respectTransparency false

variable {R A I : Type} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {N : ℕ}
  (f : I → 𝒜 N) (m : ℕ) {U V W : (Proj 𝒜).Opens}

abbrev chart (i : I) := Proj.basicOpen 𝒜 (f i).val

abbrev res (h : V ≤ U) : Γ(Proj 𝒜, U) →+* Γ(Proj 𝒜, V) :=
  ((Proj 𝒜).presheaf.map (homOfLE h).op).hom

/-- Give the functions on V the scalar action by functions on U. -/
def Coord (V : (Proj 𝒜).Opens) (_ : V ≤ U) := Γ(Proj 𝒜, V)

instance coordAdd (h : V ≤ U) : AddCommGroup (Coord V h) :=
  inferInstanceAs (AddCommGroup Γ(Proj 𝒜, V))

instance coordModule (h : V ≤ U) : Module Γ(Proj 𝒜, U) (Coord V h) :=
  Module.compHom Γ(Proj 𝒜, V) (res h)

structure Patch (i : I) (U : (Proj 𝒜).Opens) where
  V : (Proj 𝒜).Opens
  le : V ≤ U
  sub : V ≤ chart f i

abbrev Functions (U : (Proj 𝒜).Opens) :=
  ∀ (i : I) (p : Patch f i U), Coord p.V p.le

def onOpen {f : I → 𝒜 N} (s : Functions f U) (i : I) (V : (Proj 𝒜).Opens)
    (h : V ≤ U) (hi : V ≤ chart f i) : Γ(Proj 𝒜, V) := s i ⟨V,h,hi⟩

def sections (U : (Proj 𝒜).Opens) : Submodule Γ(Proj 𝒜, U) (Functions f U) where
  carrier := { s |
    (∀ i V h hi W (e : W ≤ V), res e (onOpen s i V h hi) = onOpen s i W (e.trans h) (e.trans hi)) ∧
    ∀ i j V h hi hj, (onOpen s i V h hi : Γ(Proj 𝒜, V)) * ratio (f i) (f j) hj ^ m =
      onOpen s j V h hj }
  zero_mem' := by
    exact ⟨fun _ _ _ _ _ e => map_zero (res e), fun _ _ _ _ _ _ => zero_mul _⟩
  add_mem' := by
    intro s t hs ht
    constructor
    · intro i V h hi W e
      exact (map_add (res e) _ _).trans (congrArg₂ (· + ·) (hs.1 i V h hi W e)
        (ht.1 i V h hi W e))
    · intro i j V h hi hj
      exact (add_mul (onOpen s i V h hi : Γ(Proj 𝒜, V)) (onOpen t i V h hi) _).trans
        (congrArg₂ (· + ·) (hs.2 i j V h hi hj) (ht.2 i j V h hi hj))
  smul_mem' := by
    intro c s hs
    constructor
    · intro i V h hi W e
      change res e (res h c * (onOpen s i V h hi : Γ(Proj 𝒜, V))) = _
      rw [map_mul, hs.1]
      rfl
    · intro i j V h hi hj
      change res h c * (onOpen s i V h hi : Γ(Proj 𝒜, V)) * _ = _
      rw [mul_assoc, hs.2]
      rfl

variable {f m}

def restrict (h : V ≤ U) (s : sections f m U) : sections f m V :=
  ⟨fun i p => s.val i ⟨p.V, p.le.trans h, p.sub⟩,
    fun i W e hi T k => s.property.1 i W (e.trans h) hi T k,
    fun i j W e hi hj => s.property.2 i j W (e.trans h) hi hj⟩

theorem restrict_id (s : sections f m U) : restrict le_rfl s = s := rfl

theorem restrict_comp (h : V ≤ U) (e : W ≤ V) (s : sections f m U) :
    restrict e (restrict h s) = restrict (e.trans h) s := rfl

variable (f m)

/-- On every open contained in a frame chart, evaluation in that frame
is a linear isomorphism with the structure sheaf. -/
def trivialise (i : I) (hi : U ≤ chart f i) :
    sections f m U ≃ₗ[Γ(Proj 𝒜, U)] Γ(Proj 𝒜, U) where
  toFun s := onOpen s.val i U le_rfl hi
  invFun c := ⟨fun j p => res p.le c * ratio (f i) (f j) p.sub ^ m, by
    constructor
    · intro j V h hj W e
      change res e (res h c * ratio (f i) (f j) hj ^ m) = _
      rw [map_mul, map_pow]
      rfl
    · intro j k V h hj hk
      change res h c * ratio (f i) (f j) hj ^ m * _ = _
      rw [mul_assoc, ← mul_pow, ratio_mul]
      rfl⟩
  left_inv s := by
    apply Subtype.ext
    funext j p
    obtain ⟨V, h, hj⟩ := p
    change res h (onOpen s.val i U le_rfl hi) * ratio (f i) (f j) hj ^ m = _
    rw [s.property.1]
    exact s.property.2 _ _ _ _ _ _
  right_inv c := by
    change res le_rfl c * ratio (f i) (f i) hi ^ m = c
    rw [ratio_self, one_pow, mul_one]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem trivialise_res (i : I) (hi : U ≤ chart f i) (h : V ≤ U) (s : sections f m U) :
    res h (trivialise f m i hi s) = trivialise f m i (h.trans hi) (restrict h s) :=
  s.property.1 _ _ _ _ _ _

end Cutting.Degeneration.Twist
