module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Projection
import all Mathlib.Geometry.Manifold.Submersion

/-!
# Local coordinates for a regular system of equations

Pair the equations with a projection onto the kernel of their derivative.
The inverse function theorem supplies a local chart. Restrict its source
to where this derivative stays invertible, so the inverse is smooth on
the whole chart target.
-/

@[expose] public noncomputable section

open scoped ContDiff
namespace Cutting.Degeneration.Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem smoothInverseChart {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hf : ContDiff ℝ ∞ f) {x : E} {A : E ≃L[ℝ] G}
    (hd : HasFDerivAt f (A : E →L[ℝ] G) x) :
    ∃ φ : OpenPartialHomeomorph E G, x ∈ φ.source ∧ (φ : E → G) = f ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
  have := FiniteDimensional.completeSpace ℝ E
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hd hne
  let U := {y | (fderiv ℝ f y).IsInvertible}
  have ho : IsOpen U :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (hf.continuous_fderiv hne)
  have hx : x ∈ U := ⟨A, hd.fderiv.symm⟩
  let φ := e.restrOpen U ho
  refine ⟨φ, ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd hne, hx⟩, rfl,
    hf.contDiffOn, ?_⟩
  intro z hz
  have hi : (fderiv ℝ f (φ.symm z)).IsInvertible := (φ.map_target hz).2
  obtain ⟨B, hB⟩ := hi
  have hB' : HasFDerivAt f (B : E →L[ℝ] G) (φ.symm z) := by
    rw [hB]
    exact (hf.differentiable (by simp) _).hasFDerivAt
  exact (φ.contDiffAt_symm hz hB' (hf.contDiffAt (x := φ.symm z))).contDiffWithinAt

/-- Coordinates in which g is the projection onto the first factor. -/
theorem regularNormal {g : E → F} (hg : ContDiff ℝ ∞ g) (x : E)
    (hs : Function.Surjective (fderiv ℝ g x)) :
    ∃ φ : OpenPartialHomeomorph E (F × (fderiv ℝ g x).ker),
      x ∈ φ.source ∧ (∀ y ∈ φ.source, (φ y).1 = g y) ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
  let D := (fderiv ℝ g x).toLinearMap
  obtain ⟨K, hK⟩ := (LinearMap.ker D).exists_isCompl
  let P := ((LinearMap.ker D).projectionOnto K hK).toContinuousLinearMap
  let A := (LinearMap.equivProdOfSurjectiveOfIsCompl D
    ((LinearMap.ker D).projectionOnto K hK) (LinearMap.range_eq_top.mpr hs)
      (Submodule.range_projectionOnto hK)
      (by rw [Submodule.ker_projectionOnto]; exact hK)).toContinuousLinearEquiv
  have hd : HasFDerivAt (fun y => (g y, P y)) (A : E →L[ℝ] (F × D.ker)) x :=
    (hg.differentiable (by simp) x).hasFDerivAt.prodMk P.hasFDerivAt
  obtain ⟨φ, hx, he, hf, hi⟩ := smoothInverseChart (hg.prodMk P.contDiff) hd
  exact ⟨φ, hx, fun y _ => congrArg Prod.fst (congrFun he y), hf, hi⟩

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A chart of an embedded level S in which π is a projection. The
chart extends smoothly to an ambient open set, and the inverse is
smooth as an ambient-valued function on the open chart target. -/
def NormalSlice (x : E) (S : Set E) (π : E → B) (K : Type*)
    [NormedAddCommGroup K] [NormedSpace ℝ K] : Prop :=
  ∃ (U : Set E) (D : Set (B × K)) (f : E → B × K) (k : B × K → E),
    IsOpen U ∧ x ∈ U ∧ IsOpen D ∧ ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ k D ∧
      (∀ y ∈ U, (f y).1 = π y) ∧ Set.MapsTo f (U ∩ S) D ∧ Set.MapsTo k D (U ∩ S) ∧
      Set.LeftInvOn k f (U ∩ S) ∧ Set.RightInvOn k f D

/-- Fix the first group of equations at its value at x and leave the
second group free. The latter gives the first coordinate of the slice. -/
theorem regularSlice {g : E → A × B} (hg : ContDiff ℝ ∞ g) (x : E)
    (hs : Function.Surjective (fderiv ℝ g x)) :
    NormalSlice x {y | (g y).1 = (g x).1} (fun y => (g y).2) (fderiv ℝ g x).ker := by
  obtain ⟨φ, hx, hφ, hf, hi⟩ := regularNormal hg x hs
  let K := (fderiv ℝ g x).ker
  let insert : B × K → (A × B) × K := fun t => (((g x).1, t.1), t.2)
  let drop : (A × B) × K → B × K := fun w => (w.1.2, w.2)
  have hInsert : ContDiff ℝ ∞ insert :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  have hDrop : ContDiff ℝ ∞ drop := contDiff_fst.snd.prodMk contDiff_snd
  have recover (y : E) (hy : y ∈ φ.source) (he : (g y).1 = (g x).1) :
      insert (drop (φ y)) = φ y :=
    Prod.ext (Prod.ext ((congrArg Prod.fst (hφ y hy)).trans he).symm rfl) rfl
  refine ⟨φ.source, insert ⁻¹' φ.target, drop ∘ φ, φ.symm ∘ insert,
    φ.open_source, hx, φ.open_target.preimage hInsert.continuous, hDrop.comp_contDiffOn hf,
    hi.comp hInsert.contDiffOn (fun _ h => h), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun y hy => congrArg Prod.snd (hφ y hy)
  · intro y hy
    change insert (drop (φ y)) ∈ φ.target
    rw [recover y hy.1 hy.2]
    exact φ.map_source hy.1
  · intro t ht
    have hm := φ.map_target ht
    have ht' : g (φ.symm (insert t)) = (insert t).1 :=
      (hφ _ hm).symm.trans (congrArg Prod.fst (φ.right_inv ht))
    have hfst := congrArg Prod.fst ht'
    exact ⟨hm, hfst⟩
  · intro y hy
    change φ.symm (insert (drop (φ y))) = y
    rw [recover y hy.1 hy.2, φ.left_inv hy.1]
  · intro t ht
    change drop (φ (φ.symm (insert t))) = t
    rw [φ.right_inv ht]

end Cutting.Degeneration.Transport

/-!
## A smooth atlas from ambient submersion charts

Each chart on the level has smooth ambient extensions in both directions.
Composition of the extensions gives the transition maps. Their first
coordinate is the parameter of the family, so these same charts exhibit
the projection as a submersion.
-/

open scoped ContDiff Manifold
open Manifold
namespace Cutting.Degeneration.Transport

universe u

variable {E B K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup K] [NormedSpace ℝ K]
  {S : Set E} {π : E → B}

/-- Keep the other chart coordinates fixed. This gives a smooth local
section of the projection through any prescribed point on the level. -/
theorem NormalSlice.localSection {x : E} (h : NormalSlice x S π K) (hx : x ∈ S) :
    ∃ (D : Set B) (σ : B → E), IsOpen D ∧ π x ∈ D ∧ ContDiffOn ℝ ∞ σ D ∧
      σ (π x) = x ∧ Set.MapsTo σ D S ∧ ∀ b ∈ D, π (σ b) = b := by
  obtain ⟨U, D, f, k, _, hu, hd, _, hk, hπ, hF, hK, hleft, hright⟩ := h
  let j : B → B × K := fun b => (b, (f x).2)
  have hj : ContDiff ℝ ∞ j := contDiff_id.prodMk contDiff_const
  have hbase : j (π x) = f x := Prod.ext (hπ x hu).symm rfl
  refine ⟨j ⁻¹' D, k ∘ j, hd.preimage hj.continuous, ?_,
    hk.comp hj.contDiffOn (fun _ h => h), ?_, fun _ h => (hK h).2, ?_⟩
  · change j (π x) ∈ D
    rw [hbase]
    exact hF ⟨hu, hx⟩
  · exact (congrArg k hbase).trans (hleft ⟨hu, hx⟩)
  · intro b hb
    have hb' : j b ∈ D := hb
    have he := congrArg Prod.fst (hright hb')
    exact (hπ _ (hK hb').1).symm.trans he

/-- The kernels of the differentials at different points need not be
equal. A linear change in the fibre coordinates gives a common model. -/
theorem NormalSlice.change {x : E} (h : NormalSlice x S π K)
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] (e : K ≃L[ℝ] L) :
    NormalSlice x S π L := by
  obtain ⟨U, D, f, k, ho, hx, hd, hf, hk, hπ, hF, hK, hleft, hright⟩ := h
  let A := (ContinuousLinearEquiv.refl ℝ B).prodCongr e
  refine ⟨U, A.symm ⁻¹' D, A ∘ f, k ∘ A.symm, ho, hx, hd.preimage A.symm.continuous,
    A.contDiff.comp_contDiffOn hf, hk.comp A.symm.contDiff.contDiffOn (fun _ h => h),
    hπ, ?_, fun _ h => hK h, ?_, ?_⟩
  · intro y hy
    change A.symm (A (f y)) ∈ D
    rw [A.symm_apply_apply]
    exact hF hy
  · intro y hy
    change k (A.symm (A (f y))) = y
    rw [A.symm_apply_apply, hleft hy]
  · intro t ht
    change A (f (k (A.symm t))) = t
    rw [hright ht, A.apply_symm_apply]

private theorem sliceChart (x : S) (h : NormalSlice x.val S π K) :
    ∃ (e : OpenPartialHomeomorph S (B × K)) (f : E → B × K), x ∈ e.source ∧
      (∀ z ∈ e.source, (e z).1 = π z.val) ∧
      (∀ z : S, e z = f z.val) ∧
      (∀ z ∈ e.source, ContDiffAt ℝ ∞ f z.val) ∧
      ContDiffOn ℝ ∞ (fun t => (e.symm t).val) e.target := by
  classical
  obtain ⟨U, D, f, k, ho, hx, hd, hf, hk, hπ, hF, hK, hleft, hright⟩ := h
  let g : B × K → S := fun t => if ht : t ∈ D then ⟨k t, (hK ht).2⟩ else x
  have hval (t) (ht : t ∈ D) : (g t).val = k t := by simp [g, ht]
  let e : OpenPartialHomeomorph S (B × K) :=
    { toFun := fun z => f z.val
      invFun := g
      source := Subtype.val ⁻¹' U
      target := D
      map_source' := fun z hz => hF ⟨hz, z.property⟩
      map_target' := fun t ht => by
        change (g t).val ∈ U
        rw [hval t ht]
        exact (hK ht).1
      left_inv' := fun z hz =>
        Subtype.ext ((hval _ (hF ⟨hz, z.property⟩)).trans (hleft ⟨hz, z.property⟩))
      right_inv' := fun t ht => (congrArg f (hval t ht)).trans (hright ht)
      open_source := ho.preimage continuous_subtypeVal
      open_target := hd
      continuousOn_toFun := hf.continuousOn.comp continuous_subtypeVal.continuousOn (fun _ h => h)
      continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        (hk.continuousOn.congr hval) }
  exact ⟨e, f, hx, fun z hz => hπ _ hz, fun _ => rfl,
    fun z hz => hf.contDiffAt (ho.mem_nhds hz), hk.congr hval⟩

private theorem fixedAtlas (S : Set E) (π : E → B) (K : Type*) [NormedAddCommGroup K]
    [NormedSpace ℝ K] (hs : ∀ x : S, NormalSlice x.val S π K) :
    ∃ cs : ChartedSpace (B × K) S, letI := cs
      IsManifold 𝓘(ℝ, B × K) ∞ S ∧
      IsSubmersion 𝓘(ℝ, B × K) 𝓘(ℝ, B) ∞ (fun z : S => π z.val) ∧
      ContMDiff 𝓘(ℝ, B × K) 𝓘(ℝ, E) ∞ (fun z : S => z.val) := by
  choose e f he hπ hval hf hk using fun x : S => sliceChart x (hs x)
  let cs : ChartedSpace (B × K) S :=
    { atlas := Set.range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := fun x => Set.mem_range_self x }
  have hm : IsManifold 𝓘(ℝ, B × K) ∞ S := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ t ht
    have h1 : t ∈ (e x).target := ht.1.1
    have h2 : (e x).symm t ∈ (e y).source := ht.1.2
    have h3 := (hk x).contDiffAt ((e x).open_target.mem_nhds h1)
    change ContDiffWithinAt ℝ ∞ ((e y) ∘ (e x).symm) _ t
    rw [show ⇑(e y) = f y ∘ Subtype.val from funext (hval y)]
    exact ((hf y _ h2).comp t h3).contDiffWithinAt
  refine ⟨cs, hm, ?_, ?_⟩
  · apply IsSubmersionOfComplement.isSubmersion (F := K)
    intro x
    have ha : e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, B × K) ∞ S :=
      IsManifold.subset_maximalAtlas (Set.mem_range_self x)
    refine IsSubmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.refl ℝ (B × K))
      (e x) (OpenPartialHomeomorph.refl B) (he x) (Set.mem_univ _) ha
      (IsManifold.subset_maximalAtlas (Set.mem_singleton _)) (fun _ _ => Set.mem_univ _) ?_
    intro t ht
    have h : t ∈ (e x).target := by simpa using ht
    change π ((e x).symm t).val = t.1
    rw [← hπ x _ ((e x).map_target h), (e x).right_inv h]
  · intro x
    have ht := (e x).map_source (he x)
    exact contMDiffAt_iff_source.mpr
      ((hk x).contDiffAt ((e x).open_target.mem_nhds ht)).contMDiffAt.contMDiffWithinAt

/-- If the local normal forms have common fibre dimension n then the
whole level is smooth in the subspace topology. Its inclusion is smooth
and its parameter map is a submersion. -/
theorem normalAtlas (S : Set E) (π : E → B) (n : ℕ)
    (hs : ∀ x ∈ S, ∃ (L : Type u) (_ : NormedAddCommGroup L) (_ : NormedSpace ℝ L)
      (_ : FiniteDimensional ℝ L), Module.finrank ℝ L = n ∧ NormalSlice x S π L) :
    ∃ cs : ChartedSpace (B × (Fin n → ℝ)) S, letI := cs
      IsManifold 𝓘(ℝ, B × (Fin n → ℝ)) ∞ S ∧
      IsSubmersion 𝓘(ℝ, B × (Fin n → ℝ)) 𝓘(ℝ, B) ∞ (fun z : S => π z.val) ∧
      ContMDiff 𝓘(ℝ, B × (Fin n → ℝ)) 𝓘(ℝ, E) ∞ (fun z : S => z.val) := by
  apply fixedAtlas
  intro x
  obtain ⟨L, _, _, _, hdim, h⟩ := hs x.val x.property
  exact h.change (ContinuousLinearEquiv.ofFinrankEq
    (hdim.trans (Module.finrank_fin_fun ℝ).symm))

end Cutting.Degeneration.Transport
