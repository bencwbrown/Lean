module

public import Cutting.Degeneration.OpenCut
public import Cutting.Degeneration.SymplecticProj
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Separation and countability of the quotient manifolds

The projection is open, so a countable basis descends. For a closed
subgroup of the phase torus the orbit relation is closed, since the
phase parameters lie in a compact space. These properties apply to
the whole quotient, hence to its regular locus.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
namespace Cutting.Degeneration.Transport

variable {ι κ : Type} [Fintype ι] [Fintype κ]

section Compact

variable (L : Axis κ →L[ℂ] (ι → ℂ)) (E : Set (ι → ℝ)) (d t : ℝ) (K : Subgroup (ι → Circle))

theorem cutOrbit_secondCountable : SecondCountableTopology (CutOrbit L E d t K) := by
  have hπ : IsOpenQuotientMap (cutMk (L := L) (A := E) (d := d) (s := t) K) :=
    .of_isOpenMap_isQuotientMap (cutMk_isOpenMap K) (cutMk_isQuotientMap K)
  exact hπ.secondCountableTopology

set_option maxHeartbeats 1000000 in
theorem cutOrbit_t2 (hK : IsClosed (K : Set (ι → Circle))) :
    T2Space (CutOrbit L E d t K) := by
  let X := cutLocus L E d t
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let R : Set ((K × Circle) × (X × X)) :=
    {z | phaseCut (z.1.1.val,z.1.2,z.1.2) z.2.1 = z.2.2}
  have hR : IsClosed R := by
    have ha : Continuous (fun z : (K × Circle) × (X × X) =>
        ((z.1.1.val,z.1.2,z.1.2),z.2.1)) :=
      ((continuous_subtypeVal.comp continuous_fst.fst).prodMk
        (continuous_fst.snd.prodMk continuous_fst.snd)).prodMk continuous_snd.fst
    have hc := (continuous_phaseCut (L := L) (A := E) (d := d) (t := t)).comp ha
    have hd : Continuous (fun z : (K × Circle) × (X × X) => z.2.2) := continuous_snd.snd
    exact isClosed_eq hc hd
  let π := cutMk (L := L) (A := E) (d := d) (s := t) K
  have hπ : IsOpenQuotientMap π :=
    .of_isOpenMap_isQuotientMap (cutMk_isOpenMap K) (cutMk_isQuotientMap K)
  rw [t2_iff_isClosed_diagonal,← (hπ.prodMap hπ).isQuotientMap.isClosed_preimage]
  have he : Prod.map π π ⁻¹' diagonal (CutOrbit L E d t K) = Prod.snd '' R := by
    ext ⟨x,y⟩
    change cutMk K x = cutMk K y ↔ _
    rw [cutMk_eq]
    constructor
    · rintro ⟨r,hr,γ,h⟩
      exact ⟨((⟨r,hr⟩,γ),x,y),Subtype.ext h,rfl⟩
    rintro ⟨⟨⟨r,γ⟩,z⟩,hz,hxy⟩
    change z = (x,y) at hxy
    subst z
    exact ⟨r.val,r.property,γ,congrArg Subtype.val hz⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace R hR

theorem regularCut_topology (hK : IsClosed (K : Set (ι → Circle))) :
    T2Space (regularCut L E d t K) ∧ SecondCountableTopology (regularCut L E d t K) := by
  have := cutOrbit_t2 L E d t K hK
  have := cutOrbit_secondCountable L E d t K
  exact ⟨inferInstance,inferInstance⟩

end Compact

variable {n : ℕ} {L : Axis (Fin n) →L[ℂ] (ι → ℂ)} {A : ι → Fin n → ℂ}
  {c : ι → ℂ} {R : (ι → ℂ) →L[ℂ] Axis (Fin n)} {t : ℝ}
  {M : Type} [AddCommGroup M] {D : M →+ (ι → ℤ)} {lam : ι → ℤ}
  {E : Set (ι → ℝ)} {K : Subgroup (ι → Circle)} {d : ℕ} {H : CutFrame L A c R}

/-- The GIT and Proj topologies have the same separation and
countability properties as the compact quotient. -/
theorem FibreComparison.regular_topology (e : FibreComparison H D lam d E K t)
    (hK : IsClosed (K : Set (ι → Circle))) :
    let G := e.git.symm ⁻¹' regularCut L E d t K
    (T2Space G ∧ SecondCountableTopology G) ∧
      (T2Space e.regular ∧ SecondCountableTopology e.regular) := by
  intro G
  obtain ⟨h₂,hs⟩ := regularCut_topology L E d t K hK
  let i : G ≃ₜ regularCut L E d t K := e.git.symm.subtype fun _ => Iff.rfl
  let j : e.regular ≃ₜ regularCut L E d t K := e.proj.symm.subtype fun _ => Iff.rfl
  exact ⟨⟨i.symm.t2Space,i.secondCountableTopology⟩,⟨j.symm.t2Space,j.secondCountableTopology⟩⟩

end Cutting.Degeneration.Transport
