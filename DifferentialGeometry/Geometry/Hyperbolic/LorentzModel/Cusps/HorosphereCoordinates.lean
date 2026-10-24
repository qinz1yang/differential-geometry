import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere.QuotientCoordinateFibers
import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.TranslationLattices
import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Orbifolds.ShortDisplacementCompactness
import DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal.HorosphericalGenerators
import DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal.Lattices.Basic
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.QuotientEquivalence
import DifferentialGeometry.Topology.Manifold.Quotient
import Mathlib.Topology.Maps.Basic

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.HorosphereProjection

open ProjectiveOrthogonalGroup (PO)
open Hyperbolic (HUpper)
open HyperbolicFaithful (basepointH)
open HyperbolicAction (poMulAction)
open HyperbolicBoundary (BoundaryH poBoundaryMulAction)
open MobiusBoundary (ptInfty)
open Busemann (horosphere)
open BusemannCocycle (poConfFactor)
open Horospherical (Horizontal)
open TranslationLattices (latticeGroup)
open _root_.Topology

variable {m : ℕ}

private local instance : MulAction (PO (m + 1) 1) (HUpper (m + 1)) :=
  poMulAction (Nat.le_add_left 1 m)

private theorem flatTorusProperlyDiscontinuousSMul
    (Λ : Submodule ℤ (Horizontal m)) [DiscreteTopology Λ] :
    let _ : MulAction (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := inferInstance
    ProperlyDiscontinuousSMul (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := by
  let _ : MulAction (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := inferInstance
  have hproperV : ProperlyDiscontinuousVAdd Λ.toAddSubgroup.op (Horizontal m) := by
    apply AddSubgroup.properlyDiscontinuousVAdd_opposite_of_tendsto_cofinite
    have hcl : IsClosed (Λ.toAddSubgroup : Set (Horizontal m)) :=
      AddSubgroup.isClosed_of_discreteTopology
    exact hcl.tendsto_coe_cofinite_of_isDiscrete
      (isDiscrete_iff_discreteTopology.mpr (by infer_instance : DiscreteTopology Λ))
  refine ⟨fun {K L} hK hL => ?_⟩
  have hinj : Set.InjOn (Multiplicative.toAdd : Multiplicative Λ.toAddSubgroup.op →
      Λ.toAddSubgroup.op)
      (Multiplicative.toAdd ⁻¹' {γ : Λ.toAddSubgroup.op |
        ((γ +ᵥ ·) '' K ∩ L).Nonempty}) := by
    intro a _ b _ h
    exact Multiplicative.toAdd.injective h
  have hpre := (hproperV.finite_disjoint_inter_image hK hL).preimage hinj
  have hset : {γ : Multiplicative Λ.toAddSubgroup.op |
      ((γ • ·) '' K ∩ L).Nonempty} =
      Multiplicative.toAdd ⁻¹' {γ : Λ.toAddSubgroup.op |
        ((γ +ᵥ ·) '' K ∩ L).Nonempty} := by
    ext a
    rfl
  rw [hset]
  exact hpre

private theorem flatTorusContinuousConstSMul
    (Λ : Submodule ℤ (Horizontal m)) :
    let _ : MulAction (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := inferInstance
    ContinuousConstSMul (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := by
  let _ : MulAction (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := inferInstance
  have hcontV : ContinuousConstVAdd Λ.toAddSubgroup.op (Horizontal m) := inferInstance
  refine ⟨fun a => ?_⟩
  change Continuous fun x : Horizontal m => (a.toAdd +ᵥ x)
  exact hcontV.continuous_const_vadd a.toAdd

private theorem flatTorusIsCancelSMul
    (Λ : Submodule ℤ (Horizontal m)) :
    let _ : MulAction (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := inferInstance
    IsCancelSMul (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := by
  let _ : MulAction (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := inferInstance
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro a x h
  change x + AddOpposite.unop (a.toAdd : (Horizontal m)ᵃᵒᵖ) = x at h
  have hh : x + AddOpposite.unop (a.toAdd : (Horizontal m)ᵃᵒᵖ) = x + 0 := by
    simpa using h
  have h' : AddOpposite.unop (a.toAdd : (Horizontal m)ᵃᵒᵖ) = 0 := add_left_cancel hh
  apply Multiplicative.toAdd.injective
  exact Subtype.ext (AddOpposite.unop_injective h')

@[instance_reducible] def flatTorusChartedSpace
    (Λ : Submodule ℤ (Horizontal m)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ChartedSpace (Horizontal m) (Horizontal m ⧸ Λ) := by
  let _ : MulAction (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := inferInstance
  have _ : ProperlyDiscontinuousSMul (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) :=
    flatTorusProperlyDiscontinuousSMul Λ
  have _ : ContinuousConstSMul (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) :=
    flatTorusContinuousConstSMul Λ
  have _ : IsCancelSMul (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) :=
    flatTorusIsCancelSMul Λ
  change ChartedSpace (Horizontal m)
    (MulAction.orbitRel.Quotient (Multiplicative Λ.toAddSubgroup.op) (Horizontal m))
  infer_instance

private theorem flatTorusContMDiffConstSMul
    (Λ : Submodule ℤ (Horizontal m)) :
    let _ : MulAction (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := inferInstance
    ContMDiffConstSMul 𝓘(ℝ, Horizontal m) ∞
      (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := by
  let _ : MulAction (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := inferInstance
  refine ⟨fun a => ?_⟩
  change ContMDiff 𝓘(ℝ, Horizontal m) 𝓘(ℝ, Horizontal m) ∞
    (fun x : Horizontal m => x + AddOpposite.unop (a.toAdd : (Horizontal m)ᵃᵒᵖ))
  have h := contMDiff_id.add
    (contMDiff_const (c := AddOpposite.unop (a.toAdd : (Horizontal m)ᵃᵒᵖ)) :
      ContMDiff 𝓘(ℝ, Horizontal m) 𝓘(ℝ, Horizontal m) ∞
        (fun _ : Horizontal m => AddOpposite.unop (a.toAdd : (Horizontal m)ᵃᵒᵖ)))
  convert h using 1
  ext x
  rfl

private theorem isLocalDiffeomorph_quotientLattice (Λ : Submodule ℤ (Horizontal m))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    let _ := flatTorusChartedSpace Λ
    IsLocalDiffeomorph 𝓘(ℝ, Horizontal m) 𝓘(ℝ, Horizontal m) ∞
      (Submodule.Quotient.mk (p := Λ)) := by
  let _ := flatTorusChartedSpace Λ
  let _ : ChartedSpace (Horizontal m)
      (Quotient (MulAction.orbitRel (Multiplicative Λ.toAddSubgroup.op) (Horizontal m))) :=
    flatTorusChartedSpace Λ
  let _ : MulAction (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := inferInstance
  have _ : ProperlyDiscontinuousSMul (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) :=
    flatTorusProperlyDiscontinuousSMul Λ
  have _ : ContinuousConstSMul (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) :=
    flatTorusContinuousConstSMul Λ
  have _ : IsCancelSMul (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) :=
    flatTorusIsCancelSMul Λ
  have _ : ContMDiffConstSMul 𝓘(ℝ, Horizontal m) ∞
      (Multiplicative Λ.toAddSubgroup.op) (Horizontal m) := flatTorusContMDiffConstSMul Λ
  change IsLocalDiffeomorph 𝓘(ℝ, Horizontal m) 𝓘(ℝ, Horizontal m) ∞
    (Quotient.mk (MulAction.orbitRel (Multiplicative Λ.toAddSubgroup.op) (Horizontal m)))
  exact MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (n := ∞) 𝓘(ℝ, Horizontal m)

private theorem continuous_translation_lattice :
    Continuous (TranslationLattices.translation : Horizontal m → PO (m + 1) 1) := by
  change Continuous (fun u : Horizontal m =>
    DifferentialGeometry.LorentzGenerators.translation (fun i => u i))
  exact DifferentialGeometry.LorentzGenerators.continuous_translation.comp
    (EuclideanSpace.equiv (Fin m) ℝ).continuous

private theorem continuous_horizontal_smul_basepoint :
    Continuous (fun g : PO (m + 1) 1 =>
      Horospherical.horizontal (g • (basepointH : HUpper (m + 1)))) := by
  exact continuous_horizontal.comp
    ((ContinuousAction.continuous_po_smul (Nat.le_add_left 1 m)).comp
      (continuous_id.prodMk continuous_const))

private theorem horizontal_translation_smul_basepoint (u : Horizontal m) :
    Horospherical.horizontal
      (TranslationLattices.translation u • (basepointH : HUpper (m + 1))) = u := by
  rw [TranslationLattices.translation_smul, Horospherical.horizontal_ofCoords]
  have hb : Horospherical.horizontal (basepointH : HUpper (m + 1)) = 0 := by
    ext i
    change Horospherical.height (basepointH : HUpper (m + 1)) *
      MobiusBoundary.horizOf (basepointH : HUpper (m + 1)).val i = 0
    simp [basepointH, HyperbolicFaithful.eTime, MobiusBoundary.horizOf]
  rw [hb, zero_add]

private theorem isEmbedding_translation_lattice :
    IsEmbedding (TranslationLattices.translation : Horizontal m → PO (m + 1) 1) :=
  IsEmbedding.of_leftInverse (f := fun g : PO (m + 1) 1 =>
      Horospherical.horizontal (g • (basepointH : HUpper (m + 1))))
    (fun u => horizontal_translation_smul_basepoint u)
    continuous_horizontal_smul_basepoint continuous_translation_lattice

private theorem isDiscrete_latticeGroup (Λ : Submodule ℤ (Horizontal m))
    [DiscreteTopology Λ] : IsDiscrete (latticeGroup Λ : Set (PO (m + 1) 1)) := by
  have hset : (latticeGroup Λ : Set (PO (m + 1) 1)) =
      TranslationLattices.translation '' (Λ : Set (Horizontal m)) := by
    ext g
    simp only [SetLike.mem_coe, TranslationLattices.latticeGroup, MonoidHom.mem_range,
      Set.mem_image]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(u.toAdd : Horizontal m), u.property, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Multiplicative.ofAdd ⟨u, hu⟩, rfl⟩
  rw [hset]
  exact (isDiscrete_iff_discreteTopology.mpr (by infer_instance : DiscreteTopology Λ)).image
    isEmbedding_translation_lattice.isInducing

variable (P : Subgroup (PO (m + 1) 1))

private local instance : MulAction P (HUpper (m + 1)) :=
  EquivariantMap.subAction (Nat.le_add_left 1 m) P

private theorem isCancelSMul_of_conjugate_lattice
    (a : PO (m + 1) 1) (Λ : Submodule ℤ (Horizontal m))
    (hP : Subgroup.map (MulAut.conj a).toMonoidHom P = latticeGroup Λ) :
    IsCancelSMul P (HUpper (m + 1)) := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro γ p hp
  change (γ : PO (m + 1) 1) • p = p at hp
  have hg : (MulAut.conj a) (γ : PO (m + 1) 1) ∈ latticeGroup Λ := by
    rw [← hP]
    exact ⟨γ, γ.property, rfl⟩
  obtain ⟨u, hu⟩ := hg
  change TranslationLattices.translation (u.toAdd : Horizontal m) =
    a * (γ : PO (m + 1) 1) * a⁻¹ at hu
  have hc : TranslationLattices.translation (u.toAdd : Horizontal m) • (a • p) = a • p := by
    rw [hu, mul_smul, mul_smul, inv_smul_smul, hp]
  have hz : (u.toAdd : Horizontal m) = 0 := by
    have hx := congrArg Horospherical.horizontal hc
    rw [TranslationLattices.translation_smul, Horospherical.horizontal_ofCoords] at hx
    exact add_eq_left.mp hx
  have hg1 : (MulAut.conj a) (γ : PO (m + 1) 1) = 1 := by
    change a * (γ : PO (m + 1) 1) * a⁻¹ = 1
    rw [← hu, hz, TranslationLattices.translation_zero]
  have hγ1 : (γ : PO (m + 1) 1) = 1 :=
    (MulAut.conj a).injective (by simpa only [map_one] using hg1)
  exact Subtype.ext hγ1

private theorem isDiscrete_of_conjugate_lattice (a : PO (m + 1) 1)
    (Λ : Submodule ℤ (Horizontal m)) [DiscreteTopology Λ]
    (hP : Subgroup.map (MulAut.conj a).toMonoidHom P = latticeGroup Λ) :
    IsDiscrete (P : Set (PO (m + 1) 1)) := by
  have hdiscL : IsDiscrete (latticeGroup Λ : Set (PO (m + 1) 1)) :=
    isDiscrete_latticeGroup Λ
  have h := DifferentialGeometry.ProjectiveOrthogonalGroup.Lattices.isDiscrete_map_conj
    (n := m + 1) a⁻¹ hdiscL
  have hcomp : (MulAut.conj a⁻¹).toMonoidHom.comp (MulAut.conj a).toMonoidHom =
      MonoidHom.id (PO (m + 1) 1) := by
    ext x
    simp
  have hmap : Subgroup.map (MulAut.conj a⁻¹).toMonoidHom (latticeGroup Λ) = P := by
    rw [← hP, Subgroup.map_map, hcomp, Subgroup.map_id]
  rwa [hmap] at h

private theorem properlyDiscontinuous_of_conjugate_lattice (a : PO (m + 1) 1)
    (Λ : Submodule ℤ (Horizontal m)) [DiscreteTopology Λ]
    (hP : Subgroup.map (MulAut.conj a).toMonoidHom P = latticeGroup Λ) :
    ProperlyDiscontinuousSMul P (HUpper (m + 1)) :=
  OrbifoldCompactness.properlyDiscontinuous_subAction (Nat.le_add_left 1 m) P
    (isDiscrete_of_conjugate_lattice P a Λ hP)

theorem exists_quotientHorosphere_diffeomorph_flatTorus
    (ξ : BoundaryH (m + 1))
    (hhor : ∀ γ : P, (poBoundaryMulAction (Nat.le_add_left 1 m)).smul
      (γ : PO (m + 1) 1) ξ = ξ ∧
      poConfFactor (Nat.le_add_left 1 m) (γ : PO (m + 1) 1) ξ = 1)
    (c : ℝ) (a : PO (m + 1) 1)
    (ha : (poBoundaryMulAction (Nat.le_add_left 1 m)).smul a ξ = ptInfty)
    (Λ : Submodule ℤ (Horizontal m)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hP : Subgroup.map (MulAut.conj a).toMonoidHom P = latticeGroup Λ) :
    let _ : ProperlyDiscontinuousSMul P (HUpper (m + 1)) :=
      properlyDiscontinuous_of_conjugate_lattice P a Λ hP
    let _ : IsCancelSMul P (HUpper (m + 1)) := isCancelSMul_of_conjugate_lattice P a Λ hP
    let _ := quotientHorosphereChartedSpace P ξ hhor c
    let _ := flatTorusChartedSpace Λ
    Nonempty (Diffeomorph (𝓘(ℝ, Fin m → ℝ)) (𝓘(ℝ, Horizontal m))
      (Quotient.mk (MulAction.orbitRel P (HUpper (m + 1))) '' horosphere ξ c)
      (Horizontal m ⧸ Λ) ∞) := by
  let _ : ProperlyDiscontinuousSMul P (HUpper (m + 1)) :=
    properlyDiscontinuous_of_conjugate_lattice P a Λ hP
  let _ : IsCancelSMul P (HUpper (m + 1)) := isCancelSMul_of_conjugate_lattice P a Λ hP
  let _ := quotientHorosphereChartedSpace P ξ hhor c
  let _ := flatTorusChartedSpace Λ
  let p : Horizontal m → (Quotient.mk (MulAction.orbitRel P (HUpper (m + 1))) ''
      horosphere ξ c) := quotientHorosphereCoordinates P ξ c a ha
  let q : Horizontal m → (Horizontal m ⧸ Λ) := Submodule.Quotient.mk (p := Λ)
  have hp : IsLocalDiffeomorph (𝓘(ℝ, Horizontal m)) (𝓘(ℝ, Fin m → ℝ)) ∞ p :=
    isLocalDiffeomorph_quotientHorosphereCoordinates P ξ hhor c a ha
  have hs : Function.Surjective p :=
    quotientHorosphereCoordinates_surjective P ξ c a ha
  have hq : IsLocalDiffeomorph (𝓘(ℝ, Horizontal m)) (𝓘(ℝ, Horizontal m)) ∞ q :=
    isLocalDiffeomorph_quotientLattice Λ
  have ht : Function.Surjective q := Submodule.Quotient.mk_surjective (p := Λ)
  have hfib : ∀ x y, p x = p y ↔ q x = q y := by
    intro x y
    rw [quotientHorosphereCoordinates_eq_iff_sub_mem P ξ c a ha Λ hP x y]
    exact (Submodule.Quotient.eq (p := Λ)).symm
  exact ⟨(IsLocalDiffeomorph.exists_diffeomorph_of_fibers hp hs hq ht hfib).choose⟩

end DifferentialGeometry.HorosphereProjection
