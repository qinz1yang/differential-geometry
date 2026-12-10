module

public import DifferentialGeometry.Analysis.Integration.Measure.Pullback
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.HyperbolicTruncation
public import DifferentialGeometry.Topology.Manifold.Embedding.Interior
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.SMul
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation

instance instBoundarylessManifoldInterior {H : FiniteVolumeHyperbolicModel} (Tr : HyperbolicTruncation H) :
    BoundarylessManifold Tr.core.model Tr.core.interior :=
  DifferentialGeometry.Manifold.boundarylessManifold_intrinsicInterior Tr.core.model ∞ (by simp)

instance instSigmaCompactSpaceInterior {H : FiniteVolumeHyperbolicModel} (Tr : HyperbolicTruncation H) :
    SigmaCompactSpace Tr.core.interior :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen Tr.core.model Tr.core.interior.isOpen)

end DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation

namespace DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.FiniteCuspTruncation

open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal (PO)
open DifferentialGeometry.Hyperbolic (HUpper)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.CrossSections (endStabilizer)

variable {m : ℕ}

local instance TruncationInterior.instMulActionSubtypePOHAddNatOfNatMemSubgroupHUpper (Δ : Subgroup (PO (m + 1) 1)) : MulAction Δ (HUpper (m + 1)) :=
  EquivariantMaps.subAction (Nat.le_add_left 1 m) Δ

private local instance (Δ : Subgroup (PO (m + 1) 1)) : ContinuousConstSMul Δ (HUpper (m + 1)) :=
  ⟨fun γ => (LorentzModel.contMDiff_po_smul m ∞ (γ : PO (m + 1) 1)).continuous⟩

private local instance (Δ : Subgroup (PO (m + 1) 1)) :
    ContMDiffConstSMul 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ Δ (HUpper (m + 1)) :=
  ⟨fun γ => LorentzModel.contMDiff_po_smul m ∞ (γ : PO (m + 1) 1)⟩

variable {Γ : Subgroup (PO (m + 1) 1)} [DiscreteTopology Γ]
  [IsCancelSMul Γ (HUpper (m + 1))] {r : ℝ}
  (D : FiniteCuspTruncation (Nat.le_add_left 1 m) Γ r) (ξ : D.centers)

local notation "hΓ" => (isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology Γ))
local notation "P" => endStabilizer (Nat.le_add_left 1 m) Γ (Set.singleton ξ.val)
local notation "QΓ" => MulAction.orbitRel.Quotient Γ (HUpper (m + 1))
local notation "πΓ" => Quotient.mk (MulAction.orbitRel Γ (HUpper (m + 1)))
local notation "πP" => Quotient.mk (MulAction.orbitRel P (HUpper (m + 1)))
local notation "S" => (πP '' Busemann.horosphere ξ.val (D.level ξ))
local notation "I" => 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
local notation "K" => 𝓘(ℝ, Fin m → ℝ)
local notation "J" => ModelWithCorners.prod K 𝓘(ℝ, ℝ)

private local instance : ProperlyDiscontinuousSMul Γ (HUpper (m + 1)) :=
  Orbifolds.properlyDiscontinuous_subAction (Nat.le_add_left 1 m) Γ hΓ

private local instance : IsCancelSMul P (HUpper (m + 1)) :=
  LorentzModel.isCancelSMul_subAction (Nat.le_add_left 1 m) (show P ≤ Γ from inf_le_left)

private local instance : ChartedSpace (Fin m → ℝ) S := D.horosphereQuotientChartedSpace hΓ ξ

private theorem exists_horoball_interior_chart :
    ∃ χ : PartialDiffeomorph I J
        QΓ (S × ℝ) ∞,
      χ.source = D.horoballCylinderMap hΓ ξ '' {p | 0 < p.2.val} ∧
      χ.target = {p | 0 < p.2} ∧
      ∀ p : S × Ici (0 : ℝ), 0 < p.2.val →
        χ (D.horoballCylinderMap hΓ ξ p) = (p.1, p.2.val) := by
  obtain ⟨A, hsource, heq, _⟩ := D.exists_partialDiffeomorph_horoballCylinderMap ξ
  let B := Topology.PartialDiffeomorph.restrict A {z | 0 < z.2}
    (isOpen_lt continuous_const continuous_snd)
  have hBs : B.source = {z | 0 < z.2} := by
    ext z
    change (z ∈ A.source ∧ 0 < z.2) ↔ 0 < z.2
    exact ⟨And.right, fun hz => ⟨hsource z.1 z.2 hz.le, hz⟩⟩
  have hBt : B.target = D.horoballCylinderMap hΓ ξ '' {p | 0 < p.2.val} := by
    ext y
    constructor
    · intro hy
      have hzmem := B.map_target' hy
      rw [hBs] at hzmem
      have hz : 0 < (B.symm y).2 := hzmem
      let p : S × Ici (0 : ℝ) := ((B.symm y).1, ⟨(B.symm y).2, hz.le⟩)
      refine ⟨p, hz, ?_⟩
      exact (heq p).trans (B.right_inv' hy)
    · rintro ⟨p, hp, rfl⟩
      rw [heq p]
      exact B.map_source' (hBs.symm ▸ hp)
  refine ⟨B.symm, hBt, hBs, ?_⟩
  intro p hp
  rw [heq p]
  exact B.left_inv' (hBs.symm ▸ hp)

omit ξ in
private theorem exists_diffeomorph_interior_retained_quotient
    (R : D.centers → ℝ) (hR : ∀ ξ, 0 < R ξ) :
    let U : TopologicalSpace.Opens QΓ :=
      ⟨interior (Topology.cylindricalCore (fun ξ => D.horoballCylinderMap hΓ ξ) R),
        isOpen_interior⟩
    ∃ f : Diffeomorph I I U QΓ ∞,
      (∀ x : U, x.val ∈ Topology.cylindricalCore
        (fun ξ => D.horoballCylinderMap hΓ ξ) (fun ξ => R ξ / 2) → f x = x.val) ∧
      ∀ y ∈ Topology.cylindricalCore
        (fun ξ => D.horoballCylinderMap hΓ ξ) (fun ξ => R ξ / 2), (f.symm y).val = y := by
  classical
  let C (ξ : D.centers) : Type :=
    (Quotient.mk (MulAction.orbitRel (endStabilizer (Nat.le_add_left 1 m) Γ {ξ.val})
      (HUpper (m + 1)))) '' Busemann.horosphere ξ.val (D.level ξ)
  let : Finite D.centers := D.finite_centers
  let : ∀ ξ : D.centers, ChartedSpace (Fin m → ℝ) (C ξ) := fun ξ =>
    D.horosphereQuotientChartedSpace hΓ ξ
  choose χ hχs hχt hχe using fun ξ => exists_horoball_interior_chart D ξ
  exact Topology.exists_diffeomorph_interior_cylindricalCore
    (fun ξ => D.horoballCylinderMap hΓ ξ)
    (D.horoballCylinderMap_isClosedEmbedding hΓ)
    (D.pairwise_disjoint_range_horoballCylinderMap hΓ) χ hχs hχt hχe R hR

private theorem exists_diffeomorph_interior_image_of_retained
    {F₁ H₁ M₁ F₂ H₂ M₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [TopologicalSpace H₁] [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [TopologicalSpace H₂] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {I₁ : ModelWithCorners ℝ F₁ H₁} {I₂ : ModelWithCorners ℝ F₂ H₂}
    (e : M₁ ≃ₜ M₂) (E : Diffeomorph I₁ I₂ M₁ M₂ ∞)
    (hE : (E : M₁ → M₂) = (e : M₁ → M₂)) (core retained : Set M₁)
    (ψ : Diffeomorph I₁ I₁
      (⟨interior core, isOpen_interior⟩ : TopologicalSpace.Opens M₁) M₁ ∞)
    (hψ : ∀ x, x.val ∈ retained → ψ x = x.val)
    (hψi : ∀ y ∈ retained, (ψ.symm y).val = y) :
    let U : TopologicalSpace.Opens M₂ := ⟨interior (e '' core), isOpen_interior⟩
    ∃ f : Diffeomorph I₂ I₂ U M₂ ∞,
      (∀ x : U, x.val ∈ e '' retained → f x = x.val) ∧
      ∀ y ∈ e '' retained, (f.symm y).val = y := by
  let U : TopologicalSpace.Opens M₁ := ⟨interior core, isOpen_interior⟩
  let restriction := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo
    E.toPartialDiffeomorph (U := U) (subset_univ _)
  let V : TopologicalSpace.Opens M₂ :=
    ⟨(E : M₁ → M₂) '' (U : Set M₁), DifferentialGeometry.image_opens_isOpen
      E.toPartialDiffeomorph (subset_univ _)⟩
  have hV : V = (⟨interior (e '' core), isOpen_interior⟩ :
      TopologicalSpace.Opens M₂) := by
    apply SetLike.coe_injective
    change (E : M₁ → M₂) '' interior core = interior (e '' core)
    rw [hE]
    exact e.image_interior _
  let f : Diffeomorph I₂ I₂ V M₂ ∞ := restriction.symm.trans (ψ.trans E)
  have hretained (y : M₂) (hy : y ∈ e '' retained) : E.symm y ∈ retained := by
    obtain ⟨q, hq, rfl⟩ := hy
    rw [← congrFun hE q, E.symm_apply_apply]
    exact hq
  have hf (x : V) (hx : x.val ∈ e '' retained) : f x = x.val := by
    have hs : (restriction.symm x).val = E.symm x.val := rfl
    have hfix := hψ (restriction.symm x) (hs.symm ▸ hretained x hx)
    change E (ψ (restriction.symm x)) = x.val
    exact (congrArg E hfix).trans (E.apply_symm_apply x.val)
  have hfi (y : M₂) (hy : y ∈ e '' retained) : (f.symm y).val = y := by
    change E ((ψ.symm (E.symm y)).val) = y
    exact (congrArg E (hψi (E.symm y) (hretained y hy))).trans (E.apply_symm_apply y)
  dsimp only
  rw [← hV]
  exact ⟨f, hf, hfi⟩

omit ξ in
private theorem exists_diffeomorph_interior_retained_image
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
    {L : ModelWithCorners ℝ F G} (e : QΓ ≃ₜ N)
    (he : IsLocalDiffeomorph I L ∞ (e ∘ πΓ))
    (R : D.centers → ℝ) (hR : ∀ ξ, 0 < R ξ) :
    let U : TopologicalSpace.Opens N :=
      ⟨interior (e '' Topology.cylindricalCore
        (fun ξ => D.horoballCylinderMap hΓ ξ) R), isOpen_interior⟩
    ∃ f : Diffeomorph L L U N ∞,
      (∀ x : U, x.val ∈ e '' Topology.cylindricalCore
        (fun ξ => D.horoballCylinderMap hΓ ξ) (fun ξ => R ξ / 2) → f x = x.val) ∧
      ∀ y ∈ e '' Topology.cylindricalCore
        (fun ξ => D.horoballCylinderMap hΓ ξ) (fun ξ => R ξ / 2), (f.symm y).val = y := by
  have hπ := MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
    (G := Γ) (M := HUpper (m + 1)) (n := ∞) I
  have he' : IsLocalDiffeomorph I L ∞ e := by
    intro q
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective q
    exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (he p) (hπ p)
  let E := he'.diffeomorphOfBijective e.bijective
  obtain ⟨ψ, hψ, hψi⟩ := exists_diffeomorph_interior_retained_quotient D R hR
  exact exists_diffeomorph_interior_image_of_retained e E rfl
    (Topology.cylindricalCore (fun ξ => D.horoballCylinderMap hΓ ξ) R)
    (Topology.cylindricalCore (fun ξ => D.horoballCylinderMap hΓ ξ) (fun ξ => R ξ / 2))
    ψ hψ hψi

end DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.FiniteCuspTruncation

namespace DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.FiniteCuspTruncation

open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal (PO)
open DifferentialGeometry.Hyperbolic (HUpper)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.CrossSections (endStabilizer)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere (Horizontal)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Horosphere (quotientHorosphereCoordinates)
open Geometry.Hyperbolic
open DifferentialGeometry.Topology.ThreeManifold

local instance TruncationInterior.instMulActionSubtypePOHAddNatOfNatMemSubgroupHUpper_1 {m : ℕ} (Δ : Subgroup (PO (m + 1) 1)) :
    MulAction Δ (HUpper (m + 1)) :=
  EquivariantMaps.subAction (Nat.le_add_left 1 m) Δ

private local instance {m : ℕ} (Δ : Subgroup (PO (m + 1) 1)) :
    ContinuousConstSMul Δ (HUpper (m + 1)) :=
  ⟨fun γ => (LorentzModel.contMDiff_po_smul m ∞ (γ : PO (m + 1) 1)).continuous⟩

private local instance {m : ℕ} (Δ : Subgroup (PO (m + 1) 1)) :
    ContMDiffConstSMul 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ Δ (HUpper (m + 1)) :=
  ⟨fun γ => LorentzModel.contMDiff_po_smul m ∞ (γ : PO (m + 1) 1)⟩

variable {Γ : Subgroup (PO (2 + 1) 1)} [DiscreteTopology Γ]
  [IsCancelSMul Γ (HUpper (2 + 1))] {r : ℝ}
  (D : FiniteCuspTruncation (Nat.le_add_left 1 2) Γ r)

local notation "hΓ" => (isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology Γ))
local notation "QΓ" => MulAction.orbitRel.Quotient Γ (HUpper (2 + 1))
local notation "πΓ" => Quotient.mk (MulAction.orbitRel Γ (HUpper (2 + 1)))
local notation "S" ξ =>
  (Quotient.mk (MulAction.orbitRel
    (endStabilizer (Nat.le_add_left 1 2) Γ (Set.singleton (Subtype.val ξ))) (HUpper (2 + 1)))) ''
      Busemann.horosphere (Subtype.val ξ) (D.level ξ)

local instance instIsCancelSMulTruncationInterior (ξ : D.centers) :
    IsCancelSMul (endStabilizer (Nat.le_add_left 1 2) Γ (Set.singleton ξ.val)) (HUpper (2 + 1)) :=
  LorentzModel.isCancelSMul_subAction (Nat.le_add_left 1 2)
    (show endStabilizer (Nat.le_add_left 1 2) Γ (Set.singleton ξ.val) ≤ Γ from inf_le_left)

local instance TruncationInterior.instChartedSpaceForallFinOfNatNatRealElemQuotientHUpperHAddOrbitRelSubtypePOMemSubgroupEndStabilizerSingletonBoundaryHValSetCentersImageMkHorosphereLevel (ξ : D.centers) : ChartedSpace (Fin 2 → ℝ) (S ξ) :=
  D.horosphereQuotientChartedSpace hΓ ξ

private theorem exists_diffeomorph_interior_retained_core
    (H : FiniteVolumeHyperbolicModel) (e : QΓ ≃ₜ H.Carrier)
    (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ πΓ))
    (R : D.centers → ℝ) (hR : ∀ ξ, 0 < R ξ)
    (Tr : HyperbolicTruncation H)
    (hcore : range Tr.inclusion = e '' Topology.cylindricalCore
      (fun ξ => D.horoballCylinderMap hΓ ξ) R) :
    ∃ ψ : Tr.core.interior ≃ₘ⟮Tr.core.model, 𝓡 3⟯ H.Carrier,
      (∀ x, Tr.inclusion x.val ∈ e '' Topology.cylindricalCore
        (fun ξ => D.horoballCylinderMap hΓ ξ) (fun ξ => R ξ / 2) →
          ψ x = Tr.inclusion x.val) ∧
      ∀ y ∈ e '' Topology.cylindricalCore
        (fun ξ => D.horoballCylinderMap hΓ ξ) (fun ξ => R ξ / 2),
          Tr.inclusion ((ψ.symm y).val) = y := by
  let A : Tr.core.interior ≃ₘ⟮Tr.core.model, 𝓡 3⟯
      (⟨interior (range Tr.inclusion), isOpen_interior⟩ : TopologicalSpace.Opens H.Carrier) :=
    Tr.embedding.interiorDiffeomorph rfl
  have hA (x : Tr.core.interior) : (A x).val = Tr.inclusion x.val :=
    Tr.embedding.interiorDiffeomorph_apply_val rfl x
  have hAi (y : (⟨interior (range Tr.inclusion), isOpen_interior⟩ :
      TopologicalSpace.Opens H.Carrier)) : Tr.inclusion ((A.symm y).val) = y.val :=
    Tr.embedding.interiorDiffeomorph_symm_apply rfl y
  have hU : (⟨interior (range Tr.inclusion), isOpen_interior⟩ : TopologicalSpace.Opens H.Carrier) =
      ⟨interior (e '' Topology.cylindricalCore
        (fun ξ => D.horoballCylinderMap hΓ ξ) R), isOpen_interior⟩ := by
    apply SetLike.coe_injective
    exact congrArg interior hcore
  have h := exists_diffeomorph_interior_retained_image D e he R hR
  dsimp only at h
  rw [← hU] at h
  obtain ⟨ψ, hψ, hψi⟩ := h
  refine ⟨A.trans ψ, ?_, ?_⟩
  · intro x hx
    change ψ (A x) = Tr.inclusion x.val
    exact (hψ (A x) ((hA x).symm ▸ hx)).trans (hA x)
  · intro y hy
    change Tr.inclusion ((A.symm (ψ.symm y)).val) = y
    exact (hAi (ψ.symm y)).trans (hψi y hy)

private theorem exists_complete_metric_interior_retained_core
    (H : FiniteVolumeHyperbolicModel) (e : QΓ ≃ₜ H.Carrier)
    (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ πΓ))
    (R : D.centers → ℝ) (hR : ∀ ξ, 0 < R ξ)
    (Tr : HyperbolicTruncation H)
    (hcore : range Tr.inclusion = e '' Topology.cylindricalCore
      (fun ξ => D.horoballCylinderMap hΓ ξ) R) :
    let _ := DifferentialGeometry.Manifold.interiorChartedSpace Tr.core.model ∞ (M := Tr.core.interior)
    let _ := DifferentialGeometry.Manifold.interiorIsManifold Tr.core.model ∞ (M := Tr.core.interior)
    ∃ ψ : Tr.core.interior ≃ₘ⟮𝓡 3, 𝓡 3⟯ H.Carrier,
      let g := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric H.metric ψ
      DifferentialGeometry.RiemannianMetricComplete g ∧
      hasConstantSectionalCurvature g (-(1 / 4 : ℝ)) ∧
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) Tr.core.interior g univ =
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric univ ∧
      (∀ x y : Tr.core.interior,
        riemannianEDistOf g x y = riemannianEDistOf H.metric (ψ x) (ψ y)) ∧
      (∀ x, Tr.inclusion x.val ∈ e '' Topology.cylindricalCore
        (fun ξ => D.horoballCylinderMap hΓ ξ) (fun ξ => R ξ / 2) →
          ψ x = Tr.inclusion x.val) ∧
      ∀ y ∈ e '' Topology.cylindricalCore
        (fun ξ => D.horoballCylinderMap hΓ ξ) (fun ξ => R ξ / 2),
          Tr.inclusion ((ψ.symm y).val) = y := by
  obtain ⟨f, hf, hfi⟩ := exists_diffeomorph_interior_retained_core D H e he R hR Tr hcore
  let A := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph Tr.core.model ∞ (M := Tr.core.interior)
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace Tr.core.model ∞ (M := Tr.core.interior)
  let _ := DifferentialGeometry.Manifold.interiorIsManifold Tr.core.model ∞ (M := Tr.core.interior)
  let ψ := A.symm.trans f
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric] using
      Geometry.Metric.riemannianMetricComplete_pullbackMetricCross H.complete ψ
  · intro x v w hvw
    rw [Curvature.Riemann.sectionalCurvature_pullback]
    apply H.curvature
    let L := ψ.mfderivToContinuousLinearEquiv (by simp) x
    have hL : LinearIndependent ℝ (L.toLinearMap ∘ ![v, w]) :=
      hvw.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
    convert hL using 1
    ext i
    fin_cases i <;> rfl
  · let : MeasurableSpace H.Carrier := borel H.Carrier
    let : BorelSpace H.Carrier := ⟨rfl⟩
    let : MeasurableSpace Tr.core.interior := borel Tr.core.interior
    let : BorelSpace Tr.core.interior := ⟨rfl⟩
    rw [Analysis.Integration.Measure.riemannianVolumeMeasure_pullback]
    exact MeasureTheory.Measure.map_apply_of_aemeasurable ψ.symm.continuous.measurable.aemeasurable
      MeasurableSet.univ |>.trans (by rw [preimage_univ])
  · intro x y
    simpa only [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric] using
      Geometry.Metric.edistOf_pullbackMetricCross H.metric ψ x y
  · exact hf
  · exact hfi

private theorem exists_six_witnesses_append_of_third
    {α : Sort*} {β : Sort*} {γ : Sort*} {δ : Sort*} {ε : Sort*} {ζ : ε → Sort*}
    {p₁ p₂ p₃ p₄ p₅ p₆ p₇ : α → β → γ → δ → (x : ε) → ζ x → Prop}
    (h : ∃ a b c d x y, p₁ a b c d x y ∧ p₂ a b c d x y ∧ p₃ a b c d x y ∧
      p₄ a b c d x y ∧ p₅ a b c d x y ∧ p₆ a b c d x y)
    (hV : ∀ a b c d x y, p₃ a b c d x y → p₇ a b c d x y) :
    ∃ a b c d x y, p₁ a b c d x y ∧ p₂ a b c d x y ∧ p₃ a b c d x y ∧
      p₄ a b c d x y ∧ p₅ a b c d x y ∧ p₆ a b c d x y ∧ p₇ a b c d x y := by
  obtain ⟨a, b, c, d, x, y, hP, hQ, hR, hS, hT, hU⟩ := h
  exact ⟨a, b, c, d, x, y, hP, hQ, hR, hS, hT, hU, hV a b c d x y hR⟩

theorem exists_hyperbolicTruncation_with_complete_interior_of_translation_lattices
    (H : FiniteVolumeHyperbolicModel) (e : QΓ ≃ₜ H.Carrier)
    (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ πΓ))
    (hmetric : ∀ (p : HUpper 3) (v w : TangentSpace (𝓡 3) p),
      H.metric.inner ((e ∘ πΓ) p)
        (mfderiv (𝓡 3) (𝓡 3) (e ∘ πΓ) p v)
        (mfderiv (𝓡 3) (𝓡 3) (e ∘ πΓ) p w) =
      4 * Hyperboloid.riemannianMetric.inner ((Hyperboloid.hUpperDiffeomorph 3) p)
        (mfderiv (𝓡 3) (𝓡 3) (Hyperboloid.hUpperDiffeomorph 3) p v)
        (mfderiv (𝓡 3) (𝓡 3) (Hyperboloid.hUpperDiffeomorph 3) p w))
    (a : D.centers → PO 3 1)
    (ha : ∀ ξ, (LorentzModel.Boundary.poBoundaryMulAction (Nat.le_add_left 1 2)).smul
      (a ξ) ξ.val = LorentzModel.Boundary.MobiusTransformations.ptInfty)
    (Λ : D.centers → Submodule ℤ (Horizontal 2))
    [∀ ξ, DiscreteTopology (Λ ξ)] [∀ ξ, IsZLattice ℝ (Λ ξ)]
    (hP : ∀ ξ,
      (endStabilizer (Nat.le_add_left 1 2) Γ (Set.singleton ξ.val)).map
          (MulAut.conj (a ξ)).toMonoidHom = TranslationLattices.latticeGroup (Λ ξ))
    (R : D.centers → ℝ) (hR : ∀ ξ, 0 < R ξ) :
    ∃ b : ∀ ξ, Module.Basis (Fin 2) ℤ (Λ ξ),
      ∃ F : ∀ ξ : D.centers, Diffeomorph torusModel 𝓘(ℝ, Fin 2 → ℝ) Topology.Torus (S ξ) ∞,
        ∃ hK : IsCompact (e ''
            Topology.cylindricalCore (fun ξ => D.horoballCylinderMap hΓ ξ) R),
          ∃ A : Topology.SmoothBoundaryAtlas (𝓡 3) 3 (e ''
              Topology.cylindricalCore (fun ξ => D.horoballCylinderMap hΓ ξ) R),
            ∃ Tr : HyperbolicTruncation H, ∃ σ : Fin Tr.count ≃ D.centers,
          Tr.core = CompactCarrier.ofBoundaryAtlas A H.orientation hK ∧
          HEq Tr.inclusion
            (⟨Subtype.val, continuous_subtype_val⟩ :
              C((e '' Topology.cylindricalCore
                (fun ξ => D.horoballCylinderMap hΓ ξ) R), H.Carrier)) ∧
          Set.range Tr.inclusion =
              e '' Topology.cylindricalCore (fun ξ => D.horoballCylinderMap hΓ ξ) R ∧
          (∀ (i : Fin Tr.count) (p : CuspHalfSpace), Tr.cuspMap i p =
            e (D.horoballCylinderMap hΓ (σ i)
              (F (σ i) p.1, ⟨R (σ i) + p.2.val 0 / 2,
                add_nonneg (hR (σ i)).le (div_nonneg p.2.property (by norm_num))⟩))) ∧
          (∀ (ξ : D.centers) (t : Fin 2 → ℝ),
            (F ξ (Circle.exp (2 * Real.pi * t 0), Circle.exp (2 * Real.pi * t 1))).val =
              Quotient.mk (MulAction.orbitRel
                (endStabilizer (Nat.le_add_left 1 2) Γ (Set.singleton ξ.val))
                (HUpper (2 + 1)))
                ((LorentzModel.poMulAction (Nat.le_add_left 1 2)).smul (a ξ)⁻¹
                  (Horosphere.ofCoords (((b ξ).ofZLatticeBasis ℝ (Λ ξ)).equivFunL.symm t)
                    (Real.exp (Real.log
                      (Busemann.poConfFactor (Nat.le_add_left 1 2) (a ξ) ξ.val) -
                        D.level ξ)) (Real.exp_pos _)))) ∧
          (∀ (ξ : D.centers) (x : Horizontal 2),
            (F ξ).symm (quotientHorosphereCoordinates
                (endStabilizer (Nat.le_add_left 1 2) Γ (Set.singleton ξ.val))
                ξ.val (D.level ξ) (a ξ) (ha ξ) x) =
              (Circle.exp (2 * Real.pi * ((b ξ).ofZLatticeBasis ℝ (Λ ξ)).equivFunL x 0),
                Circle.exp (2 * Real.pi * ((b ξ).ofZLatticeBasis ℝ (Λ ξ)).equivFunL x 1))) ∧
          (let _ := DifferentialGeometry.Manifold.interiorChartedSpace Tr.core.model ∞ (M := Tr.core.interior)
          let _ := DifferentialGeometry.Manifold.interiorIsManifold Tr.core.model ∞ (M := Tr.core.interior)
          ∃ ψ : Tr.core.interior ≃ₘ⟮𝓡 3, 𝓡 3⟯ H.Carrier,
            let g := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric H.metric ψ
            DifferentialGeometry.RiemannianMetricComplete g ∧
            hasConstantSectionalCurvature g (-(1 / 4 : ℝ)) ∧
            Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) Tr.core.interior g univ =
              Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric univ ∧
            (∀ x y : Tr.core.interior,
              riemannianEDistOf g x y = riemannianEDistOf H.metric (ψ x) (ψ y)) ∧
            (∀ x, Tr.inclusion x.val ∈ e '' Topology.cylindricalCore
              (fun ξ => D.horoballCylinderMap hΓ ξ) (fun ξ => R ξ / 2) →
                ψ x = Tr.inclusion x.val) ∧
            ∀ y ∈ e '' Topology.cylindricalCore
              (fun ξ => D.horoballCylinderMap hΓ ξ) (fun ξ => R ξ / 2),
                Tr.inclusion ((ψ.symm y).val) = y) := by
  exact exists_six_witnesses_append_of_third
    (D.exists_hyperbolicTruncation_of_translation_lattices H e he hmetric a ha Λ hP R hR)
    (fun _ _ _ _ Tr _ hcore =>
      exists_complete_metric_interior_retained_core D H e he R hR Tr hcore)

end DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.FiniteCuspTruncation
