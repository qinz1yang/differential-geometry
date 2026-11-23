module

public import DifferentialGeometry.Geometry.Collapse.ClosedModelCusp
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
public import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain.CutCore
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeSublevel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransport
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSmoothBases
public import DifferentialGeometry.Geometry.Fibration.StageChainSmoothBasesEuclid
public import DifferentialGeometry.Topology.Manifold.LinearChartMaps
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromExportsAndLinks
public import DifferentialGeometry.Geometry.Collapse.EdgeRowSequence
public import DifferentialGeometry.Geometry.Operator.Pullback
public import DifferentialGeometry.Topology.Manifold.SmallTransport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
  (S : ClosedChainOrientedRowsSource K R M δ εr Λz)

abbrev blockSpace : Type :=
  BlockSpace (fun _ : GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => ℝ²)

abbrev edgeDomain : Set M.X :=
  gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1

def edgeParent : TopologicalSpace.Opens W.Carrier :=
  ⟨M.ψ '' S.edgeDomain,
    M.ψ.toHomeomorph.isOpenMap _ (isOpen_gafStageDomain5 _ 1)⟩

theorem mem_edgeParent {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {x : W.Carrier} :
    x ∈ S.edgeParent ↔ M.ψ.symm x ∈ S.edgeDomain := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rwa [M.ψ.symm_apply_apply]
  · intro h
    exact ⟨M.ψ.symm x, h, M.ψ.apply_symm_apply x⟩

theorem edgeParent_interior : (S.edgeParent : Set W.Carrier) ⊆ W.interior := by
  have : BoundarylessManifold W.model W.Carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty M.boundary_empty
  intro x _
  exact BoundarylessManifold.isInteriorPoint

theorem stageProjW_apply (j : Fin 3) (q : M.X) :
    S.stageProjW j (M.ψ q) = S.chain.toStageChainWithPlanes.cutQ j q := by
  change S.chain.toStageChainWithPlanes.cutQ j (M.ψ.symm (M.ψ q)) = _
  rw [M.ψ.symm_apply_apply]

def edgeProj (A : SmoothStageBases S) :
    C(S.edgeParent, ↥(S.chain.toChain.finalBase 1)) where
  toFun x := ⟨S.stageProjW 1 x.1,
    A.proj.mapsTo_base 1 ((mem_edgeParent (S := S)).1 x.2)⟩
  continuous_toFun :=
    ((S.stageProjW_smooth 1).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem edgeProj_val (A : SmoothStageBases S) (x : S.edgeParent) :
    ((S.edgeProj A x : ↥(S.chain.toChain.finalBase 1)) : BlockSpace
      (fun _ : GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => ℝ²)) = S.stageProjW 1 x.1 :=
  rfl

theorem edgeProj_smooth (A : SmoothStageBases S) :
    letI := A.edgeChartedSpace1
    ContMDiff W.model (𝓡 1) ∞ (S.edgeProj A) := by
  let _ := A.edgeChartedSpace1
  have := A.edge_isManifold1.1
  refine contMDiff_into_linear (W := S.chain.toChain.finalBase 1) ?_
    (S.edgeProj A).continuous ?_
  · exact linearChartedSpace_chartAt_eq_continuousLinearMap _ _ _ _ _ _ _ _ _ _
  · exact (S.stageProjW_smooth 1).comp contMDiff_subtype_val

theorem edgeProj_submersion (A : SmoothStageBases S) :
    letI := A.edgeChartedSpace1
    ∀ x : S.edgeParent, Surjective (mfderiv W.model (𝓡 1) (S.edgeProj A) x) := by
  let _ := A.edgeChartedSpace1
  have hman := A.edge_isManifold1.1
  intro x
  refine surjective_mfderiv_of_val_ne_zero (W := S.chain.toChain.finalBase 1)
    A.edge_isManifold1.2.1 (by simp) (S.edgeProj_smooth A) x ?_
  intro hzero
  have hx := x.2
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨j, hjb, hjc, hjh⟩ := hp
  obtain ⟨-, hsub⟩ := A.proj.edge_submersion j hjb hjc hjh
  have hπx := ((S.stageProjW_smooth 1) x.1).mdifferentiableAt (by simp)
  have h0 := mfderiv_comp_subtype_val (I := W.model) S.edgeParent
    (g := fun z : S.edgeParent => ((S.edgeProj A z : ↥(S.chain.toChain.finalBase 1)) :
      S.blockSpace)) (fun _ => rfl) x hπx
  have h0' : mfderiv W.model 𝓘(ℝ, S.blockSpace) (S.stageProjW 1) (M.ψ p) = 0 := by
    exact Eq.mpr (congrArg (fun y : W.Carrier =>
      mfderiv W.model 𝓘(ℝ, S.blockSpace) (S.stageProjW 1) y = 0) hpx)
      (h0.symm.trans hzero)
  have hπ := ((S.stageProjW_smooth 1) (M.ψ p)).mdifferentiableAt (by simp)
  have hns := not_surjective_mfderiv_of_zero (ψ := (M.ψ : M.X → W.Carrier))
    (pr := S.stageProjW 1)
    ((S.F.ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector _ _ j)) p
    (f := fun q => ((S.F.ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector _ _ j))
      (S.chain.toStageChainWithPlanes.cutQ 1 q))
    (fun q => congrArg _ (S.stageProjW_apply 1 q).symm) (M.ψ.mdifferentiable (by simp) p)
    hπ h0'
  exact hns hsub

def edgeHeightP : S.edgeParent → ℝ :=
  fun x => S.edgeHeightW x.1

theorem edgeHeightP_smooth : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ S.edgeHeightP :=
  S.edgeHeightW_smooth.comp contMDiff_subtype_val

end ClosedChainOrientedRowsSource

section ClosedGeometricExportsOfRows

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold _root_.Topology
open DifferentialGeometry _root_.DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

universe u


structure ClosedRowsNumerics {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) : Prop where
  eps_lt : εr < 1 / 2
  qe_le : R.later.err.co.qe ≤ 1 / 2
  gamma_nonneg : 0 ≤ R.later.circle.γ
  gamma_le : R.later.circle.γ ≤ 3 / 4
  e_le : R.later.err.co.e₀ ≤ 1 / 1000
  strategy_below : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K))
  nb_eq : T.Nb = maxNb
  cw_eq : T.cw = maxCw

structure ClosedCutDecompositionFacts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    (D : ClosedCutChoice S B) : Prop where
  edge_compact : IsCompact D.edgeSet
  remainder_compact : IsCompact D.M₃
  M₂_eq : D.M₂ = D.edgeSet ∪ D.M₃
  cover : S.chain.zeroUnion ∪ D.slimSet ∪ D.edgeSet ∪ D.M₃ = univ
  zero_slim : Disjoint (interior S.chain.zeroUnion) (interior D.slimSet)
  zero_edge : Disjoint (interior S.chain.zeroUnion) (interior D.edgeSet)
  zero_remainder : Disjoint (interior S.chain.zeroUnion) (interior D.M₃)
  slim_edge : Disjoint (interior D.slimSet) (interior D.edgeSet)
  slim_remainder : Disjoint (interior D.slimSet) (interior D.M₃)
  edge_remainder : Disjoint (interior D.edgeSet) (interior D.M₃)

structure ClosedCutDecompositionFactsForAllChoices {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S) : Prop where
  facts : ∀ D : ClosedCutChoice S B, ClosedCutDecompositionFacts D

structure ClosedExitsOverWithoutCharts {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    (choice : ClosedCutChoice S B) where
  zero : ZeroDomainExit S
  stages : ClosedStageGeometryWithoutCharts choice zero
  slim : SlimCutExit stages
  edge : EdgeCutExit stages
  remainder : CircleCutExit stages
  faces : JunctionFaceExit stages slim edge remainder
  rims : JunctionRimExit stages slim edge remainder faces

def ClosedExitsOverWithoutCharts.toExports {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} (O : ClosedExitsOverWithoutCharts choice) :
    ClosedGeometricExportsWithoutCharts S B :=
  ⟨choice, O.zero, O.stages, O.slim, O.edge, O.remainder, O.faces, O.rims⟩

structure RemainingRowExitsForAllChoices {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S) : Prop where
  exits : ∀ D : ClosedCutChoice S B, ClosedCutDecompositionFacts D → Nonempty (ClosedExitsOverWithoutCharts D)

theorem closed_geometric_exports_without_charts_of_rows {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (N : ClosedRowsNumerics S) (Htail : ClosedCutDecompositionFactsForAllChoices S B)
    (Hrows : RemainingRowExitsForAllChoices S B) : Nonempty (ClosedGeometricExportsWithoutCharts S B) := by
  exact (exists_closedCutChoice S B N.eps_lt N.qe_le N.gamma_nonneg N.gamma_le).elim
    fun D _ => (Hrows.exits D (Htail.facts D)).map ClosedExitsOverWithoutCharts.toExports

theorem closed_rows_of_stage_rows_link {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (hJ1 : ∀ (A : SmoothDecompositionGeometry W (BoundaryTori.empty W)) (D : CutChoice A),
      CutGeometry A D →
      ∃ Rw : Rows W (BoundaryTori.empty W), RowsDecompositionLink A D Rw)
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (N : ClosedRowsNumerics S) (Htail : ClosedCutDecompositionFactsForAllChoices S B)
    (Hrows : RemainingRowExitsForAllChoices S B) :
    ∃ Rw : Rows W (BoundaryTori.empty W), ClosedRowsLink S B Rw := by
  exact (closed_geometric_exports_without_charts_of_rows S B N Htail Hrows).elim
    fun G => closed_rows_of_chain_outputs74_of_assembler hJ1 S B G

end ClosedGeometricExportsOfRows

section SmallEdgeThreshold

open DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry DifferentialGeometry.Manifold Set Bundle Metric Function WithLp
open DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Analysis _root_.DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.MetricGeometry
open scoped Manifold ContDiff NNReal ENNReal _root_.Topology

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

universe u

local notation "I3" => 𝓡 3

section CanonicalBundles

variable {M : Type u} [mM : MetricSpace M] [cM : ChartedSpace E3 M]
  [sM : IsManifold I3 ∞ M] (S : SmallManifoldModel (I := I3) M)


@[instance_reducible] def _root_.DifferentialGeometry.Manifold.SmallManifoldModel.riemannianBundle
    (g : SmoothRiemannianMetric I3 M) :
    RiemannianBundle (fun x : S.Carrier => TangentSpace I3 x) :=
  ⟨(S.metric g).toRiemannianMetric⟩

theorem smallModel_edgeManifold (g : SmoothRiemannianMetric I3 M)
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) :
    letI := S.metricSpace
    letI := S.riemannianBundle g
    IsRiemannianManifold I3 S.Carrier := by
  let smallMetric := S.metricSpace
  let smallBundle := S.riemannianBundle g
  let : IsContinuousRiemannianBundle E3 (fun x : S.Carrier => TangentSpace I3 x) :=
    Bundle.instIsContinuousRiemannianBundle ((S.metric g).toContinuousRiemannianMetric)
  have hnorm : IsMetricNorm (S.metric g) := isMetricNorm_of_riemannianBundle (S.metric g)
  refine ⟨fun x y => ?_⟩
  rw [← riemannianEDistOf_eq_riemannianEDist (S.metric g) hnorm,
    S.metric_aligned g hmetric, edist_dist]

omit sM in
def _root_.DifferentialGeometry.Manifold.SmallManifoldModel.edgeFibreHomeomorph
    (O : TopologicalSpace.Opens S.Carrier) (Δ : ℝ) (F f ρ : M → ℝ) :
    {y : O // (f ∘ S.diffeo) y = 0 ∧
      0 ≤ 4 * Δ - edgeRowHeight Δ (F ∘ S.diffeo) (ρ ∘ S.diffeo) y} ≃ₜ
    {y : S.diffeo '' (O : Set S.Carrier) // f y = 0 ∧
      0 ≤ 4 * Δ - edgeRowHeight Δ F ρ y} :=
  (S.diffeo.toHomeomorph.image (O : Set S.Carrier)).subtype (fun _y => Iff.rfl)

end CanonicalBundles


end SmallEdgeThreshold

end DifferentialGeometry.Geometry.Collapse
