module

public import DifferentialGeometry.Geometry.Collapse.EdgeStageGeometry
public import DifferentialGeometry.Topology.Manifold.LinearChartSurjectivity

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

abbrev circleDomain : Set M.X :=
  gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 0

def circleParent : TopologicalSpace.Opens W.Carrier :=
  ⟨M.ψ '' S.circleDomain,
    M.ψ.toHomeomorph.isOpenMap _ (isOpen_gafStageDomain5 _ 0)⟩

theorem mem_circleParent {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {x : W.Carrier} :
    x ∈ S.circleParent ↔ M.ψ.symm x ∈ S.circleDomain := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rwa [M.ψ.symm_apply_apply]
  · intro h
    exact ⟨M.ψ.symm x, h, M.ψ.apply_symm_apply x⟩

theorem circleParent_interior : (S.circleParent : Set W.Carrier) ⊆ W.interior := by
  have : BoundarylessManifold W.model W.Carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty M.boundary_empty
  intro x _
  exact BoundarylessManifold.isInteriorPoint

def circleProj (A : SmoothStageBases S) :
    C(S.circleParent, ↥(S.chain.toChain.finalBase 0)) where
  toFun x := ⟨S.stageProjW 0 x.1,
    A.proj.mapsTo_base 0 ((mem_circleParent (S := S)).1 x.2)⟩
  continuous_toFun :=
    ((S.stageProjW_smooth 0).continuous.comp continuous_subtype_val).subtype_mk _

theorem circleProj_smooth (A : SmoothStageBases S) :
    letI := A.circleChartedSpace
    ContMDiff W.model (𝓡 2) ∞ (S.circleProj A) := by
  let _ := A.circleChartedSpace
  have := A.circle_isManifold.1
  refine contMDiff_into_linear (W := S.chain.toChain.finalBase 0) ?_
    (S.circleProj A).continuous ?_
  · intro y
    let j := continuousLinearChartIndex (S.chain.toChain.finalBase 0)
      (fun j => markedCondition
        (gafCircleVector S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas j)
        (gafCircleMarker S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas j)
        (S.F.ρ j.1) 1) A.charts.circle_cover y
    refine ⟨(S.F.ρ j.1)⁻¹ • gafCircleVector
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas j, ?_⟩
    intro y' _
    rfl
  · exact (S.stageProjW_smooth 0).comp contMDiff_subtype_val

theorem circleProj_submersion (A : SmoothStageBases S) :
    letI := A.circleChartedSpace
    ∀ x : S.circleParent, Surjective (mfderiv W.model (𝓡 2) (S.circleProj A) x) := by
  let _ := A.circleChartedSpace
  have hman := A.circle_isManifold.1
  rintro ⟨y, hy⟩
  have hy' := hy
  obtain ⟨p, hp, hpx⟩ := hy'
  obtain ⟨j, hjb, hjc⟩ := hp
  obtain ⟨-, hsub⟩ := A.proj.circle_submersion j hjb hjc
  subst hpx
  let κ : S.blockSpace →L[ℝ] ℝ² := (S.F.ρ j.1)⁻¹ • gafCircleVector _ j
  have hg : MDifferentiableAt W.model 𝓘(ℝ, ℝ²) (fun y' => κ (S.stageProjW 0 y')) (M.ψ p) :=
    (κ.contDiff.contMDiff.comp (S.stageProjW_smooth 0) (M.ψ p)).mdifferentiableAt (by simp)
  have hgs := surjective_mfderiv_of_comp_surjective (ψ := (M.ψ : M.X → W.Carrier))
    (g := fun y' => κ (S.stageProjW 0 y')) p
    (f := fun q => κ (S.chain.toStageChainWithPlanes.cutQ 0 q))
    (fun q => congrArg κ (S.stageProjW_apply 0 q).symm) (M.ψ.mdifferentiable (by simp) p) hg
    hsub
  have hgs' := surjective_mfderiv_subtype_val (I := W.model) S.circleParent
    (g := fun z : S.circleParent =>
      κ ((S.circleProj A z : ↥(S.chain.toChain.finalBase 0)) : S.blockSpace))
    (f := fun y' => κ (S.stageProjW 0 y')) (fun _ => rfl) ⟨M.ψ p, hy⟩ hg hgs
  exact surjective_mfderiv_of_coord_surjective A.circle_isManifold.2.1 κ
    (S.circleProj_smooth A) ⟨M.ψ p, hy⟩ hgs'

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
