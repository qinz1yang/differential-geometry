module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
public import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain.CutCore
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransport
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def PieceEmbedding.ofModel {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
    (M : Boundary.ClosedModel W g) (Q : Type u) [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 3) Q]
    [IsManifold (𝓡∂ 3) ∞ Q] [CompactSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [ConnectedSpace Q] (j : Q → M.X) (hj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ j)
    (hjb : ∀ q, Bijective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) j q)) (hji : Injective j) :
    PieceEmbedding W :=
  GraphManifold.PieceEmbedding.ofComp Q j hj hjb hji M.ψ

theorem PieceEmbedding.ofModel_range {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g) (Q : Type u)
    [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 3) Q] [IsManifold (𝓡∂ 3) ∞ Q]
    [CompactSpace Q] [T2Space Q] [SecondCountableTopology Q] [ConnectedSpace Q] (j : Q → M.X)
    (hj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ j) (hjb : ∀ q, Bijective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) j q))
    (hji : Injective j) :
    range (Collapse.PieceEmbedding.ofModel M Q j hj hjb hji).map = M.ψ '' range j ∧
      pieceBoundary (Collapse.PieceEmbedding.ofModel M Q j hj hjb hji) =
        M.ψ '' (j '' (𝓡∂ 3).boundary Q) :=
  GraphManifold.PieceEmbedding.ofComp_range Q j hj hjb hji M.ψ

theorem ClosedCutChoice.transport {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    (D : ClosedCutChoice S B) :
    M.ψ '' D.M₃ = M.ψ '' D.M₂ \ Topology.relInterior (M.ψ '' D.M₂) (M.ψ '' D.edgeSet) ∧
      M.ψ '' frontier D.slimSet = frontier (M.ψ '' D.slimSet) ∧
      (∀ j (T : Set (BlockSpace (fun _ : GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
          S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => EuclideanSpace ℝ (Fin 2)))),
        (S.chain.toStageChainWithPlanes.cutQ j ∘ M.ψ.symm) ⁻¹' T =
          M.ψ '' (S.chain.toStageChainWithPlanes.cutQ j ⁻¹' T)) ∧
      M.ψ '' D.edgeSource = (S.chain.toStageChainWithPlanes.cutQ 1 ∘ M.ψ.symm) ⁻¹' D.edgeBaseOpen ∧
      M.ψ '' D.circleSource =
        (S.chain.toStageChainWithPlanes.cutQ 0 ∘ M.ψ.symm) ⁻¹' D.circleBaseOpen := by
  refine ⟨?_, ?_, fun j T => (M.ψ.image_eq_preimage_symm (S.chain.toStageChainWithPlanes.cutQ j ⁻¹' T)).symm, ?_, ?_⟩
  · rw [DifferentialGeometry.Topology.relInterior_image_diffeomorph M.ψ, ← image_sdiff (f := M.ψ) M.ψ.injective]
    rfl
  · exact M.ψ.toHomeomorph.image_frontier D.slimSet
  · exact M.ψ.image_eq_preimage_symm (S.chain.toStageChainWithPlanes.cutQ 1 ⁻¹' D.edgeBaseOpen)
  · exact M.ψ.image_eq_preimage_symm (S.chain.toStageChainWithPlanes.cutQ 0 ⁻¹' D.circleBaseOpen)

end DifferentialGeometry.Geometry.Collapse
