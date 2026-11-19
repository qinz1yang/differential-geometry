module

public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowOpenCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology.VectorBundle DifferentialGeometry.Topology.Morse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem normalFlow_unitDisc_core_diffeomorph_nonempty (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {S : Set M}
    (hconv : DifferentialGeometry.Geometry.Topology.IsTotallyConvex g S)
    (hB : relBoundary I S = ∅) {T : ℝ} (hT : 0 < T) :
    let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hS
    let _ := embeddedSlice_isManifold hS
    let a := normalBundlePrebundle g hEnorm hconv hB
    let _ := a.totalSpaceTopology
    let _ := a.toFiberBundle
    let _ := a.toVectorBundle
    let _ := normalBundle_isContMDiff g hEnorm hconv hB
    let _ := normalBundle_isContMDiffRiemannianBundle g hEnorm hconv hB
    ∀ e : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
        (normalBundleFiber g S) ≃ₘ⟮
          (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
            𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), I⟯ M,
      let _ := normClosedDiscBundleChartedSpace (IB := 𝓘(ℝ, Fin (maxSliceDim I S) → ℝ))
        (V := normalBundleFiber g S) (DifferentialGeometry.Geometry.Topology.normalBundle_totalSpace_finrank (I := I) S) 1 one_pos
      let _ := discCoreChartedSpace e (DifferentialGeometry.Geometry.Topology.normalBundle_totalSpace_finrank (I := I) S) T hT
      Nonempty (Diffeomorph (morseModelWithCornersHalfSpace (Module.finrank ℝ E - 1))
        (morseModelWithCornersHalfSpace (Module.finrank ℝ E - 1))
        {z : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
          (normalBundleFiber g S) // ‖z.2‖ ≤ 1}
        {x : M // ‖(e.symm x).2‖ ≤ T} ∞) := by
  intro hS _ _ a _ _ _ _ _ e _ _
  exact ⟨unitDiscCoreDiffeomorph e (DifferentialGeometry.Geometry.Topology.normalBundle_totalSpace_finrank (I := I) S) T hT⟩

end DifferentialGeometry.Geometry.Collapse
