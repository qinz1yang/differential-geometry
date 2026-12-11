module

public import DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj.ChartTwistIdentity
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivative

public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartTensorRSInputSlotCorrection_chartComp_formula
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (B : Π b' : M, TangentSpace I b') {b : M}
    (hb : b ∈ (chartAt H α).source) (k : Fin r)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          (chartTensorRSInputSlotCorrection (I := I) r s g α T B b k)) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
          (Tensor0SSpace.ofModel
            ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
              (fun i : Fin r =>
                (chartTrivializationLinearMap (I := I) (M := M) α b).comp
                  (tangentLinearMapToModel
                    (SlotSubstitution.tangentSlotCLM (I := I) r k
                      (chartLeviCivitaParallelCLM (I := I) g α b B) i))))))
        (fun j : Fin s =>
          chartTrivializationLinearMapSymm (I := I) (M := M) α b
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (Jdx j))) := by
  classical
  rw [Spectral.Tensor.TrivProj.triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
    r s α hb (chartTensorRSInputSlotCorrection (I := I) r s g α T B b k)]
  rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentProjection_apply]
  rw [Spectral.Tensor.ChartTensor.InnerBounds.chartRSTwistInv_apply]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
          chartTensorRSInputSlotCorrection (I := I) r s g α T B b k)
        (Tensor0SSpace.ofModel
          ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
      (fun j : Fin s =>
        chartTrivializationLinearMapSymm (I := I) (M := M) α b
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (Jdx j))) = _
  rw [Tensor0SSpace.toModel_apply_model_vector]
  change Tensor0SSpace.eval
      (chartTensorRSInputSlotCorrection (I := I) r s g α T B b k
        (Tensor0SSpace.ofModel
          ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
      (fun j : Fin s =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (Jdx j)))) = _
  rw [chartTensorRSInputSlotCorrection_apply (I := I) r s g α T B b k
    (Tensor0SSpace.ofModel
      ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
        (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)))
    (fun j : Fin s =>
      (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
        (chartTrivializationLinearMapSymm (I := I) (M := M) α b
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (Jdx j))))]
  have hsubst :
      SlotSubstitution.tensorSlotSubstCLM (I := I) r b
          (SlotSubstitution.tangentSlotCLM (I := I) r k
            (chartLeviCivitaParallelCLM (I := I) g α b B))
          (Tensor0SSpace.ofModel
            ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
              (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))) =
        Tensor0SSpace.ofModel
          ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
            (fun i : Fin r =>
              (chartTrivializationLinearMap (I := I) (M := M) α b).comp
                (tangentLinearMapToModel
                  (SlotSubstitution.tangentSlotCLM (I := I) r k
                    (chartLeviCivitaParallelCLM (I := I) g α b B) i)))) := by
    apply Tensor0SSpace.toModel_injective
    refine ContinuousMultilinearMap.ext ?_
    intro v
    change Tensor0SSpace.eval
        (SlotSubstitution.tensorSlotSubstCLM (I := I) r b
          (SlotSubstitution.tangentSlotCLM (I := I) r k
            (chartLeviCivitaParallelCLM (I := I) g α b B))
          (Tensor0SSpace.ofModel
            ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
              (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
        (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm (v i)) =
      ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
        (fun i : Fin r =>
          (chartTrivializationLinearMap (I := I) (M := M) α b).comp
            (tangentLinearMapToModel
              (SlotSubstitution.tangentSlotCLM (I := I) r k
                (chartLeviCivitaParallelCLM (I := I) g α b B) i)))) v
    rw [tensorSlotSubstCLM_apply (I := I) r b
      (SlotSubstitution.tangentSlotCLM (I := I) r k
        (chartLeviCivitaParallelCLM (I := I) g α b B))
      (Tensor0SSpace.ofModel
        ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)))
      (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm (v i))]
    change ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
        (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) b
        (SlotSubstitution.tangentSlotCLM (I := I) r k
          (chartLeviCivitaParallelCLM (I := I) g α b B) i
            ((tangentSpaceModelContinuousLinearEquiv (I := I) b).symm (v i)))) = _
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
  rw [hsubst, Tensor0SSpace.toModel_apply_model_vector]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartTensorRSOutputSlotCorrection_chartComp_formula
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (B : Π b' : M, TangentSpace I b') {b : M}
    (hb : b ∈ (chartAt H α).source) (l : Fin s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          (chartTensorRSOutputSlotCorrection (I := I) r s g α T B b l)) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
          (Tensor0SSpace.ofModel
            ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
              (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
        (fun j : Fin s =>
          tangentLinearMapToModel
            (SlotSubstitution.tangentSlotCLM (I := I) s l
              (chartLeviCivitaParallelCLM (I := I) g α b B) j)
            (chartTrivializationLinearMapSymm (I := I) (M := M) α b
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (Jdx j)))) := by
  classical
  rw [Spectral.Tensor.TrivProj.triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
    r s α hb (chartTensorRSOutputSlotCorrection (I := I) r s g α T B b l)]
  rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentProjection_apply]
  rw [Spectral.Tensor.ChartTensor.InnerBounds.chartRSTwistInv_apply]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
          chartTensorRSOutputSlotCorrection (I := I) r s g α T B b l)
        (Tensor0SSpace.ofModel
          ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
      (fun j : Fin s =>
        chartTrivializationLinearMapSymm (I := I) (M := M) α b
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (Jdx j))) = _
  rw [Tensor0SSpace.toModel_apply_model_vector]
  change Tensor0SSpace.eval
      (chartTensorRSOutputSlotCorrection (I := I) r s g α T B b l
        (Tensor0SSpace.ofModel
          ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
      (fun j : Fin s =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (Jdx j)))) = _
  rw [chartTensorRSOutputSlotCorrection_apply (I := I) r s g α T B b l]
  change Tensor0SSpace.eval
      (T b (Tensor0SSpace.ofModel
        ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
      (fun j => SlotSubstitution.tangentSlotCLM (I := I) s l
        (chartLeviCivitaParallelCLM (I := I) g α b B) j
          ((tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
            (chartTrivializationLinearMapSymm (I := I) (M := M) α b
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (Jdx j))))) = _
  rw [Tensor0SSpace.toModel_apply_model_vector]
  congr 1

end Elliptic
end Analysis
end DifferentialGeometry
