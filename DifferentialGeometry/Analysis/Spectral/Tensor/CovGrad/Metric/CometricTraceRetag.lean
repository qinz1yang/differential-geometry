import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.CometricDoubleTrace
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.Covariant
import DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism
import DifferentialGeometry.Geometry.Metric.OrthonormalFrame.Parseval

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace DeTurck

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance traceRetagTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance traceRetagTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance traceRetagTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance traceRetagTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem trace_slot_flat (q h : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) :
    cometricDoubleTraceFib (I := I) h 0 x D =
      cometricDoubleTraceFib (I := I) q 0 x
        (slotExtendPointwise (I := I) (M := M) 1 1 x
          ((g0FlatCLM (I := I) q x).comp (inverseMetricSharpFib (I := I) h x)) D) := by
  classical
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro mm
  beta_reduce
  rw [cometricDoubleTraceFib_toModel (I := I) h 0 x D]
  rw [modelDoubleTrace_apply (E := E) 0 (cometricLmodel (I := I) h x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) h x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel D) mm]
  rw [cometricDoubleTraceFib_toModel (I := I) q 0 x]
  rw [modelDoubleTrace_apply (E := E) 0 (cometricLmodel (I := I) q x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) q x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel
      (slotExtendPointwise (I := I) (M := M) 1 1 x
        ((g0FlatCLM (I := I) q x).comp (inverseMetricSharpFib (I := I) h x)) D)) mm]
  have hslot : ∀ a : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel
          (slotExtendPointwise (I := I) (M := M) 1 1 x
            ((g0FlatCLM (I := I) q x).comp (inverseMetricSharpFib (I := I) h x)) D)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x)) mm)) =
        Tensor0SSpace.toModel D
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) h x
                (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x)))) mm)) := by
    intro a
    rw [slotExtendFib_apply_eval]
    rw [ContinuousLinearMap.comp_apply, g0FlatCLM_apply]
    change q.inner x
        (inverseMetricSharpFib (I := I) h x
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) D
            (smoothOrthoFrame (I := I) q x a x)))
        (smoothOrthoFrame (I := I) q x a x) = _
    rw [q.symm x]
    rw [← cotangentToDual_g0FlatCLM (I := I) q x
      (smoothOrthoFrame (I := I) q x a x)]
    rw [← cotangentToDualLinear_apply]
    rw [← inverseMetricSharpFib_inner (I := I) h x
      (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x))]
    rw [h.symm x]
    rw [inverseMetricSharpFib_inner, cotangentToDualLinear_apply, cotangentToDual_apply]
    change Tensor0SSpace.eval
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) D
          (smoothOrthoFrame (I := I) q x a x))
        (fun _ => inverseMetricSharpFib (I := I) h x
          (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x))) = _
    rw [TensorMultilinear.tensor0S_curry_apply_eval]
    rw [← Tensor0SSpace.toModel_apply_tangent]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [Finset.sum_congr rfl (fun a _ => hslot a)]
  have horthH : ∀ i j : Fin (Module.finrank ℝ E),
      h.inner x (smoothOrthoFrame (I := I) h x i x)
        (smoothOrthoFrame (I := I) h x j x) = if i = j then (1 : ℝ) else 0 :=
    fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) h x i j
  have hF : ∀ a : Fin (Module.finrank ℝ E),
      tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) h x
            (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x))) =
        ∑ c : Fin (Module.finrank ℝ E),
          q.inner x (smoothOrthoFrame (I := I) q x a x)
              (smoothOrthoFrame (I := I) h x c x) •
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) h x c x) := by
    intro a
    have hexp := orthonormal_tangent_expansion (I := I) (M := M) h x
      (fun c => smoothOrthoFrame (I := I) h x c x) horthH
      (inverseMetricSharpFib (I := I) h x
        (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x)))
    calc
      tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) h x
            (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x))) =
          ∑ c : Fin (Module.finrank ℝ E),
            h.inner x (smoothOrthoFrame (I := I) h x c x)
                (inverseMetricSharpFib (I := I) h x
                  (g0FlatCLM (I := I) q x
                    (smoothOrthoFrame (I := I) q x a x))) •
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) h x c x) := by
        simpa only [map_sum, map_smul] using congrArg
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) hexp.symm
      _ = _ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        rw [h.symm x, inverseMetricSharpFib_inner, cotangentToDualLinear_apply,
          cotangentToDual_g0FlatCLM]
  have horthQ : ∀ i j : Fin (Module.finrank ℝ E),
      q.inner x (smoothOrthoFrame (I := I) q x i x)
        (smoothOrthoFrame (I := I) q x j x) = if i = j then (1 : ℝ) else 0 :=
    fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) q x i j
  have hQexp : ∀ c : Fin (Module.finrank ℝ E),
      (∑ a : Fin (Module.finrank ℝ E),
          q.inner x (smoothOrthoFrame (I := I) q x a x)
              (smoothOrthoFrame (I := I) h x c x) •
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x)) =
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) h x c x) := by
    intro c
    simpa only [map_sum, map_smul] using congrArg
      (tangentSpaceModelContinuousLinearEquiv (I := I) x)
        (orthonormal_tangent_expansion (I := I) (M := M) q x
          (fun a => smoothOrthoFrame (I := I) q x a x) horthQ
          (smoothOrthoFrame (I := I) h x c x))
  symm
  calc
    (∑ a : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) h x
                (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x)))) mm))) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
        q.inner x (smoothOrthoFrame (I := I) q x a x)
            (smoothOrthoFrame (I := I) h x c x) *
          Tensor0SSpace.toModel D
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) q x a x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) h x c x)) mm)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hF a]
        change (((Tensor0SSpace.toModel D).curryLeft
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x))).curryLeft
              (∑ c : Fin (Module.finrank ℝ E),
                q.inner x (smoothOrthoFrame (I := I) q x a x)
                    (smoothOrthoFrame (I := I) h x c x) •
                  tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (smoothOrthoFrame (I := I) h x c x))) mm = _
        rw [map_sum, sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, smul_apply, smul_eq_mul]
        rfl
    _ = ∑ c : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
        q.inner x (smoothOrthoFrame (I := I) q x a x)
            (smoothOrthoFrame (I := I) h x c x) *
          Tensor0SSpace.toModel D
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) q x a x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) h x c x)) mm)) :=
      Finset.sum_comm
    _ = ∑ c : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) h x c x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) h x c x)) mm)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hlin :
            Tensor0SSpace.toModel D
                (Fin.cons
                  (∑ a : Fin (Module.finrank ℝ E),
                    q.inner x (smoothOrthoFrame (I := I) q x a x)
                        (smoothOrthoFrame (I := I) h x c x) •
                      tangentSpaceModelContinuousLinearEquiv (I := I) x
                        (smoothOrthoFrame (I := I) q x a x))
                  (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (smoothOrthoFrame (I := I) h x c x)) mm)) =
              ∑ a : Fin (Module.finrank ℝ E),
                q.inner x (smoothOrthoFrame (I := I) q x a x)
                    (smoothOrthoFrame (I := I) h x c x) *
                  Tensor0SSpace.toModel D
                    (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                        (smoothOrthoFrame (I := I) q x a x))
                      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                        (smoothOrthoFrame (I := I) h x c x)) mm)) := by
          change ((Tensor0SSpace.toModel D).curryLeft
              (∑ a : Fin (Module.finrank ℝ E),
                q.inner x (smoothOrthoFrame (I := I) q x a x)
                    (smoothOrthoFrame (I := I) h x c x) •
                  tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (smoothOrthoFrame (I := I) q x a x)))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) h x c x)) mm) = _
          rw [map_sum, sum_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, smul_apply, smul_eq_mul]
          rfl
        rw [← hlin, hQexp c]

end DeTurck
end Spectral
end Analysis
end DifferentialGeometry
