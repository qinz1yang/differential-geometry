module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.CometricDoubleTrace
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.Covariant

@[expose] public section

open DifferentialGeometry.TensorMultilinear
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Integral.L2

noncomputable section

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem cometricDoubleTraceFib_eq_sum_curry_local (g₀ : SmoothRiemannianMetric I M)
    (b : ℕ) (x : M) (D : Tensor0SSpace (b + 2) I x) :
    cometricDoubleTraceFib (I := I) g₀ b x D =
      ∑ k : Fin (Module.finrank ℝ E),
        tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) b x
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (b + 1) x D
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              (cometricLmodel (I := I) g₀ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)))))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((Module.finBasis ℝ E) k)) := by
  classical
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  beta_reduce
  nth_rewrite 2 [← Tensor0SSpace.toModelL_apply (s := b) (x := x)]
  rw [map_sum (Tensor0SSpace.toModelL b x)]
  rw [cometricDoubleTraceFib_toModel, modelDoubleTrace_apply (E := E) b
    (cometricLmodel (I := I) g₀ x)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Tensor0SSpace.toModelL_apply]
  rw [tensor0S_curry_toModel_apply (I := I) (M := M)
    (T := tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (b + 1) x D
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
        (cometricLmodel (I := I) g₀ x
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))))
    (v0 := ((Module.finBasis ℝ E) k)) (vs := m)]
  rw [tensor0S_curry_toModel_apply (I := I) (M := M) (T := D)
    (v0 := cometricLmodel (I := I) g₀ x
      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis k)))
    (vs := Fin.cons ((Module.finBasis ℝ E) k) m)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem toModel_slotExtend_two_apply_local (g₀ : SmoothRiemannianMetric I M)
    (b s : ℕ) (Φ : SmoothCcTensor g₀ b s) (x : M) (D : Tensor0SSpace (b + 2) I x)
    (a c : E) (m : Fin s → E) :
    Tensor0SSpace.toModel
        ((slotExtend (I := I) (M := M) g₀ (b + 1) (s + 1)
          (slotExtend (I := I) (M := M) g₀ b s Φ)).toSection x D)
        (Fin.cons a (Fin.cons c m)) =
      Tensor0SSpace.toModel
        ((Φ.toSection x)
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) b x
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (b + 1) x D
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm a))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm c))) m := by
  rw [show ((slotExtend (I := I) (M := M) g₀ (b + 1) (s + 1)
        (slotExtend (I := I) (M := M) g₀ b s Φ)).toSection x) =
      slotExtendPointwise (I := I) (M := M) (b + 1) (s + 1) x
        (slotExtendPointwise (I := I) (M := M) b s x (Φ.toSection x)) from rfl]
  rw [slotExtendFib_apply_eval (I := I) (M := M) (b + 1) (s + 1) x
    (slotExtendPointwise (I := I) (M := M) b s x (Φ.toSection x)) D a (Fin.cons c m)]
  rw [show (slotExtendPointwise (I := I) (M := M) b s x (Φ.toSection x))
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (b + 1) x D
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm a)) =
      slotExtendPointwise (I := I) (M := M) b s x (Φ.toSection x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (b + 1) x D
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm a)) from rfl]
  rw [slotExtendFib_apply_eval (I := I) (M := M) b s x (Φ.toSection x)
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (b + 1) x D
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm a)) c m]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem cometricDoubleTraceFib_comp_slotExtend_slotExtend
    (g : SmoothRiemannianMetric I M) (b s : ℕ) (Phi : SmoothCcTensor g b s) (x : M) :
    (cometricDoubleTraceFib (I := I) g s x).comp
        ((slotExtend (I := I) (M := M) g (b + 1) (s + 1)
          (slotExtend (I := I) (M := M) g b s Phi)).toSection x) =
      (Phi.toSection x).comp (cometricDoubleTraceFib (I := I) g b x) := by
  classical
  apply ContinuousLinearMap.ext
  intro D
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  beta_reduce
  rw [cometricDoubleTraceFib_eq_sum_curry_local (I := I) g b x D]
  rw [map_sum (Phi.toSection x)]
  nth_rewrite 2 [← Tensor0SSpace.toModelL_apply (s := s) (x := x)]
  rw [map_sum (Tensor0SSpace.toModelL s x)]
  rw [cometricDoubleTraceFib_toModel, modelDoubleTrace_apply (E := E) s
    (cometricLmodel (I := I) g x)]
  simp only [sum_apply, Tensor0SSpace.toModelL_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [toModel_slotExtend_two_apply_local (I := I) (M := M) g b s Phi x D
    (cometricLmodel (I := I) g x
      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis k)))
    ((Module.finBasis ℝ E) k) m]

end Connection
end Geometry
end DifferentialGeometry
