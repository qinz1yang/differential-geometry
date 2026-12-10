module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.SlotExtension

public section


noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem tensorCovDerivAt_slotExtend_eq (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : Integration.L2.SmoothSections.SmoothCcTensor g₀ r s) (x : M) (v : E) :
    DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ (r + 1) (s + 1)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ r s Φ) x v =
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (r + 1) I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (s + 1) I
        x from
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) r s x
          (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace r I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace s I x from
            DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ r s Φ x
              v)) := by
  rw [DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt_def (I := I) (M := M) g₀ (r + 1) (s + 1)
    (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ r s Φ)]
  rw [DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt_def (I := I) (M := M) g₀ r s Φ]
  change DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.tensorRSCovariantDerivative I M (r + 1) (s + 1)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g₀)
      (fun y => DifferentialGeometry.Geometry.Connection.tensorRSSlotExtend r s y (Φ.toSection y))
      x ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) =
    DifferentialGeometry.Geometry.Connection.tensorRSSlotExtend r s x
      (DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g₀)
        (fun y => Φ.toSection y) x ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v))
  exact DifferentialGeometry.Geometry.Connection.covariantDerivative_slotExtend
    (I := I) (M := M) (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g₀)
    r s (fun y => Φ.toSection y) (x := x)
    (v := (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)
    ((Φ.toSection.contMDiff.mdifferentiable (by norm_num)).mdifferentiableAt)
    ((DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtendFib_contMDiff (I := I) (M := M)
      g₀ r s Φ).mdifferentiableAt (by norm_num))

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem covGrad_slotExtend_eq_zero_of_covGrad_eq_zero (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : Integration.L2.SmoothSections.SmoothCcTensor g₀ r s)
    (hΦ : DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g₀ r s Φ = 0) :
    DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g₀ (r + 1) (s + 1)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ r s Φ) = 0 := by
  classical
  have hslotZero : ∀ (y : M),
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) r s y
          (0 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace r I y →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace s I y) =
        (0 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (r + 1) I y →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (s + 1) I
          y) := by
    intro y
    apply ContinuousLinearMap.ext
    intro D
    rw [DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtendFib_apply, ContinuousLinearMap.zero_comp,
      ContinuousLinearEquiv.map_zero, zero_apply]
  have hdir : ∀ (x : M) (v : E),
      DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ r s Φ x v = 0 := by
    intro x v
    apply ContinuousLinearMap.ext
    intro D
    apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective
    refine ContinuousMultilinearMap.ext (fun m => ?_)
    have heval := DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad_toSection_apply_eval
      (I := I) (M := M) g₀ r s Φ x D (Fin.cons v m)
    rw [hΦ, Integration.L2.SmoothSections.SmoothCcTensor.toSection_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
      zero_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_zero,
      zero_apply] at heval
    rw [Fin.cons_zero, show (Matrix.vecTail (Fin.cons v m)) = m from funext (fun j => by
      simp [Matrix.vecTail, Fin.cons_succ])] at heval
    beta_reduce
    rw [zero_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_zero,
      zero_apply]
    exact heval.symm
  apply Integration.L2.SmoothSections.SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  beta_reduce
  rw [Integration.L2.SmoothSections.SmoothCcTensor.toSection_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
    zero_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_zero,
    zero_apply,
    DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad_toSection_apply_eval
    (I := I) (M := M) g₀ (r + 1) (s + 1) (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend
      (I := I) (M := M) g₀ r s Φ)
    x D m, tensorCovDerivAt_slotExtend_eq (I := I) (M := M) g₀ r s Φ x (m 0), hdir x (m 0),
    hslotZero x, zero_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_zero,
    zero_apply]

end Spectral
end Analysis
end DifferentialGeometry
