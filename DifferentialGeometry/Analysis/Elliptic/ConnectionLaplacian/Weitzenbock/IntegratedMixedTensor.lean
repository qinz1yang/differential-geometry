module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.FirstDerivativeBound
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Mixed

@[expose] public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Analysis.Integration.L2.Pairing
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [CompactSpace M] [BoundarylessManifold I M] in
lemma covGrad_l2Inner_self_eq_neg_rawTensorConnLap_inner_rs
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : Integration.L2.SmoothSections.SmoothCcTensor g r s) :
    tensorL2Inner (I := I) (M := M) g r (s + 1 + 1)
        (covGrad (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s S)).toFun
        (covGrad (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s S)).toFun =
      - tensorL2Inner (I := I) (M := M) g r (s + 1)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r (s + 1)
            (covGrad (I := I) (M := M) g r s S)).toFun
          (covGrad (I := I) (M := M) g r s S).toFun :=
  tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawTensorConnLapSmooth_rs_of_intertwiner
    (I := I) (M := M) g r (s + 1)
    (loweringIntertwinerRS_holds (I := I) (M := M) g r (s + 1))
    (covGrad (I := I) (M := M) g r s S)
    (covGrad (I := I) (M := M) g r s S)

omit [CompactSpace M] [BoundarylessManifold I M] in
lemma covGrad_rawTensorConnLap_l2Inner_covGrad_eq_neg_normSq_rs
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : Integration.L2.SmoothSections.SmoothCcTensor g r s) :
    tensorL2Inner (I := I) (M := M) g r (s + 1)
        (covGrad (I := I) (M := M) g r s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S)).toFun
        (covGrad (I := I) (M := M) g r s S).toFun =
      - tensorL2Norm (I := I) (M := M) g r s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S).toFun ^ 2 := by
  set ΔS : Integration.L2.SmoothSections.SmoothCcTensor g r s := DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S with hΔS_def
  rw [tensorL2Inner_symm (I := I) (M := M) g r (s + 1)
    (covGrad (I := I) (M := M) g r s ΔS).toFun
    (covGrad (I := I) (M := M) g r s S).toFun]
  rw [tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawTensorConnLapSmooth_rs_of_intertwiner
    (I := I) (M := M) g r s
    (loweringIntertwinerRS_holds (I := I) (M := M) g r s) S ΔS]
  rw [hΔS_def]
  rw [tensorL2Norm_sq_toFun (I := I) (M := M) g r s
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S)]

omit [CompactSpace M] [BoundarylessManifold I M] in
lemma rawTensorConnLap_l2Inner_covGrad_split_rs
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : Integration.L2.SmoothSections.SmoothCcTensor g r s) :
    tensorL2Inner (I := I) (M := M) g r (s + 1)
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r (s + 1)
          (covGrad (I := I) (M := M) g r s S)).toFun
        (covGrad (I := I) (M := M) g r s S).toFun =
      - tensorL2Norm (I := I) (M := M) g r s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S).toFun ^ 2 +
        tensorL2Inner (I := I) (M := M) g r (s + 1)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r (s + 1)
              (covGrad (I := I) (M := M) g r s S) -
            covGrad (I := I) (M := M) g r s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S)).toFun
          (covGrad (I := I) (M := M) g r s S).toFun := by
  classical
  set GS : Integration.L2.SmoothSections.SmoothCcTensor g r (s + 1) := covGrad (I := I) (M := M) g r s S with hGS_def
  set ΔGS : Integration.L2.SmoothSections.SmoothCcTensor g r (s + 1) :=
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r (s + 1) GS with hΔGS_def
  set GΔ : Integration.L2.SmoothSections.SmoothCcTensor g r (s + 1) :=
    covGrad (I := I) (M := M) g r s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S) with hGΔ_def
  have hcomm : ΔGS = GΔ + (ΔGS - GΔ) := by abel
  nth_rewrite 1 [hcomm]
  rw [Integration.L2.SmoothSections.SmoothCcTensor.toFun_add]
  rw [tensorL2Inner_add_left (I := I) (M := M) g r (s + 1)
    GΔ.toFun (ΔGS - GΔ).toFun GS.toFun
    (Integration.L2.SmoothSections.SmoothCcTensor.integrable_inner_cross (I := I) (M := M) GΔ GS)
    (Integration.L2.SmoothSections.SmoothCcTensor.integrable_inner_cross (I := I) (M := M) (ΔGS - GΔ) GS)]
  rw [hGΔ_def, hGS_def]
  rw [covGrad_rawTensorConnLap_l2Inner_covGrad_eq_neg_normSq_rs (I := I) (M := M) g r s S]

omit [CompactSpace M] [BoundarylessManifold I M] in
theorem weitzenbock_integrated_covGrad_l2_normSq_rs
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : Integration.L2.SmoothSections.SmoothCcTensor g r s) :
    tensorL2Norm (I := I) (M := M) g r (s + 1 + 1)
        (covGrad (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s S)).toFun ^ 2 =
      tensorL2Norm (I := I) (M := M) g r s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S).toFun ^ 2 -
        tensorL2Inner (I := I) (M := M) g r (s + 1)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r (s + 1)
              (covGrad (I := I) (M := M) g r s S) -
            covGrad (I := I) (M := M) g r s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S)).toFun
          (covGrad (I := I) (M := M) g r s S).toFun := by
  rw [tensorL2Norm_sq_toFun (I := I) (M := M) g r (s + 1 + 1)
    (covGrad (I := I) (M := M) g r (s + 1)
      (covGrad (I := I) (M := M) g r s S))]
  rw [covGrad_l2Inner_self_eq_neg_rawTensorConnLap_inner_rs (I := I) (M := M) g r s S]
  rw [rawTensorConnLap_l2Inner_covGrad_split_rs (I := I) (M := M) g r s S]
  ring

end Elliptic
end Analysis
end DifferentialGeometry

end
