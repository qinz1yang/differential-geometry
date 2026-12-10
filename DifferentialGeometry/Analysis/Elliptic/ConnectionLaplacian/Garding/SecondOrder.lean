module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.FirstDerivativeBound
public import DifferentialGeometry.Analysis.Integration.L2.Pairing.CauchySchwarz

@[expose] public section

section SecondDerivativeBound


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Analysis.Integration.L2.Pairing
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [BoundarylessManifold I M] in
lemma covGrad_two_l2Inner_self_eq_neg_rawConnLap_three_inner
    (g : SmoothRiemannianMetric I M) (T₀ : Integration.L2.SmoothSections.SmoothCcTensor g 0 2) :
    tensorL2Inner (I := I) (M := M) g 0 (3 + 1)
        (covGrad (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 T₀)).toFun
        (covGrad (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 T₀)).toFun =
      - tensorL2Inner (I := I) (M := M) g 0 3
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 3
            (covGrad (I := I) (M := M) g 0 2 T₀)).toFun
          (covGrad (I := I) (M := M) g 0 2 T₀).toFun :=
  tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawConnLap_three (I := I) (M := M) g
    (covGrad (I := I) (M := M) g 0 2 T₀)
    (covGrad (I := I) (M := M) g 0 2 T₀)

omit [BoundarylessManifold I M] in
theorem secondCovGrad_l2NormSq_le_rawConnLap_three_mul_covGrad
    (g : SmoothRiemannianMetric I M) (T₀ : Integration.L2.SmoothSections.SmoothCcTensor g 0 2) :
    tensorL2Norm (I := I) (M := M) g 0 (3 + 1)
        (covGrad (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 T₀)).toFun ^ 2 ≤
      tensorL2Norm (I := I) (M := M) g 0 3
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 3
            (covGrad (I := I) (M := M) g 0 2 T₀)).toFun *
        tensorL2Norm (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 T₀).toFun := by
  let S : Integration.L2.SmoothSections.SmoothCcTensor g 0 3 := covGrad (I := I) (M := M) g 0 2 T₀
  have hgreen :
      ‖(covGrad (I := I) (M := M) g 0 3 S)‖ ^ 2 =
        -inner ℝ (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 3 S) S := by
    rw [Integration.L2.SmoothSections.SmoothCcTensor.norm_def, Integration.L2.SmoothSections.SmoothCcTensor.inner_def]
    rw [tensorL2Norm_sq_toFun (I := I) (M := M) g 0 (3 + 1)
      (covGrad (I := I) (M := M) g 0 3 S)]
    exact covGrad_two_l2Inner_self_eq_neg_rawConnLap_three_inner (I := I) (M := M) g T₀
  have h :=
    @DifferentialGeometry.Analysis.InnerProductSpace.norm_sq_le_norm_mul_norm_of_inner_eq_neg
      (Integration.L2.SmoothSections.SmoothCcTensor g 0 (3 + 1))
      (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.instSeminormedAddCommGroup)
      (Integration.L2.SmoothSections.SmoothCcTensor g 0 3)
      (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.instSeminormedAddCommGroup)
      (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.instInnerProductSpace)
      (covGrad (I := I) (M := M) g 0 3 S) S
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 3 S) hgreen
  rw [Integration.L2.SmoothSections.SmoothCcTensor.norm_def, Integration.L2.SmoothSections.SmoothCcTensor.norm_def,
    Integration.L2.SmoothSections.SmoothCcTensor.norm_def] at h
  exact h

omit [BoundarylessManifold I M] in
theorem covGrad_rawConnLap_l2Inner_covGrad_eq_neg_rawConnLap_normSq
    (g : SmoothRiemannianMetric I M) (T₀ : Integration.L2.SmoothSections.SmoothCcTensor g 0 2) :
    tensorL2Inner (I := I) (M := M) g 0 (2 + 1)
        (covGrad (I := I) (M := M) g 0 2
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T₀)).toFun
        (covGrad (I := I) (M := M) g 0 2 T₀).toFun =
      - tensorL2Norm (I := I) (M := M) g 0 2
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T₀).toFun ^ 2 := by
  let ΔT₀ : Integration.L2.SmoothSections.SmoothCcTensor g 0 2 := DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T₀
  exact (tensorL2Inner_symm (I := I) (M := M) g 0 (2 + 1)
    (covGrad (I := I) (M := M) g 0 2 ΔT₀).toFun
    (covGrad (I := I) (M := M) g 0 2 T₀).toFun).trans
    ((tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawConnLap_covariantTensor
      (I := I) (M := M) g 2 T₀ ΔT₀).trans
      (congrArg Neg.neg (tensorL2Norm_sq_toFun (I := I) (M := M) g 0 2 ΔT₀).symm))

end Elliptic
end Analysis
end DifferentialGeometry

end

end SecondDerivativeBound

section SecondOrder


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Analysis.Integration.L2.Pairing
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [BoundarylessManifold I M] in
theorem rawConnLap_three_l2Inner_covGrad_eq
    (g : SmoothRiemannianMetric I M) (T : Integration.L2.SmoothSections.SmoothCcTensor g 0 2)
    (Curv : Integration.L2.SmoothSections.SmoothCcTensor g 0 3)
    (hcomm :
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 3 (covGrad (I := I) (M := M) g 0 2 T) =
        covGrad (I := I) (M := M) g 0 2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T)
          + Curv) :
    tensorL2Inner (I := I) (M := M) g 0 3
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 3
          (covGrad (I := I) (M := M) g 0 2 T)).toFun
        (covGrad (I := I) (M := M) g 0 2 T).toFun =
      - tensorL2Norm (I := I) (M := M) g 0 2
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun ^ 2 +
        tensorL2Inner (I := I) (M := M) g 0 3 Curv.toFun
          (covGrad (I := I) (M := M) g 0 2 T).toFun := by
  classical
  let S : Integration.L2.SmoothSections.SmoothCcTensor g 0 3 := covGrad (I := I) (M := M) g 0 2 T
  let GΔ : Integration.L2.SmoothSections.SmoothCcTensor g 0 3 :=
    covGrad (I := I) (M := M) g 0 2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T)
  calc
    tensorL2Inner (I := I) (M := M) g 0 3
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 3 S).toFun S.toFun =
        tensorL2Inner (I := I) (M := M) g 0 3 (GΔ + Curv).toFun S.toFun :=
      congrArg (fun U : Integration.L2.SmoothSections.SmoothCcTensor g 0 3 =>
        tensorL2Inner (I := I) (M := M) g 0 3 U.toFun S.toFun) hcomm
    _ = tensorL2Inner (I := I) (M := M) g 0 3 GΔ.toFun S.toFun +
        tensorL2Inner (I := I) (M := M) g 0 3 Curv.toFun S.toFun := by
      rw [Integration.L2.SmoothSections.SmoothCcTensor.toFun_add]
      exact tensorL2Inner_add_left (I := I) (M := M) g 0 3 GΔ.toFun Curv.toFun S.toFun
        (Integration.L2.SmoothSections.SmoothCcTensor.integrable_inner_cross (I := I) (M := M) GΔ S)
        (Integration.L2.SmoothSections.SmoothCcTensor.integrable_inner_cross (I := I) (M := M) Curv S)
    _ = - tensorL2Norm (I := I) (M := M) g 0 2
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun ^ 2 +
        tensorL2Inner (I := I) (M := M) g 0 3 Curv.toFun S.toFun :=
      congrArg (fun x : ℝ => x + tensorL2Inner (I := I) (M := M) g 0 3 Curv.toFun S.toFun)
        (covGrad_rawConnLap_l2Inner_covGrad_eq_neg_rawConnLap_normSq (I := I) (M := M) g T)

private lemma second_order_garding_curvature_real
    {nHess nLap nGrad nCurv a b C : ℝ}
    (hgrad : 0 ≤ nGrad) (hgreen : nHess = -a)
    (hsplit : a = -nLap ^ 2 + b)
    (hcross : -b ≤ nCurv * nGrad) (hcurv : nCurv ≤ C * nGrad) :
    nHess ≤ nLap ^ 2 + C * nGrad ^ 2 := by
  have hmul : nCurv * nGrad ≤ C * nGrad * nGrad :=
    mul_le_mul_of_nonneg_right hcurv hgrad
  calc
    nHess = -(-nLap ^ 2 + b) := hgreen.trans (congrArg (fun x : ℝ => -x) hsplit)
    _ = nLap ^ 2 + -b := by rw [neg_add, neg_neg]
    _ ≤ nLap ^ 2 + nCurv * nGrad := add_le_add le_rfl hcross
    _ ≤ nLap ^ 2 + C * nGrad * nGrad := add_le_add le_rfl hmul
    _ = nLap ^ 2 + C * nGrad ^ 2 := by rw [mul_assoc, ← pow_two nGrad]

private lemma second_order_garding_real
    {C nGrad nLap nT nHess : ℝ}
    (hC : 0 ≤ C)
    (hstep : nHess ≤ nLap ^ 2 + C * nGrad ^ 2)
    (horder : nGrad ^ 2 ≤ nLap * nT) :
    nHess ≤ (1 + C / 2) * (nLap ^ 2 + nT ^ 2) := by
  have hyoung : nLap * nT ≤ (nLap ^ 2 + nT ^ 2) / 2 := by
    nlinarith [sq_nonneg (nLap - nT)]
  have hgrad : C * nGrad ^ 2 ≤ C * ((nLap ^ 2 + nT ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (horder.trans hyoung) hC
  nlinarith [sq_nonneg nT]

omit [BoundarylessManifold I M] in
theorem secondCovGrad_l2NormSq_le_rawConnLap_add_self
    (g : SmoothRiemannianMetric I M) (T : Integration.L2.SmoothSections.SmoothCcTensor g 0 2)
    (Curv : Integration.L2.SmoothSections.SmoothCcTensor g 0 3) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcomm :
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 3 (covGrad (I := I) (M := M) g 0 2 T) =
        covGrad (I := I) (M := M) g 0 2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T)
          + Curv)
    (hcurv :
      tensorL2Norm (I := I) (M := M) g 0 3 Curv.toFun ≤
        C₀ * tensorL2Norm (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 T).toFun) :
    tensorL2Norm (I := I) (M := M) g 0 (3 + 1)
        (covGrad (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 T)).toFun ^ 2 ≤
      (1 + C₀ / 2) *
        (tensorL2Norm (I := I) (M := M) g 0 2
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun ^ 2 +
          tensorL2Norm (I := I) (M := M) g 0 2 T.toFun ^ 2) := by
  classical
  let S : Integration.L2.SmoothSections.SmoothCcTensor g 0 3 := covGrad (I := I) (M := M) g 0 2 T
  let nGrad : ℝ := tensorL2Norm (I := I) (M := M) g 0 3 S.toFun
  let nLap : ℝ := tensorL2Norm (I := I) (M := M) g 0 2
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun
  let nT : ℝ := tensorL2Norm (I := I) (M := M) g 0 2 T.toFun
  let nCurv : ℝ := tensorL2Norm (I := I) (M := M) g 0 3 Curv.toFun
  have hnGrad_nn : 0 ≤ nGrad := tensorL2Norm_nonneg (I := I) (M := M) g 0 3 _
  have hgreen :
      tensorL2Norm (I := I) (M := M) g 0 (3 + 1)
          (covGrad (I := I) (M := M) g 0 3 S).toFun ^ 2 =
        - tensorL2Inner (I := I) (M := M) g 0 3
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 3 S).toFun S.toFun :=
    (tensorL2Norm_sq_toFun (I := I) (M := M) g 0 (3 + 1)
      (covGrad (I := I) (M := M) g 0 3 S)).trans
      (covGrad_two_l2Inner_self_eq_neg_rawConnLap_three_inner (I := I) (M := M) g T)
  have hsplit :
      tensorL2Inner (I := I) (M := M) g 0 3
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 3 S).toFun S.toFun =
        - nLap ^ 2 +
          tensorL2Inner (I := I) (M := M) g 0 3 Curv.toFun S.toFun :=
    rawConnLap_three_l2Inner_covGrad_eq (I := I) (M := M) g T Curv hcomm
  have hcs := abs_tensorL2Inner_le (I := I) (M := M) g 0 3 Curv.toFun S.toFun
    (Integration.L2.SmoothSections.SmoothCcTensor.memL2_toFun (I := I) (M := M) Curv)
    (Integration.L2.SmoothSections.SmoothCcTensor.memL2_toFun (I := I) (M := M) S)
    (Integration.L2.SmoothSections.SmoothCcTensor.integrable_inner_cross (I := I) (M := M) Curv S)
  have hcross_le :
      - tensorL2Inner (I := I) (M := M) g 0 3 Curv.toFun S.toFun ≤ nCurv * nGrad :=
    (neg_le_abs _).trans hcs
  have hcurv' : nCurv ≤ C₀ * nGrad := hcurv
  have hstep1 :
      tensorL2Norm (I := I) (M := M) g 0 (3 + 1)
          (covGrad (I := I) (M := M) g 0 3 S).toFun ^ 2 ≤
        nLap ^ 2 + C₀ * nGrad ^ 2 :=
    second_order_garding_curvature_real hnGrad_nn hgreen hsplit hcross_le hcurv'
  have horder1 : nGrad ^ 2 ≤ nLap * nT :=
    covGrad_l2NormSq_le_rawConnLap_mul_self (I := I) (M := M) g T
  exact second_order_garding_real hC₀ hstep1 horder1

end Elliptic
end Analysis
end DifferentialGeometry

end

end SecondOrder
