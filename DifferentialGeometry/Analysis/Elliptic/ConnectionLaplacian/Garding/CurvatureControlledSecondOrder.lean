module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.SecondOrder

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

private lemma second_order_garding_sobolev_curv_real
    {C nGrad nLap nT nHess : ℝ}
    (hC : 0 ≤ C)
    (hstep : nHess ^ 2 ≤ nLap ^ 2 + C * (nT + nGrad + nHess) * nGrad)
    (horder : nGrad ^ 2 ≤ nLap * nT) :
    nHess ^ 2 ≤
      (2 + 3 * C + 2 * C ^ 2) * (nLap ^ 2 + nT ^ 2) := by
  have hgrad_sq_le : nGrad ^ 2 ≤ (nLap ^ 2 + nT ^ 2) / 2 := by
    have hy : nLap * nT ≤ (nLap ^ 2 + nT ^ 2) / 2 := by
      nlinarith only [sq_nonneg (nLap - nT)]
    exact le_trans horder hy
  have hyoung_hess :
      C * nHess * nGrad ≤ nHess ^ 2 / 2 + C ^ 2 * nGrad ^ 2 / 2 := by
    nlinarith only [sq_nonneg (nHess - C * nGrad)]
  have hyoung_TG : nT * nGrad ≤ (nT ^ 2 + nGrad ^ 2) / 2 := by
    nlinarith only [sq_nonneg (nT - nGrad)]
  have hstep2 :
      nHess ^ 2 ≤ nLap ^ 2 + nHess ^ 2 / 2 +
        C * (nT * nGrad) + C * nGrad ^ 2 + C ^ 2 * nGrad ^ 2 / 2 := by
    have hexpand : C * (nT + nGrad + nHess) * nGrad =
        C * (nT * nGrad) + C * nGrad ^ 2 + C * nHess * nGrad := by ring
    rw [hexpand] at hstep
    linarith only [hstep, hyoung_hess]
  have hstep3 :
      nHess ^ 2 ≤ 2 * nLap ^ 2 + 2 * C * (nT * nGrad)
        + 2 * C * nGrad ^ 2 + C ^ 2 * nGrad ^ 2 := by
    linarith only [hstep2]
  have hTG_bound : nT * nGrad ≤ nLap ^ 2 / 4 + 3 * nT ^ 2 / 4 := by
    linarith only [hyoung_TG, hgrad_sq_le]
  have hgrad_term1 :
      2 * C * nGrad ^ 2 ≤ C * nLap ^ 2 + C * nT ^ 2 := by
    calc
      2 * C * nGrad ^ 2 ≤ 2 * C * ((nLap ^ 2 + nT ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hgrad_sq_le (mul_nonneg (by norm_num) hC)
      _ = C * nLap ^ 2 + C * nT ^ 2 := by ring
  have hgrad_term2 :
      C ^ 2 * nGrad ^ 2 ≤ C ^ 2 * nLap ^ 2 / 2 + C ^ 2 * nT ^ 2 / 2 := by
    calc
      C ^ 2 * nGrad ^ 2 ≤ C ^ 2 * ((nLap ^ 2 + nT ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hgrad_sq_le (sq_nonneg C)
      _ = C ^ 2 * nLap ^ 2 / 2 + C ^ 2 * nT ^ 2 / 2 := by ring
  have hTG_term :
      2 * C * (nT * nGrad) ≤ C * nLap ^ 2 / 2 + 3 * C * nT ^ 2 / 2 := by
    calc
      2 * C * (nT * nGrad) ≤ 2 * C * (nLap ^ 2 / 4 + 3 * nT ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hTG_bound (mul_nonneg (by norm_num) hC)
      _ = C * nLap ^ 2 / 2 + 3 * C * nT ^ 2 / 2 := by ring
  have hslack_lap :
      0 ≤ 3 * C * nLap ^ 2 / 2 + 3 * C ^ 2 * nLap ^ 2 / 2 := by
    positivity
  have hslack_T :
      0 ≤ C * nT ^ 2 / 2 + 3 * C ^ 2 * nT ^ 2 / 2 := by
    positivity
  ring_nf at hstep3 hgrad_term1 hgrad_term2 hTG_term hslack_lap hslack_T ⊢
  linarith only [hstep3, hgrad_term1, hgrad_term2, hTG_term, hslack_lap, hslack_T,
    sq_nonneg nT]

omit [BoundarylessManifold I M] in
theorem secondCovGrad_l2NormSq_le_rawConnLap_covariantTensor
    (g : SmoothRiemannianMetric I M) (T : Integration.L2.SmoothSections.SmoothCcTensor g 0 2)
    (Curv : Integration.L2.SmoothSections.SmoothCcTensor g 0 3) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcomm :
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 3 (covGrad (I := I) (M := M) g 0 2 T) =
        covGrad (I := I) (M := M) g 0 2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T)
          + Curv)
    (hcurv :
      tensorL2Norm (I := I) (M := M) g 0 3 Curv.toFun ≤
        C₀ * (tensorL2Norm (I := I) (M := M) g 0 2 T.toFun +
          tensorL2Norm (I := I) (M := M) g 0 3
            (covGrad (I := I) (M := M) g 0 2 T).toFun +
          tensorL2Norm (I := I) (M := M) g 0 (3 + 1)
            (covGrad (I := I) (M := M) g 0 3
              (covGrad (I := I) (M := M) g 0 2 T)).toFun)) :
    tensorL2Norm (I := I) (M := M) g 0 (3 + 1)
        (covGrad (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 T)).toFun ^ 2 ≤
      (2 + 3 * C₀ + 2 * C₀ ^ 2) *
        (tensorL2Norm (I := I) (M := M) g 0 2
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun ^ 2 +
          tensorL2Norm (I := I) (M := M) g 0 2 T.toFun ^ 2) := by
  classical
  set S : Integration.L2.SmoothSections.SmoothCcTensor g 0 3 := covGrad (I := I) (M := M) g 0 2 T with hS_def
  set nGrad : ℝ := tensorL2Norm (I := I) (M := M) g 0 3 S.toFun with hnGrad_def
  set nLap : ℝ := tensorL2Norm (I := I) (M := M) g 0 2
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun with hnLap_def
  set nT : ℝ := tensorL2Norm (I := I) (M := M) g 0 2 T.toFun with hnT_def
  set nCurv : ℝ := tensorL2Norm (I := I) (M := M) g 0 3 Curv.toFun with hnCurv_def
  set nHess : ℝ := tensorL2Norm (I := I) (M := M) g 0 (3 + 1)
    (covGrad (I := I) (M := M) g 0 3 S).toFun with hnHess_def
  have hnGrad_nn : 0 ≤ nGrad := tensorL2Norm_nonneg (I := I) (M := M) g 0 3 _
  have : 0 ≤ nLap := tensorL2Norm_nonneg (I := I) (M := M) g 0 2 _
  have : 0 ≤ nT := tensorL2Norm_nonneg (I := I) (M := M) g 0 2 _
  have : 0 ≤ nCurv := tensorL2Norm_nonneg (I := I) (M := M) g 0 3 _
  have : 0 ≤ nHess := tensorL2Norm_nonneg (I := I) (M := M) g 0 (3 + 1) _
  have hgreen :
      nHess ^ 2 =
        - tensorL2Inner (I := I) (M := M) g 0 3
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 3 S).toFun S.toFun := by
    rw [hnHess_def]
    rw [tensorL2Norm_sq_toFun (I := I) (M := M) g 0 (3 + 1)
      (covGrad (I := I) (M := M) g 0 3 S)]
    rw [hS_def]
    exact covGrad_two_l2Inner_self_eq_neg_rawConnLap_three_inner (I := I) (M := M) g T
  have hsplit :
      tensorL2Inner (I := I) (M := M) g 0 3
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 3 S).toFun S.toFun =
        - nLap ^ 2 +
          tensorL2Inner (I := I) (M := M) g 0 3 Curv.toFun S.toFun := by
    rw [hS_def, hnLap_def]
    exact rawConnLap_three_l2Inner_covGrad_eq (I := I) (M := M) g T Curv hcomm
  have hcombined :
      nHess ^ 2 =
        nLap ^ 2 - tensorL2Inner (I := I) (M := M) g 0 3 Curv.toFun S.toFun := by
    rw [hgreen, hsplit]; ring
  have hcs := abs_tensorL2Inner_le (I := I) (M := M) g 0 3 Curv.toFun S.toFun
    (Integration.L2.SmoothSections.SmoothCcTensor.memL2_toFun (I := I) (M := M) Curv)
    (Integration.L2.SmoothSections.SmoothCcTensor.memL2_toFun (I := I) (M := M) S)
    (Integration.L2.SmoothSections.SmoothCcTensor.integrable_inner_cross (I := I) (M := M) Curv S)
  have hcross_le :
      - tensorL2Inner (I := I) (M := M) g 0 3 Curv.toFun S.toFun ≤ nCurv * nGrad := by
    rw [hnCurv_def, hnGrad_def]
    exact le_trans (neg_le_abs _) hcs
  have hcurv' : nCurv ≤ C₀ * (nT + nGrad + nHess) := by
    rw [hnCurv_def, hnT_def, hnGrad_def, hnHess_def, hS_def]
    exact hcurv
  have hstep1 :
      nHess ^ 2 ≤ nLap ^ 2 + C₀ * (nT + nGrad + nHess) * nGrad := by
    rw [hcombined]
    have hprod : nCurv * nGrad ≤ C₀ * (nT + nGrad + nHess) * nGrad :=
      mul_le_mul_of_nonneg_right hcurv' hnGrad_nn
    simpa only [sub_eq_add_neg] using
      add_le_add (le_refl (nLap ^ 2)) (le_trans hcross_le hprod)
  have horder1 : nGrad ^ 2 ≤ nLap * nT := by
    rw [hnGrad_def, hS_def, hnLap_def, hnT_def]
    exact covGrad_l2NormSq_le_rawConnLap_mul_self (I := I) (M := M) g T
  exact second_order_garding_sobolev_curv_real hC₀ hstep1 horder1

end Elliptic
end Analysis
end DifferentialGeometry

end
