module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.FluxJetBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.IteratedCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Elliptic.LaplacianDifference

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

noncomputable def lapDiffCcLin
    (q h : SmoothRiemannianMetric I M) :
    SmoothCcTensor q 0 0 →ₗ[ℝ] SmoothCcTensor q 0 0 where
  toFun := scalarLapDiffCc (I := I) q h
  map_add' := scalarLapDiff_add (I := I) (M := M) q h
  map_smul' := scalarLapDiff_smul (I := I) (M := M) q h

noncomputable def lapDiffHs
    (q h : SmoothRiemannianMetric I M) (m : ℕ) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 ((m : ℝ) + 2) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 (m : ℝ) :=
  ((ccToHsLin (I := I) (M := M) q 0 (m : ℝ)).comp
      (lapDiffCcLin (I := I) (M := M) q h)).extendOfNorm
    (ccToHsLin (I := I) (M := M) q 0 ((m : ℝ) + 2))

theorem lapDiffHs_apply_ccTensorToHs
    (q h : SmoothRiemannianMetric I M) (m : ℕ)
    (U : SmoothCcTensor q 0 0) :
    lapDiffHs (I := I) (M := M) q h m
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) U) =
      TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ)
        (scalarLapDiffCc (I := I) q h U) := by
  classical
  let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0)
    (by norm_num : (m : ℝ) + ((1 : ℕ) : ℝ) ≤ (m : ℝ) + 2)
  let D₂ := iterCovGradHs (I := I) (M := M) q 0 2 m
  let D₁ := (iterCovGradHs (I := I) (M := M) q 0 1 m).comp J
  let R :=
    (appHs q 2 0 m (scalarTraceCoeff (I := I) q h)).comp D₂ -
      (appHs q 1 0 m (connTraceCoeff (I := I) q h)).comp D₁
  have hstruct (W : SmoothCcTensor q 0 0) :
      R (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) W) =
        TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ)
          (scalarLapDiffCc (I := I) q h W) := by
    have hD₂ :
        iterCovGradHs (I := I) (M := M) q 0 2 m
            (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) W) =
          TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 2 (m : ℝ)
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 2 W) := by
      exact iterCovGradHs_apply_ccTensorToHs (I := I) (M := M) q 0 2 m W
    have hJ :
        J (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) W) =
          TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0
            ((m : ℝ) + ((1 : ℕ) : ℝ)) W := by
      apply Tensor.SobolevScale.TensorHs.ext
      funext i
      simp only [J, Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, TensorHilbert.CovariantJet.ccTensorToHs_coeff]
    have hD₁ :
        iterCovGradHs (I := I) (M := M) q 0 1 m
            (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0
              ((m : ℝ) + ((1 : ℕ) : ℝ)) W) =
          TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 1 (m : ℝ)
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 1 W) := by
      exact iterCovGradHs_apply_ccTensorToHs (I := I) (M := M) q 0 1 m W
    let X := DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) q 2 0 (scalarTraceCoeff (I := I) q h)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 2 W)
    let Y := DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) q 1 0 (connTraceCoeff (I := I) q h)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 1 W)
    have hsub :
        TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) (X - Y) =
          TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) X -
            TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) Y := by
      simpa only [ccToHsLin_apply] using
        map_sub (ccToHsLin (I := I) (M := M) q 0 (m : ℝ)) X Y
    simp only [R, D₂, D₁, J, sub_apply,
      ContinuousLinearMap.comp_apply, hD₂, hJ, hD₁, appHs_apply_ccTensorToHs]
    rw [← hsub]
    rfl
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) q 0 ((m : ℝ) + 2)) :=
    ccToHsLin_dense (I := I) (M := M) q 0 (by positivity)
  change
    (((ccToHsLin (I := I) (M := M) q 0 (m : ℝ)).comp
        (lapDiffCcLin (I := I) (M := M) q h)).extendOfNorm
      (ccToHsLin (I := I) (M := M) q 0 ((m : ℝ) + 2)))
        ((ccToHsLin (I := I) (M := M) q 0 ((m : ℝ) + 2)) U) = _
  apply LinearMap.extendOfNorm_eq hdense
  refine ⟨‖R‖, ?_⟩
  intro W
  change
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ)
        (scalarLapDiffCc (I := I) q h W)‖ ≤
      ‖R‖ * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) W‖
  rw [← hstruct W]
  exact R.le_opNorm _

theorem lapHs_eq
    (q h : SmoothRiemannianMetric I M) (m : ℕ) :
    lapDiffHs (I := I) (M := M) q h m =
      (appHs q 2 0 m (scalarTraceCoeff (I := I) q h)).comp
          (iterCovGradHs (I := I) (M := M) q 0 2 m) -
        (appHs q 1 0 m (connTraceCoeff (I := I) q h)).comp
          ((iterCovGradHs (I := I) (M := M) q 0 1 m).comp
            (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
              (g := q) (r := 0) (s := 0)
              (by norm_num : (m : ℝ) + ((1 : ℕ) : ℝ) ≤ (m : ℝ) + 2))) := by
  classical
  let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0)
    (by norm_num : (m : ℝ) + ((1 : ℕ) : ℝ) ≤ (m : ℝ) + 2)
  let D₂ := iterCovGradHs (I := I) (M := M) q 0 2 m
  let D₁ := (iterCovGradHs (I := I) (M := M) q 0 1 m).comp J
  let L := lapDiffHs (I := I) (M := M) q h m
  let R :=
    (appHs q 2 0 m (scalarTraceCoeff (I := I) q h)).comp D₂ -
      (appHs q 1 0 m (connTraceCoeff (I := I) q h)).comp D₁
  change L = R
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) q 0 ((m : ℝ) + 2)) :=
    ccToHsLin_dense (I := I) (M := M) q 0 (by positivity)
  apply ContinuousLinearMap.ext
  intro v
  refine congr_fun (hdense.equalizer L.continuous R.continuous ?_) v
  funext U
  change
    lapDiffHs (I := I) (M := M) q h m
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) U) =
      R (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) U)
  rw [lapDiffHs_apply_ccTensorToHs (I := I) (M := M)]
  have hD₂ :
      iterCovGradHs (I := I) (M := M) q 0 2 m
          (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) U) =
        TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 2 (m : ℝ)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 2 U) := by
    exact iterCovGradHs_apply_ccTensorToHs (I := I) (M := M) q 0 2 m U
  have hJ :
      J (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) U) =
        TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0
          ((m : ℝ) + ((1 : ℕ) : ℝ)) U := by
    apply Tensor.SobolevScale.TensorHs.ext
    funext i
    simp only [J, Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, TensorHilbert.CovariantJet.ccTensorToHs_coeff]
  have hD₁ :
      iterCovGradHs (I := I) (M := M) q 0 1 m
          (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0
            ((m : ℝ) + ((1 : ℕ) : ℝ)) U) =
        TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 1 (m : ℝ)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 1 U) := by
    exact iterCovGradHs_apply_ccTensorToHs (I := I) (M := M) q 0 1 m U
  let X := DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) q 2 0 (scalarTraceCoeff (I := I) q h)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 2 U)
  let Y := DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) q 1 0 (connTraceCoeff (I := I) q h)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 1 U)
  have hsub :
      TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) (X - Y) =
        TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) X -
          TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) Y := by
    simpa only [ccToHsLin_apply] using
      map_sub (ccToHsLin (I := I) (M := M) q 0 (m : ℝ)) X Y
  simp only [R, sub_apply, ContinuousLinearMap.comp_apply,
    D₂, D₁, hD₂, hJ, hD₁, appHs_apply_ccTensorToHs]
  rw [← hsub]
  rfl

end DifferentialGeometry.Analysis.Elliptic.LaplacianDifference

namespace DifferentialGeometry.Analysis.Elliptic

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem tendsto_norm_laplacianDifference_zero
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) (m : ℕ) :
    Tendsto
      (fun t : ℝ => ‖LaplacianDifference.lapDiffHs (I := I) (M := M) (g_fam (T : ℝ))
        (g_fam t) m‖)
      (𝓝 (T : ℝ)) (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  classical
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  change ∀ᶠ t in 𝓝 (T : ℝ),
    ‖LaplacianDifference.lapDiffHs (I := I) (M := M) q (g_fam t) m‖ < ε
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    app_hs_const (I := I) (M := M) q 2 0 m
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    app_hs_const (I := I) (M := M) q 1 0 m
  obtain ⟨g_fam₂, hG₂_nn, hG₂⟩ := ccGrad_le (I := I) (M := M) q 0 2 m
  obtain ⟨g_fam₁, hG₁_nn, hG₁⟩ := ccGrad_le (I := I) (M := M) q 0 1 m
  let K : ℝ := C₂ * g_fam₂ + C₁ * g_fam₁
  let R : ℝ := Real.sqrt (((m + 1 : ℕ) : ℝ))
  have hK_nn : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨η, hη, hsmall⟩ := exists_pos_mul_lt hε (K * R)
  let δ : ℝ := η ^ 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  have h₂ := scalarTrace_small (I := I) (M := M) g_fam hG T m hδ
  have h₁ := connTrace_small (I := I) (M := M) g_fam hG T m hδ
  filter_upwards [h₂, h₁] with t ht₂ ht₁
  let B : ℕ → ℝ := fun _ => δ
  have hB_nn : ∀ i, i ≤ m → 0 ≤ B i := by
    intro i hi
    simpa only [B] using hδ.le
  have hBsum :
      (∑ i ∈ Finset.range (m + 1), B i) =
        (((m + 1 : ℕ) : ℝ) * δ) := by
    simp only [B, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsqrt :
      Real.sqrt (∑ i ∈ Finset.range (m + 1), B i) = R * η := by
    have hm1_nn : 0 ≤ (((m + 1 : ℕ) : ℝ)) := by positivity
    rw [hBsum]
    dsimp only [δ]
    rw [Real.sqrt_mul hm1_nn, Real.sqrt_sq hη.le]
  have hcoef₂ : ∀ i, i ≤ m → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q 2 (0 + i) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 2 0 i
          (scalarTraceCoeff (I := I) q (g_fam t))).toSection x) ≤ B i := by
    intro i hi x
    simpa only [q, B, Nat.zero_add] using le_of_lt (ht₂ i hi x)
  have hcoef₁ : ∀ i, i ≤ m → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q 1 (0 + i) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 1 0 i
          (connTraceCoeff (I := I) q (g_fam t))).toSection x) ≤ B i := by
    intro i hi x
    simpa only [q, B, Nat.zero_add] using le_of_lt (ht₁ i hi x)
  have happ₂ := hC₂ (scalarTraceCoeff (I := I) q (g_fam t)) B hB_nn hcoef₂
  have happ₁ := hC₁ (connTraceCoeff (I := I) q (g_fam t)) B hB_nn hcoef₁
  have hcore : ∀ U : SmoothCcTensor q 0 0,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ)
          (scalarLapDiffCc (I := I) q (g_fam t) U)‖ ≤
        ((K * R) * η) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0
            ((m + 2 : ℕ) : ℝ) U‖ := by
    intro U
    let X : SmoothCcTensor q 0 0 :=
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) q 2 0
        (scalarTraceCoeff (I := I) q (g_fam t))
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 2 U)
    let Y : SmoothCcTensor q 0 0 :=
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) q 1 0
        (connTraceCoeff (I := I) q (g_fam t))
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 1 U)
    let Hhi : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0
      ((m + 2 : ℕ) : ℝ) U‖
    have hmono :
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0
          ((m + 1 : ℕ) : ℝ) U‖ ≤ Hhi := by
      have hm : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show m + 1 ≤ m + 2 by omega)
      simpa only [Hhi] using TensorHilbert.CovariantJet.ccToHs_norm_mono (I := I) (M := M) q 0 hm U
    have hgrad₁ :
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 1 (m : ℝ)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 1 U)‖ ≤ g_fam₁ * Hhi := by
      exact (hG₁ U).trans (mul_le_mul_of_nonneg_left hmono hG₁_nn)
    have hX :
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) X‖ ≤
          (C₂ * g_fam₂) * (R * η) * Hhi := by
      calc
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) X‖ ≤
            C₂ * Real.sqrt (∑ i ∈ Finset.range (m + 1), B i) *
              ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 2 (m : ℝ)
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 2 U)‖ := by
                  simpa only [X] using
                    happ₂ (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 2 U)
        _ = C₂ * (R * η) *
              ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 2 (m : ℝ)
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 2 U)‖ := by rw [hsqrt]
        _ ≤ C₂ * (R * η) * (g_fam₂ * Hhi) :=
          mul_le_mul_of_nonneg_left (by simpa only [Hhi] using hG₂ U)
            (mul_nonneg hC₂_nn (mul_nonneg hR_nn (le_of_lt hη)))
        _ = (C₂ * g_fam₂) * (R * η) * Hhi := by ring
    have hY :
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) Y‖ ≤
          (C₁ * g_fam₁) * (R * η) * Hhi := by
      calc
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) Y‖ ≤
            C₁ * Real.sqrt (∑ i ∈ Finset.range (m + 1), B i) *
              ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 1 (m : ℝ)
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 1 U)‖ := by
                  simpa only [Y] using
                    happ₁ (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 1 U)
        _ = C₁ * (R * η) *
              ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 1 (m : ℝ)
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 1 U)‖ := by rw [hsqrt]
        _ ≤ C₁ * (R * η) * (g_fam₁ * Hhi) :=
          mul_le_mul_of_nonneg_left hgrad₁
            (mul_nonneg hC₁_nn (mul_nonneg hR_nn (le_of_lt hη)))
        _ = (C₁ * g_fam₁) * (R * η) * Hhi := by ring
    have hsub :
        TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) (X - Y) =
          TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) X -
            TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) Y := by
      simpa only [ccToHsLin_apply] using
        map_sub (ccToHsLin (I := I) (M := M) q 0 (m : ℝ)) X Y
    rw [show scalarLapDiffCc (I := I) q (g_fam t) U = X - Y by rfl,
      hsub]
    calc
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) X -
          TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) Y‖ ≤
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) X‖ +
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ) Y‖ :=
        norm_sub_le _ _
      _ ≤ (C₂ * g_fam₂) * (R * η) * Hhi +
          (C₁ * g_fam₁) * (R * η) * Hhi := add_le_add hX hY
      _ = ((K * R) * η) * Hhi := by
        dsimp only [K]
        ring
      _ = ((K * R) * η) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0
            ((m + 2 : ℕ) : ℝ) U‖ := by rfl
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) q 0 ((m : ℝ) + 2)) :=
    ccToHsLin_dense (I := I) (M := M) q 0 (by positivity)
  have hop : ‖LaplacianDifference.lapDiffHs (I := I) (M := M) q (g_fam t) m‖ ≤
      (K * R) * η := by
    unfold LaplacianDifference.lapDiffHs
    apply LinearMap.opNorm_extendOfNorm_le hdense
      (mul_nonneg (mul_nonneg hK_nn hR_nn) (le_of_lt hη))
    intro U
    change
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (m : ℝ)
          (scalarLapDiffCc (I := I) q (g_fam t) U)‖ ≤
        (K * R) * η *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) U‖
    rw [show ((m : ℝ) + 2) = ((m + 2 : ℕ) : ℝ) by norm_num]
    exact hcore U
  exact lt_of_le_of_lt hop hsmall


theorem exists_bound_norm_lapDiffHs_on_Icc
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) {tau : ℝ}
    (hreg : ∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) tau,
        ‖LaplacianDifference.lapDiffHs (I := I) (M := M) (g_fam (T : ℝ))
          (g_fam ((T : ℝ) - s)) m‖ ≤ C := by
  classical
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let K : Set ℝ := Set.Icc (0 : ℝ) tau
  let Φ₂ : ℝ → SmoothCcTensor q 2 0 := fun s =>
    scalarTraceCoeff (I := I) q (g_fam ((T : ℝ) - s))
  let Φ₁ : ℝ → SmoothCcTensor q 1 0 := fun s =>
    connTraceCoeff (I := I) q (g_fam ((T : ℝ) - s))
  have hback : K ⊆ {s : ℝ | (T : ℝ) - s ∈ D.regular} := by
    intro s hs
    exact hreg s (by simpa only [K] using hs)
  obtain ⟨B₂, hB₂, hΦ₂⟩ :=
    joint_jet_bdd (I := I) (M := M) q 2 0 Φ₂
      (S := K) (K := K) isCompact_Icc Set.Subset.rfl
      (by
        simpa only [Φ₂, K] using
          scalarTrace_rev_on (I := I) (M := M) g_fam hG q (T : ℝ) hback)
  obtain ⟨B₁, hB₁, hΦ₁⟩ :=
    joint_jet_bdd (I := I) (M := M) q 1 0 Φ₁
      (S := K) (K := K) isCompact_Icc Set.Subset.rfl
      (by
        simpa only [Φ₁, K] using
          connTrace_rev_on (I := I) (M := M) g_fam hG q (T : ℝ) hback)
  intro m
  obtain ⟨A₂, hA₂, hApp₂⟩ := appHs_uniform (I := I) (M := M) q 2 0 m
  obtain ⟨A₁, hA₁, hApp₁⟩ := appHs_uniform (I := I) (M := M) q 1 0 m
  let C₂ : ℝ := A₂ * Real.sqrt (∑ i ∈ Finset.range (m + 1), B₂ i)
  let C₁ : ℝ := A₁ * Real.sqrt (∑ i ∈ Finset.range (m + 1), B₁ i)
  let D₂ := iterCovGradHs (I := I) (M := M) q 0 2 m
  let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0)
    (by norm_num : (m : ℝ) + ((1 : ℕ) : ℝ) ≤ (m : ℝ) + 2)
  let D₁ := (iterCovGradHs (I := I) (M := M) q 0 1 m).comp J
  let C : ℝ := C₂ * ‖D₂‖ + C₁ * ‖D₁‖
  have hC₂ : 0 ≤ C₂ := mul_nonneg hA₂ (Real.sqrt_nonneg _)
  have hC₁ : 0 ≤ C₁ := mul_nonneg hA₁ (Real.sqrt_nonneg _)
  have hC : 0 ≤ C := by
    exact add_nonneg (mul_nonneg hC₂ (norm_nonneg D₂))
      (mul_nonneg hC₁ (norm_nonneg D₁))
  refine ⟨C, hC, ?_⟩
  intro s hs
  have hsK : s ∈ K := by simpa only [K] using hs
  have h₂ : ‖appHs q 2 0 m (Φ₂ s)‖ ≤ C₂ := by
    simpa only [C₂] using hApp₂ (Φ₂ s) B₂
      (fun i _hi => hB₂ i) (fun i _hi x => hΦ₂ i s hsK x)
  have h₁ : ‖appHs q 1 0 m (Φ₁ s)‖ ≤ C₁ := by
    simpa only [C₁] using hApp₁ (Φ₁ s) B₁
      (fun i _hi => hB₁ i) (fun i _hi x => hΦ₁ i s hsK x)
  rw [LaplacianDifference.lapHs_eq (I := I) (M := M)]
  calc
    ‖(appHs q 2 0 m (scalarTraceCoeff (I := I) q
          (g_fam ((T : ℝ) - s)))).comp D₂ -
        (appHs q 1 0 m (connTraceCoeff (I := I) q
          (g_fam ((T : ℝ) - s)))).comp D₁‖ ≤
        ‖(appHs q 2 0 m (Φ₂ s)).comp D₂‖ +
          ‖(appHs q 1 0 m (Φ₁ s)).comp D₁‖ := by
            simpa only [Φ₂, Φ₁] using norm_sub_le
              ((appHs q 2 0 m (Φ₂ s)).comp D₂)
              ((appHs q 1 0 m (Φ₁ s)).comp D₁)
    _ ≤ (C₂ * ‖D₂‖) + (C₁ * ‖D₁‖) := by
      apply add_le_add
      · exact ((appHs q 2 0 m (Φ₂ s)).opNorm_comp_le D₂).trans
          (mul_le_mul_of_nonneg_right h₂ (norm_nonneg D₂))
      · exact ((appHs q 1 0 m (Φ₁ s)).opNorm_comp_le D₁).trans
          (mul_le_mul_of_nonneg_right h₁ (norm_nonneg D₁))
    _ = C := rfl

end DifferentialGeometry.Analysis.Elliptic

end
