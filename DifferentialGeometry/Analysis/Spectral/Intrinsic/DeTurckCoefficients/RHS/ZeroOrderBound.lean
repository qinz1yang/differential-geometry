module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.PathIntegral
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.FirstOrderBounds

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation
    DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Sobolev

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

set_option backward.isDefEq.respectTransparency true in
theorem ricciDeTurckRemainderZeroOrderCoefficient_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ₀)
        (R : ℝ), 0 ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T‖ ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T'‖ ≤ R →
        ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
          (∑ i ∈ Finset.range 2,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg
                T T' hδ hδ' s)‖ ^ 2) ≤ (B R) ^ 2 := by
  classical
  obtain ⟨Cpath, hCpath, hpath⟩ := Parabolic.RicciLinearization.convex_h3_jet (I := I) (M := M) g₀
  obtain ⟨Bdlb, _hBdlb, hdlb⟩ :=
    Parabolic.RicciLinearization.exists_deTurckLieCovariantDerivativeInsertion_backgroundDifference_covariantJetNormSq_one_bound (I := I) (M := M) hDim g₀ g_bg hδ₀_lt
  obtain ⟨Bins, _hBins, hins⟩ :=
    insert_h1 (I := I) (M := M) hDim g₀ g_bg hδ₀_lt
  obtain ⟨Bvb, _hBvb, hvb⟩ := Parabolic.RicciLinearization.lieCorrectionZeroVectorBundle_h1_bound (I := I) (M := M) hDim g₀ hδ₀_lt
  obtain ⟨Bam, _hBam, ham⟩ := Parabolic.RicciLinearization.lieCorrectionZeroMixedConnection_h1_bound (I := I) (M := M) hDim g₀ g_bg hδ₀_lt
  obtain ⟨Briem, _hBriem, hriem⟩ := Parabolic.RicciLinearization.lieCorrectionZeroRiemann_h1_bound (I := I) (M := M) hDim g₀ hδ₀_lt
  obtain ⟨Caux, BRic, BDla, _hCaux, _hBRic, _hBDla, haux⟩ :=
    Parabolic.RicciLinearization.exists_rhs_zero_coefficient_sobolev_one_bound (I := I) (M := M) hDim g₀ g_bg hδ₀_nonneg hδ₀_lt
  let L : ℝ → ℝ := fun R => Real.sqrt (5 *
    ((Bdlb (Cpath * R)) ^ 2 + (Bins (Cpath * R)) ^ 2 +
      (Bvb (Cpath * R) (Cpath * R)) ^ 2 +
      (Bam (Cpath * R) (Cpath * R)) ^ 2 + (Briem (Cpath * R)) ^ 2))
  let B : ℝ → ℝ := fun R => Real.sqrt (4 *
    (4 * (BRic (Caux * R)) ^ 2 + (BDla (Caux * R)) ^ 2 + (L R) ^ 2))
  refine ⟨B, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro T T' hδ hδ' R hR hT hT' s hs
  let P : SmoothCcTensor g₀ 0 2 := convexPerturbation (I := I) g₀ T T' s
  let g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s
  have hA : 0 ≤ Cpath * R := mul_nonneg hCpath hR
  have hP3 : (∑ j ∈ Finset.range 4,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ (Cpath * R) ^ 2 := by
    simpa only [P] using hpath T T' R hR hT hT' s hs
  have hP2 : (∑ j ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ (Cpath * R) ^ 2 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega))
      (fun j _ _ => sq_nonneg _)).trans hP3
  have hPbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ P) δ₀ := by
    have h := convexPerturbation_gFibreOpBound
      (I := I) (M := M) g₀ T T' hδ hδ' hs.1 hs.2
    have hscalar : (1 - s) * δ₀ + s * δ₀ = δ₀ := by ring
    rw [hscalar] at h
    simpa only [P] using h
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w +
        ccTensorBilinSymm (I := I) g₀ P y v w := by
    intro y v w
    simpa only [g₁, P] using metricPerturbationPath_inner_of_mem
      (I := I) g₀ T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ₀_lt hδ₀_lt hs) y v w
  have hD := hdlb g₁ P htie le_rfl hδ₀_nonneg hPbound
    (Cpath * R) hA hP3
  have hI := hins g₁ P htie le_rfl hδ₀_nonneg hPbound
    (Cpath * R) hA hP2
  have hV := hvb g₁ P htie le_rfl hδ₀_nonneg hPbound
    (Cpath * R) (Cpath * R) hA hA hP2 hP3
  have hAm := ham g₁ P htie le_rfl hδ₀_nonneg hPbound
    (Cpath * R) (Cpath * R) hA hA hP2 hP3
  have hRm := hriem g₁ P htie le_rfl hδ₀_nonneg hPbound
    (Cpath * R) hA hP3
  have htail : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg +
          lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2) ≤
      (L R) ^ 2 := by
    simpa only [L] using Parabolic.RicciLinearization.deTurckLieLowerOrderTail_h1_bound_of_component_bounds (I := I) (M := M) g₀ g₁ g_bg
      (Bdlb (Cpath * R)) (Bins (Cpath * R))
      (Bvb (Cpath * R) (Cpath * R)) (Bam (Cpath * R) (Cpath * R))
      (Briem (Cpath * R)) hD hI hV hAm hRm
  have hout := haux T T' hδ hδ' R hR hT hT' s hs (L R) (by
    simpa only [g₁] using htail)
  simpa only [B] using hout

theorem ricciDeTurckRemainderZeroOrderPathIntegral_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ₀)
        (R : ℝ), 0 ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T‖ ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T'‖ ≤ R →
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
              hδ₀_lt hδ hδ₀_lt hδ')‖ ^ 2) ≤ (B R) ^ 2 := by
  obtain ⟨B, hB, hcoeff⟩ :=
    ricciDeTurckRemainderZeroOrderCoefficient_h1_bound (I := I) (M := M) hDim g₀ g_bg hδ₀_nonneg hδ₀_lt
  refine ⟨B, hB, ?_⟩
  intro T T' hδ hδ' R hR hT hT'
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ₀) (δ' := δ₀) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ₀_lt hδ₀_lt
  have hpath := Tensor.CovGrad.Parametric.path_jetL2_le (I := I) (M := M) g₀ 2 2 1
    (fun s => ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)
    (metricPerturbationPathDomain (δ := δ₀) (δ' := δ₀)) metricPerturbationPathDomain_isOpen hSI
    (ricciDeTurckRemainderZeroOrderCoefficient_path_joint (I := I) (M := M) g₀ g_bg T T' hδ hδ')
    (hcoeff T T' hδ hδ' R hR hT hT')
  simpa only [ricciDeTurckRemainderZeroOrderPathIntegral] using hpath

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS

end
