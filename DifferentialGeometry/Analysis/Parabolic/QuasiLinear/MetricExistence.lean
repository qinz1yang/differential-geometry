import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.QuasilinearMetricShortTimeExistence
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Existence.Quasilinear
import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Regularity.Solution
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.Regularity.JointChart

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.RicciFlow

namespace DifferentialGeometry

open Bundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M]

theorem Analysis.Parabolic.QuasiLinear.quasilinear_metric_short_time_existence_of_nemytskii
    (F : SmoothRiemannianMetric I M → (∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_eq : a = 4 * Module.finrank ℝ E + 10)
    (Nfun : TensorHs (I := I) (M := M) g₀ 0 2 ((a:ℝ)+2) → TensorHs (I := I) (M := M) g₀ 0 2 (a:ℝ))
    (Nsec : ∀ (S : SmoothCcTensor g₀ 0 2) {δ : ℝ} (_hδ_lt : δ < 1)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ S) δ),
          SmoothCcTensor g₀ 0 2)
    {L : ℝ≥0} (hLipN : LipschitzWith L Nfun)
    (C₁ C₂ : ℝ≥0)
    (H2 : ∀ (u u' : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)),
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) * max ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                          (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) u‖
                       ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                          (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) u'‖
          * ‖u - u'‖ +
        (C₂ : ℝ) * ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                      (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u - u')‖)
    (hRepr : ∀ (S : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ S) δ)
          (x : M) (v w : TangentSpace I x),
      ccTensorBilinSymm (I := I) g₀ (Nsec S hδ_lt hδ + rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v
        w
        = F (tensorSectionRealizeMetric (I := I) g₀ S hδ_lt hδ) x v w)
    (hForce : ∀ {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
        (hTT₀ : T ≤ (nemytskiiExistenceTime C₁ C₂
          ‖Nfun (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖))
        (u : MaximalRegularitySolutionSpace (I := I) (M := M) (a : ℝ) T)
        (gforce : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
        (hduh : u = maximalRegularityDuhamelMap (I := I) (M := M) (a : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) gforce)
        (hforce : gforce =ᵐ[timeMeasure T]
          (fun t => Nfun (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) gforce t)))
        (hgforce : ‖gforce‖ ≤ 1 / (16 * ((C₁ : ℝ) + 1)))
        (htrace : timeH1.trace0 _ T u = 0),
      ∃ (d₂F : ℝ), 0 < d₂F ∧ d₂F ≤ T ∧
        ∃ (f : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ → ℝ),
          (∀ i, ContDiff ℝ ∞ (f i)) ∧
          (∀ (j : ℕ) (τ : ℝ), 0 ≤ τ →
            ∃ B : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ, Summable B ∧
              ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) d₂F,
                tensorSobolevWeight (I := I) (M := M) i τ *
                    (iteratedDeriv j (f i) t) ^ 2 ≤ B i) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) d₂F, ∀ i,
            tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                (tensorHsToL2 (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                  (Nat.cast_nonneg a) (timeH1.toFun u t)) i =
              perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i) (f i) t) ∧
          ∃ (R₀ : ℝ), 0 < R₀ ∧
            (∃ d₂ : ℝ, 0 < d₂ ∧ d₂ ≤ T ∧
              ∀ t ∈ Set.Icc (0 : ℝ) d₂, ∀ S : SmoothCcTensor g₀ 0 2,
                SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2) S =
                  tensorHsToL2 (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                    (Nat.cast_nonneg a) (timeH1.toFun u t) →
                  ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) S‖ ≤ R₀) ∧
            (∀ {T₁ : ℝ} (_hT₁_pos : 0 < T₁) (_hT₁_le : T₁ ≤ T)
                (_hT₁_le_d2F : T₁ ≤ d₂F)
                (Ffam : ℝ → SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
                (hδ : ∀ t : ℝ, metricCauchySchwarzBound (I := I) (M := M) g₀
                  (ccTensorBilinSymm (I := I) g₀ (Ffam t)) δ)
                (_h_pin : ∀ t ∈ Set.Icc (0 : ℝ) T₁,
                  SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2) (Ffam t) =
                    tensorHsToL2 (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                      (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                      (Nat.cast_nonneg a) (timeH1.toFun u t))
                (_hball : ∀ t ∈ Set.Ico (0 : ℝ) T₁,
                  ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) (Ffam t)‖ ≤ R₀),
              ∀ t ∈ Set.Ico (0 : ℝ) T₁, ∀ i,
                f i t = tensorL2Coeff (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                    (SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2)
                      (Nsec (Ffam t) hδ_lt (hδ t))) i)) :
    ∃ T : ℝ, ∃ g_DT : ℝ → SmoothRiemannianMetric I M,
      IsQuasilinearMetricParabolicSolution (I := I) F g₀ T g_DT ∧ JointChartGramSmooth (I := I) T
        g_DT := by
  classical
  let D := ‖Nfun (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖
  let T := nemytskiiExistenceTime C₁ C₂ D
  have hT_pos : 0 < T := nemytskiiExistenceTime_pos C₁ C₂ (norm_nonneg _)
  have hT_le₀ : T ≤ nemytskiiExistenceTime C₁ C₂ D := le_rfl
  have hT_le1 : T ≤ 1 := nemytskiiExistenceTime_le_one C₁ C₂ D
  obtain ⟨u, gforce, hduh, hforce, htrace, hderiv, hgforce⟩ :=
    quasilinear_strong_existence_of_time_le_mixed_lipschitz_bound (I := I) (M := M)
      g₀ a Nfun hLipN C₁ C₂ D (norm_nonneg _) le_rfl H2 hT_pos hT_le₀
  have hForce2 :
      ∃ (d₂F : ℝ), 0 < d₂F ∧ d₂F ≤ T ∧
        ∃ (f : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ → ℝ),
          (∀ i, ContDiff ℝ ∞ (f i)) ∧
          (∀ (j : ℕ) (τ : ℝ), 0 ≤ τ →
            ∃ B : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ, Summable B ∧
              ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) d₂F,
                tensorSobolevWeight (I := I) (M := M) i τ *
                    (iteratedDeriv j (f i) t) ^ 2 ≤ B i) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) d₂F, ∀ i,
            tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                (tensorHsToL2 (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                  (Nat.cast_nonneg a) (timeH1.toFun u t)) i =
              perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i) (f i) t) ∧
          ∃ (R₀ : ℝ), 0 < R₀ ∧
            (∃ d₂ : ℝ, 0 < d₂ ∧ d₂ ≤ T ∧
              ∀ t ∈ Set.Icc (0 : ℝ) d₂, ∀ S : SmoothCcTensor g₀ 0 2,
                SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2) S =
                  tensorHsToL2 (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                    (Nat.cast_nonneg a) (timeH1.toFun u t) →
                  ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) S‖ ≤ R₀) ∧
            (∀ {T₁ : ℝ} (hT₁_pos : 0 < T₁) (hT₁_le : T₁ ≤ T)
                (hT₁_le_d2F : T₁ ≤ d₂F)
                (Ffam : ℝ → SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
                (hδ : ∀ t : ℝ, metricCauchySchwarzBound (I := I) (M := M) g₀
                  (ccTensorBilinSymm (I := I) g₀ (Ffam t)) δ)
                (h_pin : ∀ t ∈ Set.Icc (0 : ℝ) T₁,
                  SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2) (Ffam t) =
                    tensorHsToL2 (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                      (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                      (Nat.cast_nonneg a) (timeH1.toFun u t))
                (hball : ∀ t ∈ Set.Ico (0 : ℝ) T₁,
                  ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) (Ffam t)‖ ≤ R₀),
              ∀ t ∈ Set.Ico (0 : ℝ) T₁, ∀ i,
                f i t = tensorL2Coeff (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                    (SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2)
                      (Nsec (Ffam t) hδ_lt (hδ t))) i) :=
    hForce hT_pos hT_le1 hT_le₀ u gforce hduh hforce hgforce htrace
  obtain ⟨d₂F, hd₂F_pos, hd₂F_le, f, hf_smooth, hf_mass, hf_id, R₀, hR₀pos, hHorizon,
    hForceRepr_fam⟩ :=
    hForce2
  obtain ⟨T₁, hT₁pos, hT₁le, F_fam, δ, hδ_lt, hδ, hF_zero, hF_pin, hF_flow, hF_joint⟩ :=
    maxreg_solution_jointly_smooth_representative_of_nemytskii g₀ a ha_eq F Nsec hRepr
      hT_pos hT_le1 u htrace hd₂F_pos hd₂F_le f hf_smooth hf_mass hf_id hHorizon
        hForceRepr_fam
  refine ⟨T₁, fun t : ℝ => tensorSectionRealizeMetric (I := I) g₀ (F_fam t) hδ_lt (hδ t),
    ⟨hT₁pos, ?_, ?_⟩, hF_joint⟩
  · refine SmoothRiemannianMetric.ext_inner (fun x v w => ?_)
    rw [tensorSectionRealizeMetric_inner, hF_zero, ccTensorBilinSymm_zero_apply, add_zero]
  · intro t ht x v w
    have hcongr : (fun s : ℝ =>
      (tensorSectionRealizeMetric (I := I) g₀ (F_fam s) hδ_lt (hδ s)).inner x v w) =
        fun s : ℝ => g₀.inner x v w + ccTensorBilinSymm (I := I) g₀ (F_fam s) x v w := by
      funext s; rw [tensorSectionRealizeMetric_inner]
    rw [hcongr]
    exact (hF_flow t ht x v w).const_add (g₀.inner x v w)

end DifferentialGeometry
