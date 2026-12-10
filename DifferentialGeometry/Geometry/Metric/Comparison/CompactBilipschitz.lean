module

public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.ForwardTransfer
public import DifferentialGeometry.Geometry.Metric.Comparison.CompactLowerBound
public import DifferentialGeometry.Geometry.Metric.DistancePullback
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Geometry.Measure.MetricComparison
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance compactBilipschitzMeasurableM : MeasurableSpace M := borel M
private local instance compactBilipschitzBorelM : BorelSpace M := ⟨rfl⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_riemannianEDistOf_le_of_compact [CompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) :
    ∃ d : ℝ, ∀ x y : M, riemannianEDistOf g x y ≤ ENNReal.ofReal d := by
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have hc : IsCompact (Set.univ : Set M) := isCompact_univ
  let := inducedMetricSpace g
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hc.isBounded
  refine ⟨C, fun x y => ?_⟩
  rw [inducedMetricSpace_hmetric g x y]
  exact ENNReal.ofReal_le_ofReal (hC (mem_univ x) (mem_univ y))

theorem exists_pos_ofReal_le_riemannianVolumeMeasure_univ [Nonempty M]
    (g : SmoothRiemannianMetric I M) :
    ∃ v : ℝ, 0 < v ∧ ENNReal.ofReal v ≤ riemannianVolumeMeasure I M g Set.univ := by
  have := riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  have hpos : 0 < riemannianVolumeMeasure I M g Set.univ :=
    isOpen_univ.measure_pos _ univ_nonempty
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hpos
  refine ⟨r, by exact_mod_cast hr0, ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact hr.le

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
theorem riemannianEDistOf_le_of_inner_le_mul (g h : SmoothRiemannianMetric I M) {Q d : ℝ}
    (hQ : 0 < Q) (hcomp : ∀ (x : M) (v : TangentSpace I x), h.inner x v v ≤ Q * g.inner x v v)
    (hd : ∀ x y : M, riemannianEDistOf g x y ≤ ENNReal.ofReal d) (x y : M) :
    riemannianEDistOf h x y ≤ ENNReal.ofReal (Real.sqrt Q * (max d 0 + 1)) := by
  have hsub := Geometry.Metric.riemannianBallOf_subset_of_inner_le_mul g h x (r := max d 0 + 1) hQ
    (fun q _ w => hcomp q w)
  have hy : y ∈ riemannianBallOf g x (max d 0 + 1) := by
    change riemannianEDistOf g x y < ENNReal.ofReal (max d 0 + 1)
    refine (hd x y).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    linarith [le_max_left d 0]
  exact (hsub hy).le

theorem ofReal_le_riemannianVolumeMeasure_univ_of_inner_le_mul (g h : SmoothRiemannianMetric I M)
    {Q v : ℝ} (hQ : 0 < Q)
    (hcomp : ∀ (x : M) (w : TangentSpace I x), g.inner x w w ≤ Q * h.inner x w w)
    (hv : ENNReal.ofReal v ≤ riemannianVolumeMeasure I M g Set.univ) :
    ENNReal.ofReal (v / Real.sqrt (Q ^ Module.finrank ℝ E)) ≤
      riemannianVolumeMeasure I M h Set.univ := by
  have hvol := Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le (I := I) (M := M)
    h g hQ MeasurableSet.univ (fun x _ w => hcomp x w)
  have hs : 0 < Real.sqrt (Q ^ Module.finrank ℝ E) := Real.sqrt_pos.2 (pow_pos hQ _)
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top]
  refine le_trans ?_ (hv.trans hvol)
  rw [← ENNReal.ofReal_mul hs.le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_cancel₀ _ hs.ne']

theorem exists_uniform_diam_volume_of_bilipschitz [CompactSpace M] [ConnectedSpace M]
    (gRef : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ d v : ℝ, 0 < v ∧ ∀ g : SmoothRiemannianMetric I M,
      (∀ (x : M) (w : TangentSpace I x),
        g.inner x w w ≤ Λ * gRef.inner x w w ∧ gRef.inner x w w ≤ Λ * g.inner x w w) →
      (∀ x y : M, riemannianEDistOf g x y ≤ ENNReal.ofReal d) ∧
        ENNReal.ofReal v ≤ riemannianVolumeMeasure I M g Set.univ := by
  obtain ⟨d, hd⟩ := exists_riemannianEDistOf_le_of_compact (I := I) gRef
  obtain ⟨v, hv, hvol⟩ := exists_pos_ofReal_le_riemannianVolumeMeasure_univ (I := I) gRef
  have hs : 0 < Real.sqrt (Λ ^ Module.finrank ℝ E) := Real.sqrt_pos.2 (pow_pos hΛ _)
  refine ⟨Real.sqrt Λ * (max d 0 + 1), v / Real.sqrt (Λ ^ Module.finrank ℝ E),
    div_pos hv hs, fun g hg => ⟨fun x y => ?_, ?_⟩⟩
  · exact riemannianEDistOf_le_of_inner_le_mul gRef g hΛ (fun z w => (hg z w).1) hd x y
  · exact ofReal_le_riemannianVolumeMeasure_univ_of_inner_le_mul gRef g hΛ
      (fun z w => (hg z w).2) hvol


section Diffeomorph

variable [CompactSpace M]

omit [SigmaCompactSpace M] in
theorem exists_riemannianEDistOf_diffeomorph_le
    (g : SmoothRiemannianMetric I M) (Phi : M ≃ₘ⟮I, I⟯ M) :
    ∃ L : ℝ≥0, ∀ x y : M,
      riemannianEDistOf g (Phi x) (Phi y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y := by
  obtain ⟨c, hc, hlow⟩ := DifferentialGeometry.metric_lower_on (I := I) (M := M)
    (K := Set.univ) isCompact_univ g (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi)
  have hquad : ∀ x (v : TangentSpace I x),
      g.inner (Phi x) (mfderiv I I Phi x v) (mfderiv I I Phi x v) ≤
        c⁻¹ * g.inner x v v := by
    intro x v
    have h1 : c * g.inner (Phi x) (mfderiv I I Phi x v) (mfderiv I I Phi x v) ≤
        g.inner x v v := by
      have h := hlow x (Set.mem_univ x) v
      rwa [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner] at h
    calc g.inner (Phi x) (mfderiv I I Phi x v) (mfderiv I I Phi x v)
        = c⁻¹ * (c * g.inner (Phi x) (mfderiv I I Phi x v) (mfderiv I I Phi x v)) := by
          field_simp
      _ ≤ c⁻¹ * g.inner x v v := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  refine ⟨Real.toNNReal (Real.sqrt c⁻¹), fun x y => ?_⟩
  have h := DifferentialGeometry.Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph g g Phi Phi.isLocalDiffeomorph
    (inv_pos.mpr hc) hquad x y
  rw [← ENNReal.ofNNReal_toNNReal (Real.sqrt c⁻¹)] at h
  exact h

end Diffeomorph

end DifferentialGeometry
