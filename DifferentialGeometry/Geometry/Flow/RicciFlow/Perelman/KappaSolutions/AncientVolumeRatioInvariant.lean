module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciUpper
public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarDecayCompactControl
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarBoundAdditiveDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalMetricLowerBound

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section


open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

variable (S : SolutionOn (I := I) (M := M) ancientTimeInterval)

omit [SigmaCompactSpace M] in
private theorem ancientScalarDecay_derivWithin_nonneg
    (htrace : ∀ t ∈ ancientTimeInterval.carrier, ∀ (x : M) (V : TangentSpace I x),
      0 ≤ derivWithin (fun s : ℝ => S.scalar s x) ancientTimeInterval.carrier t +
        2 * (S.base.metric t).inner x
          (gradientAt (I := I) (flowG (I := I) S) t (S.scalar t) x) V +
        2 * metricRicci (I := I) (M := M) (S.base.metric t) x (vec2 V V))
    {t : ℝ} (ht : t ∈ ancientTimeInterval.carrier) (x : M) :
    0 ≤ derivWithin (fun s : ℝ => S.scalar s x) ancientTimeInterval.carrier t := by
  have h := htrace t ht x (0 : TangentSpace I x)
  have hRicZero : metricRicci (I := I) (M := M) (S.base.metric t) x
      (vec2 (0 : TangentSpace I x) 0) = 0 := by
    exact (metricRicci (I := I) (M := M) (S.base.metric t) x).map_coord_zero
      (i := 0) (by simp [vec2])
  rw [hRicZero] at h
  simpa using h

omit [SigmaCompactSpace M] in
private theorem ancient_scalar_monotoneOn_of_traceHarnack (hS : IsSolutionOn S)
    (htrace : ∀ t ∈ ancientTimeInterval.carrier, ∀ (x : M) (V : TangentSpace I x),
      0 ≤ derivWithin (fun s : ℝ => S.scalar s x) ancientTimeInterval.carrier t +
        2 * (S.base.metric t).inner x
          (gradientAt (I := I) (flowG (I := I) S) t (S.scalar t) x) V +
        2 * metricRicci (I := I) (M := M) (S.base.metric t) x (vec2 V V))
    (x : M) :
    MonotoneOn (fun t : ℝ => S.scalar t x) (Set.Iic 0) := by
  have hmap : Continuous (fun t : ℝ => (t, x)) := continuous_id.prodMk continuous_const
  have hcont : ContinuousOn (fun t : ℝ => S.scalar t x) (Set.Iic 0) := by
    have h := hS.scalarCont.comp hmap.continuousOn
      (fun t (ht : t ∈ Set.Iic (0 : ℝ)) => ⟨ht, Set.mem_univ x⟩)
    simpa only [Function.comp_def] using h
  apply monotoneOn_of_deriv_nonneg (convex_Iic 0) hcont
  · intro t ht
    have htreg : t ∈ ancientTimeInterval.regular := by
      simpa only [ancientTimeInterval_regular, interior_Iic, Set.mem_Iio] using ht
    exact ((hS.scalarTime (K := ancientTimeInterval.carrier)
      (ancientTimeInterval.regular_subset htreg) (fun _ hs => hs) x).differentiableAt
        (ancientTimeInterval.regular_mem_nhds htreg)).differentiableWithinAt
  · intro t ht
    have htreg : t ∈ ancientTimeInterval.regular := by
      simpa only [ancientTimeInterval_regular, interior_Iic, Set.mem_Iio] using ht
    have h := ancientScalarDecay_derivWithin_nonneg S htrace
      (ancientTimeInterval.regular_subset htreg) x
    rw [derivWithin_of_mem_nhds (ancientTimeInterval.regular_mem_nhds htreg)] at h
    exact h

omit [SigmaCompactSpace M] in
private theorem ancient_scalar_slab_le_later_of_traceHarnack (hS : IsSolutionOn S)
    (htrace : ∀ t ∈ ancientTimeInterval.carrier, ∀ (x : M) (V : TangentSpace I x),
      0 ≤ derivWithin (fun s : ℝ => S.scalar s x) ancientTimeInterval.carrier t +
        2 * (S.base.metric t).inner x
          (gradientAt (I := I) (flowG (I := I) S) t (S.scalar t) x) V +
        2 * metricRicci (I := I) (M := M) (S.base.metric t) x (vec2 V V))
    (hcurvature : ∀ t ≤ (0 : ℝ), ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (M := M) (S.base.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {t₁ t₂ : ℝ} (ht₂ : t₂ ≤ 0) {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) (x : M) :
    0 ≤ S.scalar t x ∧ S.scalar t x ≤ S.scalar t₂ x := by
  have ht0 : t ≤ 0 := ht.2.trans ht₂
  constructor
  · exact metricScalarAt_nonnegative_of_curvatureOperator_nonnegative
      (I := I) (M := M) (S.base.metric t) x (hcurvature t ht0 x)
  · exact ancient_scalar_monotoneOn_of_traceHarnack S hS htrace x ht0 ht₂ ht.2

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)] [ConnectedSpace M]

private theorem ancient_scalar_decay_compact_control (hS : IsSolutionOn S)
    (htrace : ∀ t ∈ ancientTimeInterval.carrier, ∀ (x : M) (V : TangentSpace I x),
      0 ≤ derivWithin (fun s : ℝ => S.scalar s x) ancientTimeInterval.carrier t +
        2 * (S.base.metric t).inner x
          (gradientAt (I := I) (flowG (I := I) S) t (S.scalar t) x) V +
        2 * metricRicci (I := I) (M := M) (S.base.metric t) x (vec2 V V))
    (hcurvature : ∀ t ≤ (0 : ℝ), ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (M := M) (S.base.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {t₁ t₂ : ℝ} (ht₂ : t₂ ≤ 0)
    (hcomplete : RiemannianMetricComplete (I := I) (M := M) (S.base.metric t₂))
    (p : M)
    (hdecay : ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
      ∀ x : M, D ≤ (riemannianEDistOf (I := I) (M := M) (S.base.metric t₂) p x).toReal →
        S.scalar t₂ x ≤ eps) :
    ∃ C : ℝ, C = sSup (Set.range (S.scalar t₂)) ∧ 0 ≤ C ∧
      (∀ t ∈ Set.Icc t₁ t₂, ∀ x : M, 0 ≤ S.scalar t x ∧ S.scalar t x ≤ C) ∧
      (∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
        IsCompact (riemannianClosedBallOf (I := I) (M := M) (S.base.metric t₂) p D) ∧
        ∀ t ∈ Set.Icc t₁ t₂, ∀ x : M,
          x ∉ riemannianClosedBallOf (I := I) (M := M) (S.base.metric t₂) p D →
            S.scalar t x ≤ eps) := by
  have hdecayMetric : ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
      ∀ x : M, D ≤ (riemannianEDistOf (I := I) (M := M) (S.base.metric t₂) p x).toReal →
        metricScalarAt (I := I) (M := M) (S.base.metric t₂) x ≤ eps := hdecay
  have hscalar : ∀ x : M, 0 ≤ metricScalarAt (I := I) (M := M) (S.base.metric t₂) x := by
    intro x
    exact metricScalarAt_nonnegative_of_curvatureOperator_nonnegative
      (I := I) (M := M) (S.base.metric t₂) x (hcurvature t₂ ht₂ x)
  have hsup := metricScalar_sSup_bounds_of_decay
    (I := I) (M := M) (S.base.metric t₂) hcomplete p hscalar hdecayMetric
  change 0 ≤ sSup (Set.range (S.scalar t₂)) ∧
    ∀ x : M, S.scalar t₂ x ≤ sSup (Set.range (S.scalar t₂)) at hsup
  refine ⟨sSup (Set.range (S.scalar t₂)), rfl, hsup.1, ?_, ?_⟩
  · intro t ht x
    have hslab := ancient_scalar_slab_le_later_of_traceHarnack S hS htrace hcurvature ht₂ ht x
    exact ⟨hslab.1, hslab.2.trans (hsup.2 x)⟩
  · intro eps heps
    obtain ⟨D, hD, hcompact, houtside⟩ := exists_compact_exceptional_ball_of_scalar_decay
      (I := I) (M := M) (S.base.metric t₂) hcomplete p hdecayMetric heps
    refine ⟨D, hD, hcompact, ?_⟩
    intro t ht x hx
    have hslab := ancient_scalar_slab_le_later_of_traceHarnack S hS htrace hcurvature ht₂ ht x
    exact hslab.2.trans (houtside x hx)

end

section


open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.Exponential
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [ConnectedSpace M]

theorem ancient_asymptoticVolumeRatio_eq_of_later_scalar_decay
    (S : SolutionOn (I := I) (M := M) ancientTimeInterval) (hS : IsSolutionOn S)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hcomplete : ∀ t ≤ (0 : ℝ), RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurvature : ∀ t ≤ (0 : ℝ), ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (S.base.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (htrace : ∀ t ∈ ancientTimeInterval.carrier, ∀ (x : M) (V : TangentSpace I x),
      0 ≤ derivWithin (fun s : ℝ => S.scalar s x) ancientTimeInterval.carrier t +
        2 * (S.base.metric t).inner x
          (gradientAt (I := I) (flowG (I := I) S) t (S.scalar t) x) V +
        2 * metricRicci (I := I) (M := M) (S.base.metric t) x (vec2 V V))
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ 0) (p : M)
    (hdecay : ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
      ∀ x : M, D ≤ (riemannianEDistOf (I := I) (S.base.metric t₂) p x).toReal →
        S.scalar t₂ x ≤ eps) :
    DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.base.metric t₁) p =
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.base.metric t₂) p := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have ht₁ : t₁ ≤ 0 := ht₁₂.le.trans ht₂
  have hslab : Icc t₁ t₂ ⊆ ancientTimeInterval.carrier := fun _ hs => hs.2.trans ht₂
  have hregular : Ioo t₁ t₂ ⊆ ancientTimeInterval.regular := fun _ hs => hs.2.trans_le ht₂
  have hRicNonneg (t : ℝ) (ht : t ≤ 0) (x : M) (v : TangentSpace I x) :
      0 ≤ S.ricciAt t x (vec2 v v) := by
    change 0 ≤ metricRicciAt (I := I) (S.base.metric t) x (vec2 v v)
    exact metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (S.base.metric t) x (hcurvature t ht x) v
  have hRicBelow (t : ℝ) (ht : t ≤ 0) : RicciBoundedBelow (I := I) (S.base.metric t) 0 := by
    intro x v
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    exact hRicNonneg t ht x v
  have hmetric : ∀ x : M, ∀ v : TangentSpace I x,
      (S.base.metric t₂).inner x v v ≤ (S.base.metric t₁).inner x v v := by
    intro x v
    have hanti := metric_inner_antitoneOn_of_ricci_nonnegative_interior S hS
      hslab hregular (fun s hs y w => hRicNonneg s (hs.2.le.trans ht₂) y w) x v
    exact hanti ⟨le_rfl, ht₁₂.le⟩ ⟨ht₁₂.le, le_rfl⟩ ht₁₂.le
  have hdist (x : M) :
      riemannianEDistOf (I := I) (S.base.metric t₂) p x ≤
        riemannianEDistOf (I := I) (S.base.metric t₁) p x :=
    edistOf_mono (S.base.metric t₂) (S.base.metric t₁) hmetric p x
  obtain ⟨C, _, hC, hCslab, hexception⟩ := ancient_scalar_decay_compact_control S hS
    htrace hcurvature (t₁ := t₁) ht₂ (hcomplete t₂ ht₂) p hdecay
  have heps (eps : ℝ) (heps : 0 < eps) :
      ENNReal.ofReal (Real.sqrt (Real.exp (-(2 * eps * (t₂ - t₁))) ^ Module.finrank ℝ E)) *
          DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.base.metric t₁) p ≤
        DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.base.metric t₂) p := by
    obtain ⟨D, _, hcompact, hRsmall⟩ := hexception eps heps
    let K := riemannianClosedBallOf (I := I) (S.base.metric t₂) p D
    have hRicSmall : ∀ s ∈ Ioo t₁ t₂, ∀ x ∈ Kᶜ, ∀ v : TangentSpace I x,
        S.ricciAt s x (vec2 v v) ≤ eps * (S.base.metric s).inner x v v := by
      intro s hs x hx v
      have hR : metricScalarAt (I := I) (S.base.metric s) x ≤ eps :=
        hRsmall s ⟨hs.1.le, hs.2.le⟩ x hx
      have hhalf : metricScalarAt (I := I) (S.base.metric s) x / 2 ≤ eps := by linarith
      have hv : 0 ≤ (S.base.metric s).inner x v v := by
        by_cases hzero : v = 0
        · simp [hzero]
        · exact ((S.base.metric s).pos x v hzero).le
      have hupper := metricRicciAt_le_half_scalar_mul_inner_of_curvatureOperator_nonnegative
        (S.base.metric s) x (hcurvature s (hs.2.le.trans ht₂) x) v
      exact hupper.trans (mul_le_mul_of_nonneg_right hhalf hv)
    apply DifferentialGeometry.Geometry.Riemannian.VolumeComparison.asymptoticVolumeRatio_mul_le_of_metric_lower_off_compact
      (S.base.metric t₁) (S.base.metric t₂) (hcomplete t₁ ht₁) (hcomplete t₂ ht₂)
      (hRicBelow t₁ ht₁) (hRicBelow t₂ ht₂) p hcompact (Real.exp_pos _) hdist
    intro x hx v
    exact metric_inner_lower_bound_of_ricci_upper_interior S hS ht₁₂.le
      hslab hregular hRicSmall hx v
  have hforward : DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.base.metric t₁) p ≤
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.base.metric t₂) p := by
    have hc : Continuous (fun eps : ℝ =>
        ENNReal.ofReal (Real.sqrt (Real.exp (-(2 * eps * (t₂ - t₁))) ^ Module.finrank ℝ E))) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp
        ((Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).mul continuous_const).neg).pow _))
    have hfactor : Tendsto (fun eps : ℝ =>
        ENNReal.ofReal (Real.sqrt (Real.exp (-(2 * eps * (t₂ - t₁))) ^ Module.finrank ℝ E)))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ≥0∞)) := by
      simpa only [mul_zero, zero_mul, neg_zero, Real.exp_zero, one_pow,
        Real.sqrt_one, _root_.ENNReal.ofReal_one] using
          (hc.tendsto (0 : ℝ)).mono_left
            (nhdsWithin_le_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ))
    have hlim : Tendsto (fun eps : ℝ =>
        ENNReal.ofReal (Real.sqrt (Real.exp (-(2 * eps * (t₂ - t₁))) ^ Module.finrank ℝ E)) *
          DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.base.metric t₁) p)
        (𝓝[>] (0 : ℝ)) (𝓝 (DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.base.metric t₁) p)) := by
      simpa only [one_mul] using ENNReal.Tendsto.mul_const hfactor (Or.inl one_ne_zero)
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with eps hepspos
    exact heps eps hepspos
  have hB : 0 ≤ (10 / 3 : ℝ) *
      Real.sqrt (((Module.finrank ℝ E : ℝ) - 1) * C) * (t₂ - t₁) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ht₁₂.le)
  have hbackward : DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.base.metric t₂) p ≤
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.base.metric t₁) p := by
    apply DifferentialGeometry.Geometry.Riemannian.VolumeComparison.asymptoticVolumeRatio_le_of_additive_distance_and_metric_le
      (S.base.metric t₁) (S.base.metric t₂) (hcomplete t₁ ht₁) (hcomplete t₂ ht₂)
      (hRicBelow t₁ ht₁) (hRicBelow t₂ ht₂) p hB ?_ hmetric
    intro x
    have h := ricciFlow_additive_distance_bound_of_scalar_upper S hS hdim
      (inferInstance : ConnectedSpace M) ht₁₂.le hC hslab hregular
      (fun s hs => hcomplete s (hs.2.trans ht₂))
      (fun s hs => hcurvature s (hs.2.trans ht₂)) (fun s hs x => (hCslab s hs x).2) p x
    linarith [h.2]
  exact le_antisymm hforward hbackward

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
