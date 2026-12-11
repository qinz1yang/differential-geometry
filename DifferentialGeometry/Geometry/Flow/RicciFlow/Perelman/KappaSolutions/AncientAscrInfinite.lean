module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinker
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.NoncompactLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceSequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NoncompactShrinkerCover
public import DifferentialGeometry.Geometry.Comparison.Volume.Cylinder
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciUpper
public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarDecayCompactControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarBoundAdditiveDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalMetricLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DifferentialGeometry.Geometry.Comparison.Volume.PointedAVR
public import DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Curvature.AsymptoticScalarCurvature
public import DifferentialGeometry.Geometry.Curvature.Bounds.NonnegativeCurvatureScalarNorm
public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseDistanceControl
public import DifferentialGeometry.Geometry.Metric.Measure.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Gluing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StandardHarnackLimit
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section
section x_descaf_design_111_02

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section


open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

variable (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))

omit [SigmaCompactSpace M] in
private theorem ancientScalarDecay_derivWithin_nonneg
    (htrace : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, ∀ (x : M) (V : TangentSpace I x),
      0 ≤ derivWithin (fun s : ℝ => S.scalar s x) DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier t +
        2 * (S.metric t).inner x
          (DifferentialGeometry.Geometry.Operator.Family.gradientAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t (S.scalar t) x) V +
        2 * metricRicci (I := I) (M := M) (S.metric t) x (vec2 V V))
    {t : ℝ} (ht : t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier) (x : M) :
    0 ≤ derivWithin (fun s : ℝ => S.scalar s x) DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier t := by
  have h := htrace t ht x (0 : TangentSpace I x)
  have hRicZero : metricRicci (I := I) (M := M) (S.metric t) x
      (vec2 (0 : TangentSpace I x) 0) = 0 := by
    exact (metricRicci (I := I) (M := M) (S.metric t) x).map_coord_zero
      (i := 0) (by simp [vec2])
  rw [hRicZero] at h
  simpa using h

omit [SigmaCompactSpace M] in
private theorem ancient_scalar_monotoneOn_of_traceHarnack (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (htrace : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, ∀ (x : M) (V : TangentSpace I x),
      0 ≤ derivWithin (fun s : ℝ => S.scalar s x) DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier t +
        2 * (S.metric t).inner x
          (DifferentialGeometry.Geometry.Operator.Family.gradientAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t (S.scalar t) x) V +
        2 * metricRicci (I := I) (M := M) (S.metric t) x (vec2 V V))
    (x : M) :
    MonotoneOn (fun t : ℝ => S.scalar t x) (Set.Iic 0) := by
  have hmap : Continuous (fun t : ℝ => (t, x)) := continuous_id.prodMk continuous_const
  have hcont : ContinuousOn (fun t : ℝ => S.scalar t x) (Set.Iic 0) := by
    have h := hS.scalarCont.comp hmap.continuousOn
      (fun t (ht : t ∈ Set.Iic (0 : ℝ)) => ⟨ht, Set.mem_univ x⟩)
    simpa only [Function.comp_def] using h
  apply monotoneOn_of_deriv_nonneg (convex_Iic 0) hcont
  · intro t ht
    have htreg : t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := by
      simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, interior_Iic, Set.mem_Iio] using ht
    exact ((hS.scalarTime (K := DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier)
      (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset htreg) (fun _ hs => hs) x).differentiableAt
        (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_mem_nhds htreg)).differentiableWithinAt
  · intro t ht
    have htreg : t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := by
      simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, interior_Iic, Set.mem_Iio] using ht
    have h := ancientScalarDecay_derivWithin_nonneg S htrace
      (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset htreg) x
    rw [derivWithin_of_mem_nhds (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_mem_nhds htreg)] at h
    exact h

omit [SigmaCompactSpace M] in
private theorem ancient_scalar_slab_le_later_of_traceHarnack (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (htrace : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, ∀ (x : M) (V : TangentSpace I x),
      0 ≤ derivWithin (fun s : ℝ => S.scalar s x) DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier t +
        2 * (S.metric t).inner x
          (DifferentialGeometry.Geometry.Operator.Family.gradientAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t (S.scalar t) x) V +
        2 * metricRicci (I := I) (M := M) (S.metric t) x (vec2 V V))
    (hcurvature : ∀ t ≤ (0 : ℝ), ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (M := M) (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {t₁ t₂ : ℝ} (ht₂ : t₂ ≤ 0) {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) (x : M) :
    0 ≤ S.scalar t x ∧ S.scalar t x ≤ S.scalar t₂ x := by
  have ht0 : t ≤ 0 := ht.2.trans ht₂
  constructor
  · exact metricScalarAt_nonnegative_of_curvatureOperator_nonnegative
      (I := I) (M := M) (S.metric t) x (hcurvature t ht0 x)
  · exact ancient_scalar_monotoneOn_of_traceHarnack S hS htrace x ht0 ht₂ ht.2

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)] [ConnectedSpace M]

private theorem ancient_scalar_decay_compact_control (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (htrace : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, ∀ (x : M) (V : TangentSpace I x),
      0 ≤ derivWithin (fun s : ℝ => S.scalar s x) DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier t +
        2 * (S.metric t).inner x
          (DifferentialGeometry.Geometry.Operator.Family.gradientAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t (S.scalar t) x) V +
        2 * metricRicci (I := I) (M := M) (S.metric t) x (vec2 V V))
    (hcurvature : ∀ t ≤ (0 : ℝ), ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (M := M) (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {t₁ t₂ : ℝ} (ht₂ : t₂ ≤ 0)
    (hcomplete : RiemannianMetricComplete (I := I) (M := M) (S.metric t₂))
    (p : M)
    (hdecay : ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
      ∀ x : M, D ≤ (riemannianEDistOf (I := I) (M := M) (S.metric t₂) p x).toReal →
        S.scalar t₂ x ≤ eps) :
    ∃ C : ℝ, C = sSup (Set.range (S.scalar t₂)) ∧ 0 ≤ C ∧
      (∀ t ∈ Set.Icc t₁ t₂, ∀ x : M, 0 ≤ S.scalar t x ∧ S.scalar t x ≤ C) ∧
      (∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
        IsCompact (riemannianClosedBallOf (I := I) (M := M) (S.metric t₂) p D) ∧
        ∀ t ∈ Set.Icc t₁ t₂, ∀ x : M,
          x ∉ riemannianClosedBallOf (I := I) (M := M) (S.metric t₂) p D →
            S.scalar t x ≤ eps) := by
  have hdecayMetric : ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
      ∀ x : M, D ≤ (riemannianEDistOf (I := I) (M := M) (S.metric t₂) p x).toReal →
        metricScalarAt (I := I) (M := M) (S.metric t₂) x ≤ eps := hdecay
  have hscalar : ∀ x : M, 0 ≤ metricScalarAt (I := I) (M := M) (S.metric t₂) x := by
    intro x
    exact metricScalarAt_nonnegative_of_curvatureOperator_nonnegative
      (I := I) (M := M) (S.metric t₂) x (hcurvature t₂ ht₂ x)
  have hsup := metricScalar_sSup_bounds_of_decay
    (I := I) (M := M) (S.metric t₂) hcomplete p hscalar hdecayMetric
  change 0 ≤ sSup (Set.range (S.scalar t₂)) ∧
    ∀ x : M, S.scalar t₂ x ≤ sSup (Set.range (S.scalar t₂)) at hsup
  refine ⟨sSup (Set.range (S.scalar t₂)), rfl, hsup.1, ?_, ?_⟩
  · intro t ht x
    have hslab := ancient_scalar_slab_le_later_of_traceHarnack S hS htrace hcurvature ht₂ ht x
    exact ⟨hslab.1, hslab.2.trans (hsup.2 x)⟩
  · intro eps heps
    obtain ⟨D, hD, hcompact, houtside⟩ := exists_compact_exceptional_ball_of_scalar_decay
      (I := I) (M := M) (S.metric t₂) hcomplete p hdecayMetric heps
    refine ⟨D, hD, hcompact, ?_⟩
    intro t ht x hx
    have hslab := ancient_scalar_slab_le_later_of_traceHarnack S hS htrace hcurvature ht₂ ht x
    exact hslab.2.trans (houtside x hx)

end

section


open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [ConnectedSpace M]

theorem ancient_asymptoticVolumeRatio_eq_of_later_scalar_decay
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hcomplete : ∀ t ≤ (0 : ℝ), RiemannianMetricComplete (I := I) (S.metric t))
    (hcurvature : ∀ t ≤ (0 : ℝ), ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (htrace : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, ∀ (x : M) (V : TangentSpace I x),
      0 ≤ derivWithin (fun s : ℝ => S.scalar s x) DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier t +
        2 * (S.metric t).inner x
          (DifferentialGeometry.Geometry.Operator.Family.gradientAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t (S.scalar t) x) V +
        2 * metricRicci (I := I) (M := M) (S.metric t) x (vec2 V V))
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ 0) (p : M)
    (hdecay : ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
      ∀ x : M, D ≤ (riemannianEDistOf (I := I) (S.metric t₂) p x).toReal →
        S.scalar t₂ x ≤ eps) :
    DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.metric t₁) p =
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.metric t₂) p := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have ht₁ : t₁ ≤ 0 := ht₁₂.le.trans ht₂
  have hslab : Icc t₁ t₂ ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := fun _ hs => hs.2.trans ht₂
  have hregular : Ioo t₁ t₂ ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := fun _ hs => hs.2.trans_le ht₂
  have hRicNonneg (t : ℝ) (ht : t ≤ 0) (x : M) (v : TangentSpace I x) :
      0 ≤ S.ricciAt t x (vec2 v v) := by
    change 0 ≤ metricRicciAt (I := I) (S.metric t) x (vec2 v v)
    exact metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (S.metric t) x (hcurvature t ht x) v
  have hRicBelow (t : ℝ) (ht : t ≤ 0) : RicciBoundedBelow (I := I) (S.metric t) 0 := by
    intro x v
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    exact hRicNonneg t ht x v
  have hmetric : ∀ x : M, ∀ v : TangentSpace I x,
      (S.metric t₂).inner x v v ≤ (S.metric t₁).inner x v v := by
    intro x v
    have hanti := Estimates.metric_inner_antitoneOn_of_ricci_nonnegative_interior S hS
      hslab hregular (fun s hs y w => hRicNonneg s (hs.2.le.trans ht₂) y w) x v
    exact hanti ⟨le_rfl, ht₁₂.le⟩ ⟨ht₁₂.le, le_rfl⟩ ht₁₂.le
  have hdist (x : M) :
      riemannianEDistOf (I := I) (S.metric t₂) p x ≤
        riemannianEDistOf (I := I) (S.metric t₁) p x :=
    edistOf_mono (S.metric t₂) (S.metric t₁) hmetric p x
  obtain ⟨C, _, hC, hCslab, hexception⟩ := ancient_scalar_decay_compact_control S hS
    htrace hcurvature (t₁ := t₁) ht₂ (hcomplete t₂ ht₂) p hdecay
  have heps (eps : ℝ) (heps : 0 < eps) :
      ENNReal.ofReal (Real.sqrt (Real.exp (-(2 * eps * (t₂ - t₁))) ^ Module.finrank ℝ E)) *
          DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.metric t₁) p ≤
        DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.metric t₂) p := by
    obtain ⟨D, _, hcompact, hRsmall⟩ := hexception eps heps
    let K := riemannianClosedBallOf (I := I) (S.metric t₂) p D
    have hRicSmall : ∀ s ∈ Ioo t₁ t₂, ∀ x ∈ Kᶜ, ∀ v : TangentSpace I x,
        S.ricciAt s x (vec2 v v) ≤ eps * (S.metric s).inner x v v := by
      intro s hs x hx v
      have hR : metricScalarAt (I := I) (S.metric s) x ≤ eps :=
        hRsmall s ⟨hs.1.le, hs.2.le⟩ x hx
      have hhalf : metricScalarAt (I := I) (S.metric s) x / 2 ≤ eps := by linarith
      have hv : 0 ≤ (S.metric s).inner x v v := by
        by_cases hzero : v = 0
        · simp [hzero]
        · exact ((S.metric s).pos x v hzero).le
      have hupper := metricRicciAt_le_half_scalar_mul_inner_of_curvatureOperator_nonnegative
        (S.metric s) x (hcurvature s (hs.2.le.trans ht₂) x) v
      exact hupper.trans (mul_le_mul_of_nonneg_right hhalf hv)
    apply DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio.asymptoticVolumeRatio_mul_le_of_metric_lower_off_compact
      (S.metric t₁) (S.metric t₂) (hcomplete t₁ ht₁) (hcomplete t₂ ht₂)
      (hRicBelow t₁ ht₁) (hRicBelow t₂ ht₂) p hcompact (Real.exp_pos _) hdist
    intro x hx v
    exact metric_inner_lower_bound_of_ricci_upper_interior S hS ht₁₂.le
      hslab hregular hRicSmall hx v
  have hforward : DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.metric t₁) p ≤
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.metric t₂) p := by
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
          DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.metric t₁) p)
        (𝓝[>] (0 : ℝ)) (𝓝 (DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.metric t₁) p)) := by
      simpa only [one_mul] using ENNReal.Tendsto.mul_const hfactor (Or.inl one_ne_zero)
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with eps hepspos
    exact heps eps hepspos
  have hB : 0 ≤ (10 / 3 : ℝ) *
      Real.sqrt (((Module.finrank ℝ E : ℝ) - 1) * C) * (t₂ - t₁) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ht₁₂.le)
  have hbackward : DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.metric t₂) p ≤
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (S.metric t₁) p := by
    apply DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio.asymptoticVolumeRatio_le_of_additive_distance_and_metric_le
      (S.metric t₁) (S.metric t₂) (hcomplete t₁ ht₁) (hcomplete t₂ ht₂)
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
end
end x_descaf_design_111_02

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_noncompact_backward_three_shrinker_cover
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hdim : Module.finrank ℝ E = 3)
    (hnoncompact : @NoncompactSpace F.M F.topology)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (q : ℕ → F.M) (L : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ (Phi : Convergence.PointedRiemannianConvergenceMaps (I := I) (backwardSliceSequence F tau htau q) L phi)
        (C : Convergence.MetricConvergenceData (I := I) Phi),
        (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k) ∧
        (∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric) ∧
        MetricComplete (I := I) L ∧
        (let _ : TopologicalSpace L.M := L.topology
         let _ : ChartedSpace H L.M := L.charted
         let _ : IsManifold I ∞ L.M := L.smooth
         let _ : T2Space L.M := L.t2
         let _ : Inhabited L.M := ⟨L.basepoint⟩
         let _ : LocallyPathConnectedSpace L.M := by
           let _ : LocallyPathConnectedSpace H :=
             I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
           exact ChartedSpace.locallyPathConnectedSpace H L.M
         let _ : SemilocallySimplyConnectedSpace L.M :=
           manifold_semilocallySimplyConnectedSpace (I := I) (M := L.M)
         ConnectedSpace L.M ∧ NoncompactSpace L.M ∧
         ∃ Psi : (SphereTwo × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover L.M,
           ∀ (x : SphereTwo) (s : ℝ) (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
             (UniversalCover.liftedMetric (I := I) L.metric).inner (Psi (x, s))
                 (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
                 (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, b)) =
               2 * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
                 x v w + a * b) := by
  obtain ⟨q, L, phi, hphi, Phi, C, hdomain, hreference, hcomplete, hgeometry⟩ :=
    exists_backward_slice_asymptotic_shrinker F hF tau htau hescape
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace H L.M := L.charted
  let _ : IsManifold I ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  let _ : Inhabited L.M := ⟨L.basepoint⟩
  let _ : LocallyPathConnectedSpace L.M := by
    let _ : LocallyPathConnectedSpace H :=
      I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
    exact ChartedSpace.locallyPathConnectedSpace H L.M
  let _ : SemilocallySimplyConnectedSpace L.M :=
    manifold_semilocallySimplyConnectedSpace (I := I) (M := L.M)
  obtain ⟨hconnected, hnonflat, f, hsoliton⟩ := hgeometry
  let _ : ConnectedSpace L.M := hconnected
  have hlimitNoncompact := Convergence.pointedLimit_noncompact_of_connected_noncompact_sources Phi
    (fun _ => hF.connected) (fun _ => hnoncompact)
  let _ : NoncompactSpace L.M := hlimitNoncompact
  have hmetricComplete : RiemannianMetricComplete (I := I) L.metric := ⟨hcomplete⟩
  obtain ⟨Psi, hproduct⟩ := complete_noncompact_three_shrinker_universal_cover_cylinder
    (I := I) L.metric f (by norm_num : (0 : ℝ) < 1) hdim hmetricComplete hsoliton hnonflat
  refine ⟨q, L, phi, hphi, Phi, C, hdomain, hreference, hcomplete,
    hconnected, hlimitNoncompact, Psi, ?_⟩
  intro x s v w a b
  simpa only [div_one] using hproduct x s v w a b

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)

theorem exists_noncompact_backward_three_limit_avr_zero
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hdim : Module.finrank ℝ E = 3)
    (hnoncompact : @NoncompactSpace F.M F.topology)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (q : ℕ → F.M) (L : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ (Phi : Convergence.PointedRiemannianConvergenceMaps (I := I) (backwardSliceSequence F tau htau q) L phi)
        (C : Convergence.MetricConvergenceData (I := I) Phi),
        (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k) ∧
        (∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric) ∧
        MetricComplete (I := I) L ∧
        (let _ : TopologicalSpace L.M := L.topology
         let _ : ChartedSpace H L.M := L.charted
         let _ : IsManifold I ∞ L.M := L.smooth
         let _ : T2Space L.M := L.t2
         let _ : SigmaCompactSpace L.M := L.sigmaCompact
         ConnectedSpace L.M ∧ NoncompactSpace L.M ∧
           ∀ p : L.M, DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) L.metric p = 0) := by
  obtain ⟨q, L, phi, hphi, Phi, C, hdomain, hreference, hcomplete, hgeometry⟩ :=
    exists_noncompact_backward_three_shrinker_cover F hF hdim hnoncompact tau htau hescape
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace H L.M := L.charted
  let _ : IsManifold I ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  let _ : Inhabited L.M := ⟨L.basepoint⟩
  let _ : LocallyPathConnectedSpace L.M := by
    let _ : LocallyPathConnectedSpace H :=
      I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
    exact ChartedSpace.locallyPathConnectedSpace H L.M
  let _ : SemilocallySimplyConnectedSpace L.M :=
    manifold_semilocallySimplyConnectedSpace (I := I) (M := L.M)
  obtain ⟨hconnected, hnoncompactLimit, Psi, hproduct⟩ := hgeometry
  let _ : ConnectedSpace L.M := hconnected
  let h : SmoothRiemannianMetric (𝓡 2) SphereTwo :=
    scaleMetric 2 (by norm_num) (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  have hprod : ∀ (x : SphereTwo) (s : ℝ) (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) L.metric).inner (Psi (x, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, b)) =
        h.inner x v w + a * b := by
    intro x s v w a b
    simpa only [h, scaleMetric_inner] using hproduct x s v w a b
  refine ⟨q, L, phi, hphi, Phi, C, hdomain, hreference, hcomplete,
    hconnected, hnoncompactLimit, ?_⟩
  intro p
  exact DifferentialGeometry.Geometry.Comparison.Volume.cylinderCover_asymptoticVolumeRatio_eq_zero (I := I) L.metric hdim h Psi hprod p

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance ancientAscrTopology : TopologicalSpace F.M := F.topology
local instance ancientAscrCharted : ChartedSpace H F.M := F.charted
local instance ancientAscrSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientAscrT2 : T2Space F.M := F.t2
local instance ancientAscrSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance ancientAscrTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle

theorem ancientKappaThree_terminal_ascr_eq_top {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (hnoncompact : NoncompactSpace F.M) (p : F.M) :
    asymptoticScalarCurvatureRatio (I := I) (F.S.metric 0) p = ⊤ := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ : ConnectedSpace F.M := hF.connected
  let _ : NoncompactSpace F.M := hnoncompact
  by_contra hfinite
  have hcomplete (t : ℝ) (ht : t ≤ 0) :
      RiemannianMetricComplete (I := I) (F.S.metric t) := ⟨hF.complete t ht⟩
  have hoperator (t : ℝ) (ht : t ≤ 0) (x : F.M) :
      metricAlgebraicCurvatureTensorAt (I := I) (F.S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c v w
    have h := hF.nonnegativeCurvatureOperator t ht x n c v w
    simpa only [algebraicCurvatureOperatorQuadraticEval,
      metricAlgebraicCurvatureTensorAt, tensor04StandardAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
      metricRm04_apply] using h
  have hRicBelow (t : ℝ) (ht : t ≤ 0) :
      RicciBoundedBelow (I := I) (F.S.metric t) 0 := by
    intro x v
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    exact metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (F.S.metric t) x (hoperator t ht x) v
  have hnc : ∀ (x : F.M) (r : ℝ), 0 < r →
      (∀ y ∈ riemannianBallOf (I := I) (F.S.metric 0) x r,
        r ^ 4 * normSq0S (I := I) (F.S.metric 0) y 4
          (metricRm04At (I := I) (F.S.metric 0) y) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric 0)
          (riemannianBallOf (I := I) (F.S.metric 0) x r) := by
    intro x r hr hcontrol
    let time : DifferentialGeometry.Geometry.Neck.ancientTimeInterval.FlowTime := ⟨0, by simp⟩
    let ball : Noncollapsing.FlowMetricBall F.S time := ⟨x, r, hr⟩
    have hball : ball.IsSpatiallyRmControlled := by
      intro y hy
      simpa only [ball, time, Noncollapsing.FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
        metricRm04_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using hcontrol y hy
    exact (hF.noncollapsed time ball hball).2
  let v := DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (F.S.metric 0) p
  have hv : 0 < v :=
    DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio.asymptoticVolumeRatio_pos_of_asymptoticScalarCurvatureRatio_ne_top
      (F.S.metric 0) (hcomplete 0 le_rfl) (hoperator 0 le_rfl) kappa hF.kappa_pos hnc p hfinite
  have hdecay := scalar_decay_of_ascr_ne_top (F.S.metric 0) p hfinite
  have hK := ancientKappaThree_toKLim F hF hdim
  have htime (t : ℝ) (ht : t < 0) :
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (F.S.metric t) p = v := by
    exact ancient_asymptoticVolumeRatio_eq_of_later_scalar_decay F.S F.isSolution
      (by omega) hcomplete hoperator hK.traceHarnack ht le_rfl p hdecay
  let tau : ℕ → ℝ := fun i => (i : ℝ) + 1
  have htau : ∀ i, 0 < tau i := by
    intro i
    dsimp only [tau]
    positivity
  have hescape : Tendsto tau atTop atTop := by
    apply tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    dsimp only [tau]
    linarith
  obtain ⟨q, L, phi, _, Phi, C, _, hreference, hcompleteLimit, hgeometry⟩ :=
    exists_noncompact_backward_three_limit_avr_zero F hF hdim hnoncompact tau htau hescape
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace H L.M := L.charted
  let _ : IsManifold I ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  obtain ⟨_, _, hzero⟩ := hgeometry
  have hsource (i : ℕ) :
      v ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (M := F.M)
        ((backwardSliceSequence F tau htau q).obj i).metric (q i) := by
    change v ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I)
      (scaleMetric (tau i)⁻¹ (inv_pos.mpr (htau i)) (F.S.metric (-tau i))) (q i)
    rw [DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio_scaleMetric]
    have hbase : DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (F.S.metric (-tau i)) (q i) =
        DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (F.S.metric (-tau i)) p := by
      exact
        DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio.asymptoticVolumeRatio_basepoint_eq
          (F.S.metric (-tau i))
          (hcomplete (-tau i) (neg_nonpos.mpr (htau i).le))
          (hRicBelow (-tau i) (neg_nonpos.mpr (htau i).le)) (q i) p
    rw [hbase, htime (-tau i) (neg_lt_zero.mpr (htau i))]
  have hlower := DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio_lower_of_pointed_metric_convergence
    C hreference hcompleteLimit v (fun i => by
      exact hsource i)
  have hlower' : v ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) L.metric L.basepoint := by
    exact hlower
  rw [show DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio L.metric L.basepoint = 0 from hzero L.basepoint] at hlower'
  exact (not_le_of_gt hv) hlower'

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
