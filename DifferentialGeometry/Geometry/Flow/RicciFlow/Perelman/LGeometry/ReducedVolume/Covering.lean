module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Covering
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Covering
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.UpperSemicontinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Defs
public import DifferentialGeometry.Geometry.Metric.Family.TensorNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Measure

@[expose] public section

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Filter _root_.Manifold Set
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped ContDiff _root_.Manifold _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lowerSemicontinuous_redDensity_of_complete_bounded_curvature
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (x : M) (tau : ℝ) (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K) :
    LowerSemicontinuous (fun y : M ↦ redDensity S T x y tau) := by
  let phi : Real → Real := fun r ↦ Real.exp
    (-r / (2 * Real.sqrt tau) -
      ((Module.finrank Real E : Real) / 2) * Real.log tau -
      ((Module.finrank Real E : Real) / 2) * Real.log (4 * Real.pi))
  have hphi : Continuous phi := by
    dsimp only [phi]
    fun_prop
  have hphiAnti : Antitone phi := by
    intro a b hab
    apply Real.exp_le_exp.mpr
    gcongr
  simpa only [Function.comp_def, phi, redDensity, redLength, neg_div] using
    hphi.comp_upperSemicontinuous_antitone
      (upperSemicontinuous_lCost_of_complete_bounded_curvature S hS K T hg x tau
        htau hreg hRm) hphiAnti

theorem measurable_redDensity_of_complete_bounded_curvature
    [MeasurableSpace M] [OpensMeasurableSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (x : M) (tau : ℝ) (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K) :
    Measurable (fun y : M ↦ redDensity S T x y tau) :=
  (lowerSemicontinuous_redDensity_of_complete_bounded_curvature S hS K T hg x tau
    htau hreg hRm).measurable

section Compact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lowerSemicontinuous_redDensity_of_compact
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M) (tau : ℝ) (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular) :
    LowerSemicontinuous (fun y : M => redDensity S T x y tau) := by
  have hcarrier : Icc (T - tau) T ⊆ D.carrier := hreg.trans D.regular_subset
  obtain ⟨C, hC⟩ := DifferentialGeometry.Geometry.Metric.Family.exists_normSq0S_le_of_isCompact
    S.metric (fun t x => S.rm04 t x)
    (hS.smoothMetric.metricTensor_cont.mono hcarrier)
    (hS.rm04Cont.mono hcarrier) isCompact_Icc isCompact_univ
  exact lowerSemicontinuous_redDensity_of_complete_bounded_curvature S hS C T
    (RiemannianMetricComplete.of_compact (S.metric T)) x tau htau hreg
    (fun q hq z => hC q hq z (mem_univ _))

theorem measurable_redDensity_of_compact
    [MeasurableSpace M] [OpensMeasurableSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M) (tau : ℝ) (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular) :
    Measurable (fun y : M => redDensity S T x y tau) :=
  (lowerSemicontinuous_redDensity_of_compact S hS T x tau htau hreg).measurable

end Compact

end DifferentialGeometry.RicciFlow.Perelman

end

end

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E H M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N] [ConnectedSpace N] {D : Analysis.TimeInterval.RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

theorem exists_redVolume_covering_lower_bound_of_compact
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (hS : IsSolutionOn S D)
    (p : M → N) (hp : IsLocalDiffeomorph I I ∞ p) (hcover : IsCoveringMap p)
    (k : ℕ) (hcard : ∀ y : N, {x : M | p x = y}.encard = (k : ℕ∞))
    (T : ℝ) (hregular : Iic T ⊆ D.regular)
    (hscalar : ∀ t ≤ T, ∀ y : N, 0 ≤ S.scalar t y) (x : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ tau : ℝ, 1 < tau →
      ENNReal.ofReal (Real.exp (-C / (2 * Real.sqrt tau))) *
          ((k : ℝ≥0∞) * redVolume S T (p x) tau) ≤
        redVolume (S.localPullback p hp) T x tau := by
  obtain ⟨C, hC, hbound⟩ := exists_lCost_covering_sub_le_of_compact
    S hS p hp hcover T hregular hscalar x
  refine ⟨C, hC, ?_⟩
  intro tau htau
  have htau0 : 0 < tau := zero_lt_one.trans htau
  have hden : 0 < 2 * Real.sqrt tau := mul_pos (by norm_num) (Real.sqrt_pos.mpr htau0)
  have hpoint (y : M) :
      Real.exp (-C / (2 * Real.sqrt tau)) * redDensity S T (p x) (p y) tau ≤
        redDensity (S.localPullback p hp) T x y tau := by
    have hcost := (hbound y tau htau).2
    have hred : redLength (S.localPullback p hp) T x y tau ≤
        redLength S T (p x) (p y) tau + C / (2 * Real.sqrt tau) := by
      unfold redLength
      rw [← add_div]
      exact (div_le_div_iff_of_pos_right hden).mpr (by linarith)
    unfold redDensity
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith
  have hmeas : Measurable (fun y : N => ENNReal.ofReal (redDensity S T (p x) y tau)) :=
    ENNReal.measurable_ofReal.comp (measurable_redDensity_of_compact S hS T (p x) tau
      htau0 (fun _ ht => hregular ht.2))
  have hmap := riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric
    (localPullMetric (S.metric (T - tau)) p hp) (S.metric (T - tau)) hp rfl k hcard
  have hintegral : (∫⁻ y : M, ENNReal.ofReal (redDensity S T (p x) (p y) tau)
      ∂riemannianVolumeMeasure I M ((S.localPullback p hp).metric (T - tau))) =
      (k : ℝ≥0∞) * redVolume S T (p x) tau := by
    rw [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.localPullback_metric,
      ← lintegral_map hmeas hp.contMDiff.continuous.measurable, hmap,
      lintegral_smul_measure]
    rfl
  rw [← hintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  dsimp only
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hpoint y)

end DifferentialGeometry.RicciFlow.Perelman
