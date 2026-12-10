module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Analysis.Integration.Integral.WeightedFluxLimit
public import DifferentialGeometry.Analysis.Integration.Measure.GradientPairing
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.GaussianTail
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.GradientFlux
public import DifferentialGeometry.Analysis.Parabolic.WeakEquation.CutoffLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.MeasureConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineCutoffMass
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineGramContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedLengthTimeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointRadialCutoffFlux
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointSelectedDensityIntegrable
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostTwoPoint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance instTopologicalSpaceAncientUniformTimeRatio : TopologicalSpace F.M := F.topology
local instance instChartedSpaceAncientUniformTimeRatio : ChartedSpace H F.M := F.charted
local instance instIsManifoldAncientUniformTimeRatio : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

theorem ancient_redLength_le_uniform_time_ratio
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {a b tau A : ℝ} (ha : 0 < a)
    (htau : tau ∈ Icc a b) (hbase : redLength F.S 0 p q 1 ≤ A) :
    redLength F.S 0 p q tau ≤ max (b ^ 2) ((1 / a) ^ 2) * A := by
  have htau0 : 0 < tau := ha.trans_le htau.1
  have hb0 : 0 < b := htau0.trans_le htau.2
  have hnonneg : 0 ≤ redLength F.S 0 p q 1 := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    apply div_nonneg _ (by positivity)
    apply lCost_nonneg_of_scalar_nonneg F.S 0 zero_le_one
    intro r hr x
    exact (hC (0 - r) (by
      simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, zero_sub] using
        neg_nonpos.mpr hr.1) x).1
  have hsquare : tau ^ 2 ≤ b ^ 2 := by
    simpa only [pow_two] using mul_le_mul htau.2 htau.2 htau0.le hb0.le
  have hinv : 1 / tau ≤ 1 / a := one_div_le_one_div_of_le ha htau.1
  have hinv0 : 0 < 1 / tau := one_div_pos.mpr htau0
  have hia0 : 0 < 1 / a := one_div_pos.mpr ha
  have hinvSquare : (1 / tau) ^ 2 ≤ (1 / a) ^ 2 := by
    simpa only [pow_two] using mul_le_mul hinv hinv hinv0.le hia0.le
  have hratioBound : max (tau ^ 2) ((1 / tau) ^ 2) ≤ max (b ^ 2) ((1 / a) ^ 2) :=
    max_le_max hsquare hinvSquare
  have hratio := ancient_redLength_le_mul_time_ratio F hF p q zero_lt_one htau0
  simp only [div_one] at hratio
  exact hratio.trans ((mul_le_mul_of_nonneg_right hratioBound hnonneg).trans
    (mul_le_mul_of_nonneg_left hbase ((sq_nonneg b).trans (le_max_left _ _))))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

open Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Analysis.Integration.Measure.Estimates
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance weightedTailTopology : TopologicalSpace F.M := F.topology
local instance weightedTailCharted : ChartedSpace H F.M := F.charted
local instance weightedTailSmooth : IsManifold I ∞ F.M := F.smooth
local instance weightedTailT2 : T2Space F.M := F.t2
local instance weightedTailSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

theorem ancient_sqrt_redLength_mul_redDensity_tail_le_of_redLength_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau B : ℝ} (htau : 0 < tau)
    (hq : redLength F.S 0 p q tau ≤ B) (N : ℕ) :
    (∫⁻ x in {x : F.M | (N : ℝ) ≤
        (riemannianEDistOf (I := I) (F.S.metric (-tau)) q x).toReal},
      ENNReal.ofReal (Real.sqrt (redLength F.S 0 p x tau) * redDensity F.S 0 p x tau)
        ∂riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-tau))) ≤
    ENNReal.ofReal (Real.exp
      (-((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
      Real.exp ((1 + B) / 2)) *
      (((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)) *
        gaussianTail (Module.finrank ℝ E)
          (((1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) / tau) / 2) N) := by
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _ht, x, hx⟩ := hF.notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.metric t) x (by norm_num : 0 < 4) (F.S.rm04 t x) hx⟩
  let _ : ConnectedSpace F.M := hF.connected
  let g := F.S.metric (-tau)
  let A : ℝ := Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
  have htime : -tau ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
    change -tau ≤ 0
    exact neg_nonpos.mpr htau.le
  have hcomplete : RiemannianMetricComplete (I := I) g := ⟨hF.complete (-tau) htime⟩
  have hRic : RicciBoundedBelow (I := I) g 0 := by
    intro x v
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (F.S.metric (-tau)) x).mpr
    intro n c a b
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hF.nonnegativeCurvatureOperator (-tau) htime x n c a b
  have hdecay : 0 < ((1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) / tau) / 2 := by
    positivity
  have hlower (x : F.M) :
      (((1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) / tau) / 2) *
        (riemannianEDistOf (I := I) g q x).toReal ^ 2 - (1 + B) / 2 ≤
      redLength F.S 0 p x tau / 2 := by
    have h := ancient_reducedCost_two_point_between F hF p q x htau
    change _ - 1 - redLength F.S 0 p q tau ≤ redLength F.S 0 p x tau at h
    have hbase :
        ((1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) / tau) *
          (riemannianEDistOf (I := I) g q x).toReal ^ 2 - (1 + B) ≤
        redLength F.S 0 p x tau := by
      dsimp only [g]
      have heq : ((1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) / tau) *
          (riemannianEDistOf (I := I) (F.S.metric (-tau)) q x).toReal ^ 2 =
        (1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) *
          (riemannianEDistOf (I := I) (F.S.metric (-tau)) q x).toReal ^ 2 / tau := by
        ring
      rw [heq]
      linarith
    linarith
  have hpoint (x : F.M) :
      ENNReal.ofReal (Real.sqrt (redLength F.S 0 p x tau) * redDensity F.S 0 p x tau) ≤
        ENNReal.ofReal (A * Real.exp (-(redLength F.S 0 p x tau / 2))) := by
    have hdensity : redDensity F.S 0 p x tau = A * Real.exp (-redLength F.S 0 p x tau) := by
      dsimp only [A]
      rw [redDensity, ← Real.exp_add]
      congr 1
      ring
    apply ENNReal.ofReal_le_ofReal
    rw [hdensity, mul_left_comm]
    simpa only [neg_div] using mul_le_mul_of_nonneg_left
      (Real.sqrt_mul_exp_neg_le_exp_neg_half (redLength F.S 0 p x tau))
      (show 0 ≤ A from Real.exp_nonneg _)
  exact (lintegral_mono hpoint).trans
    (lintegral_exp_neg_le_gaussianTail_of_quadratic_lower_bound
      g hcomplete hRic q hdecay (Real.exp_nonneg _) hlower N)

theorem lintegral_sqrt_redLength_mul_redDensity_lt_top_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) {tau : ℝ} (htau : 0 < tau) :
    (∫⁻ x : F.M,
      ENNReal.ofReal (Real.sqrt (redLength F.S 0 p x tau) * redDensity F.S 0 p x tau)
        ∂riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-tau))) < ⊤ := by
  have hdecay : 0 < ((1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) / tau) / 2 := by
    positivity
  have hseries : gaussianTail (Module.finrank ℝ E)
      (((1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) / tau) / 2) 0 < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    simpa only [gaussianTail, Nat.add_zero] using
      (summable_gaussianShell (Module.finrank ℝ E) hdecay).tsum_ofReal_ne_top
  have hbound := ancient_sqrt_redLength_mul_redDensity_tail_le_of_redLength_le
    F hF p p htau (le_refl (redLength F.S 0 p p tau)) 0
  simp only [Nat.cast_zero, ENNReal.toReal_nonneg, Set.ofPred_true,
    Measure.restrict_univ] at hbound
  exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (measure_lt_top volume.toSphere univ) ENNReal.ofReal_lt_top)
      hseries))

theorem integrable_sqrt_redLength_mul_redDensity_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) {tau : ℝ} (htau : 0 < tau) :
    Integrable (fun x : F.M =>
      Real.sqrt (redLength F.S 0 p x tau) * redDensity F.S 0 p x tau)
      (riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-tau))) := by
  have hell := continuous_redLength_of_ancient F hF p htau
  have hdensity : Continuous (fun x : F.M => redDensity F.S 0 p x tau) := by
    unfold redDensity
    exact ((hell.neg.sub continuous_const).sub continuous_const).rexp
  refine ⟨(hell.sqrt.mul hdensity).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
    (fun x => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)))).2
  exact lintegral_sqrt_redLength_mul_redDensity_lt_top_of_ancient F hF p htau

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end

noncomputable section

open Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Analysis.Integration.Measure.Estimates
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance uniformWeightedTailTopology
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    TopologicalSpace F.M := F.topology
local instance uniformWeightedTailCharted
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    ChartedSpace H F.M := F.charted
local instance uniformWeightedTailSmooth
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    IsManifold I ∞ F.M := F.smooth
local instance uniformWeightedTailT2
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) : T2Space F.M := F.t2
local instance uniformWeightedTailSigma
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    SigmaCompactSpace F.M := F.sigmaCompact
private local instance uniformWeightedTailMeasurable
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    MeasurableSpace F.M := borel F.M
private local instance uniformWeightedTailBorel
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    BorelSpace F.M := ⟨rfl⟩

theorem exists_uniform_ancient_sqrt_redLength_mul_redDensity_tail_bound
    {a b B : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval),
      ∀ {kappa : ℝ}, IsAncientKappaSolution kappa F →
      ∀ (p q : F.M) {tau : ℝ}, tau ∈ Icc a b → redLength F.S 0 p q tau ≤ B →
      (∫⁻ x in {x : F.M | (N : ℝ) ≤
          (riemannianEDistOf (I := I) (F.S.metric (-tau)) q x).toReal},
        ENNReal.ofReal (Real.sqrt (redLength F.S 0 p x tau) * redDensity F.S 0 p x tau)
          ∂riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-tau))) < ε := by
  let c : ℝ := 1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp
      (-((Module.finrank ℝ E : ℝ) / 2) * Real.log a -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) * Real.exp ((1 + B) / 2)) *
    ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹))
  have hC : C ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (measure_ne_top volume.toSphere univ) ENNReal.ofReal_ne_top)
  have hlim : Tendsto (fun N => C * gaussianTail (Module.finrank ℝ E) ((c / b) / 2) N)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (tendsto_gaussianTail (Module.finrank ℝ E)
        (div_pos (div_pos hc hb) (by norm_num : (0 : ℝ) < 2))) (Or.inr hC)
  obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  refine ⟨N, ?_⟩
  intro F kappa hF p q tau htau hq
  have htau0 : 0 < tau := lt_of_lt_of_le ha htau.1
  have hpref :
      ENNReal.ofReal (Real.exp
        (-((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) * Real.exp ((1 + B) / 2)) ≤
      ENNReal.ofReal (Real.exp
        (-((Module.finrank ℝ E : ℝ) / 2) * Real.log a -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) * Real.exp ((1 + B) / 2)) := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    apply sub_le_sub_right
    exact mul_le_mul_of_nonpos_left (Real.log_le_log ha htau.1)
      (neg_nonpos.mpr (by positivity))
  have htail : gaussianTail (Module.finrank ℝ E) ((c / tau) / 2) N ≤
      gaussianTail (Module.finrank ℝ E) ((c / b) / 2) N :=
    antitone_gaussianTail_decay _ _ (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left hc.le htau0 htau.2) (by norm_num : (0 : ℝ) ≤ 2))
  apply lt_of_le_of_lt
    (ancient_sqrt_redLength_mul_redDensity_tail_le_of_redLength_le F hF p q htau0 hq N)
  apply lt_of_le_of_lt _ hN
  dsimp only [C, c] at *
  simpa only [mul_assoc] using mul_le_mul' hpref (mul_le_mul_right htail
    ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)))

theorem exists_uniform_ancient_sqrt_redLength_mul_redDensity_integral_bound
    {a b B : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval),
        ∀ {kappa : ℝ}, IsAncientKappaSolution kappa F →
        ∀ (p q : F.M) {tau : ℝ}, tau ∈ Icc a b →
          redLength F.S 0 p q tau ≤ B →
          (∫⁻ x : F.M,
            ENNReal.ofReal (Real.sqrt (redLength F.S 0 p x tau) * redDensity F.S 0 p x tau)
              ∂riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-tau))) ≤ C := by
  let c : ℝ := 1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hb : 0 < b := ha.trans_le hab
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp
      (-((Module.finrank ℝ E : ℝ) / 2) * Real.log a -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) * Real.exp ((1 + B) / 2)) *
    (((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)) *
      gaussianTail (Module.finrank ℝ E) ((c / b) / 2) 0)
  have hseries : gaussianTail (Module.finrank ℝ E) ((c / b) / 2) 0 < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    simpa only [gaussianTail, Nat.add_zero] using
      (summable_gaussianShell (Module.finrank ℝ E)
        (div_pos (div_pos hc hb) (by norm_num : (0 : ℝ) < 2))).tsum_ofReal_ne_top
  have hC : C < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (measure_lt_top volume.toSphere univ) ENNReal.ofReal_lt_top)
        hseries)
  refine ⟨C, hC, ?_⟩
  intro F kappa hF p q tau htau hq
  have htau0 : 0 < tau := ha.trans_le htau.1
  have hpref :
      ENNReal.ofReal (Real.exp
        (-((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
        Real.exp ((1 + B) / 2)) ≤
      ENNReal.ofReal (Real.exp
        (-((Module.finrank ℝ E : ℝ) / 2) * Real.log a -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
        Real.exp ((1 + B) / 2)) := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    apply sub_le_sub_right
    exact mul_le_mul_of_nonpos_left (Real.log_le_log ha htau.1)
      (neg_nonpos.mpr (by positivity))
  have htail : gaussianTail (Module.finrank ℝ E) ((c / tau) / 2) 0 ≤
      gaussianTail (Module.finrank ℝ E) ((c / b) / 2) 0 :=
    antitone_gaussianTail_decay _ _ (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left hc.le htau0 htau.2) (by norm_num : (0 : ℝ) ≤ 2))
  have hbound := ancient_sqrt_redLength_mul_redDensity_tail_le_of_redLength_le
    F hF p q htau0 hq 0
  simp only [Nat.cast_zero, ENNReal.toReal_nonneg, Set.ofPred_true,
    Measure.restrict_univ] at hbound
  apply hbound.trans
  dsimp only [C, c] at *
  exact mul_le_mul' hpref (mul_le_mul_right htail
    ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointCutoffResidualLimit.closedBallTailTopology
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    TopologicalSpace F.M := F.topology
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointCutoffResidualLimit.closedBallTailCharted
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    ChartedSpace H F.M := F.charted
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointCutoffResidualLimit.closedBallTailSmooth
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    IsManifold I ∞ F.M := F.smooth
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointCutoffResidualLimit.closedBallTailT2
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    T2Space F.M := F.t2
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointCutoffResidualLimit.closedBallTailSigma
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    SigmaCompactSpace F.M := F.sigmaCompact
private local instance closedBallTailMeasurable
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    MeasurableSpace F.M := borel F.M
private local instance closedBallTailBorel
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    BorelSpace F.M := ⟨rfl⟩

theorem exists_uniform_ancient_sqrt_redLength_mul_redDensity_closedBall_compl_bound
    {a b B : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval),
      ∀ {kappa : ℝ}, IsAncientKappaSolution kappa F →
      ∀ (p q : F.M) {tau : ℝ}, tau ∈ Icc a b → redLength F.S 0 p q tau ≤ B →
      (∫⁻ x in (riemannianClosedBallOf (I := I) (F.S.metric (-tau)) q (N : ℝ))ᶜ,
        ENNReal.ofReal (Real.sqrt (redLength F.S 0 p x tau) * redDensity F.S 0 p x tau)
          ∂riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-tau))) < ε := by
  obtain ⟨N, hN⟩ := exists_uniform_ancient_sqrt_redLength_mul_redDensity_tail_bound
    (I := I) (B := B) ha hab hε
  refine ⟨N, ?_⟩
  intro F kappa hF p q tau htau hq
  let _ : ConnectedSpace F.M := hF.connected
  have hsubset :
      (riemannianClosedBallOf (I := I) (F.S.metric (-tau)) q (N : ℝ))ᶜ ⊆
        {x : F.M | (N : ℝ) ≤
          (riemannianEDistOf (I := I) (F.S.metric (-tau)) q x).toReal} := by
    intro x hx
    change ¬ riemannianEDistOf (I := I) (F.S.metric (-tau)) q x ≤
      ENNReal.ofReal (N : ℝ) at hx
    change (N : ℝ) ≤
      (riemannianEDistOf (I := I) (F.S.metric (-tau)) q x).toReal
    by_contra hsmall
    have hsmall' :
        (riemannianEDistOf (I := I) (F.S.metric (-tau)) q x).toReal < (N : ℝ) :=
      lt_of_not_ge hsmall
    have hfinite := riemannianEDistOf_ne_top (I := I) (F.S.metric (-tau)) q x
    exact hx ((ENNReal.ofReal_toReal hfinite).symm.trans_le
      (ENNReal.ofReal_le_ofReal hsmall'.le))
  exact (lintegral_mono_set hsubset).trans_lt (hN F hF p q htau hq)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointCutoffResidualLimit.PoleEndpointWeightedDensityConvergence.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance PoleEndpointCutoffResidualLimit.PoleEndpointWeightedDensityConvergence.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance PoleEndpointCutoffResidualLimit.PoleEndpointWeightedDensityConvergence.instIsManifoldRealSomeENatTopM_2 : IsManifold I ∞ F.M := F.smooth
local instance PoleEndpointCutoffResidualLimit.PoleEndpointWeightedDensityConvergence.instSigmaCompactSpaceM_2 : SigmaCompactSpace F.M := F.sigmaCompact
local instance PoleEndpointCutoffResidualLimit.PoleEndpointWeightedDensityConvergence.instT2SpaceM_2 : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.tendsto_lintegral_poleEndpoint_sqrt_redLength_mul_redDensity
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    {t : ℝ} (ht : t ≤ 0)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf t } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    (ell : P.M → ℝ) (hell : Continuous ell)
    (hconv : TendstoLocallyUniformly
      (fun k y => redLength ((U).term (phi (co.φ k))).S 0 p
        (Phi.map (co.φ k) y) (1 - t)) ell atTop) :
    (∀ y, 0 ≤ ell y) ∧
    Integrable (fun y => Real.sqrt (ell y) * Real.exp (-ell y -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
      (riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) ∧
    Tendsto (fun k => ∫⁻ y : F.M,
      ENNReal.ofReal (Real.sqrt (redLength ((U).term (phi (co.φ k))).S 0 p y (1 - t)) *
        redDensity ((U).term (phi (co.φ k))).S 0 p y (1 - t))
        ∂riemannianVolumeMeasure (I := I) (M := F.M)
          (((U).term (phi (co.φ k))).S.metric (-(1 - t)))) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (Real.sqrt (ell y) * Real.exp (-ell y -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t))) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    obtain ⟨s, _, x, hx⟩ := (hancient 0).notFlat
    exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (((U).term 0).S.metric s) x (by norm_num : 0 < 4)
      (((U).term 0).S.rm04 s x) hx⟩
  have hlag : 0 < 1 - t := by linarith
  let f : ℝ → ℝ := fun r => Real.sqrt r * Real.exp (-r -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
  have hf : Continuous f :=
    Real.continuous_sqrt.mul
      (Real.continuous_exp.comp
        ((continuous_id.neg.sub continuous_const).sub continuous_const))
  let density (k : ℕ) (y : F.M) :=
    Real.sqrt (redLength ((U).term (phi (co.φ k))).S 0 p y (1 - t)) *
      redDensity ((U).term (phi (co.φ k))).S 0 p y (1 - t)
  have hDensity (k : ℕ) : Measurable (density k) := by
    have hcost := continuous_redLength_of_ancient ((U).term (phi (co.φ k)))
      (hancient (phi (co.φ k))) p hlag
    change Measurable (fun y => f (redLength ((U).term (phi (co.φ k))).S 0 p y (1 - t)))
    exact (hf.comp hcost).measurable
  have hnonneg (k : ℕ) (y : P.M) :
      0 ≤ redLength ((U).term (phi (co.φ k))).S 0 p (Phi.map (co.φ k) y) (1 - t) := by
    obtain ⟨B, hB⟩ := (hancient (phi (co.φ k))).globalScalarBound
    apply div_nonneg _ (by positivity)
    apply lCost_nonneg_of_scalar_nonneg _ 0 hlag.le
    intro s hs w
    simpa only [zero_sub] using (hB (-s) (by
      rw [Neck.ancientTimeInterval_carrier]
      exact neg_nonpos.mpr hs.1) w).1
  have hellNonneg (y : P.M) : 0 ≤ ell y :=
    ge_of_tendsto (hconv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ y))
      (Eventually.of_forall fun k => hnonneg k y)
  have hdensityConv : TendstoLocallyUniformly
      (fun k y => density k (Phi.map (co.φ k) y)) (fun y => f (ell y)) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_tendsto] at hconv ⊢
    intro x
    have hleft : Tendsto (fun z : ℕ × P.M => ell z.2) (atTop ×ˢ 𝓝 x) (𝓝 (ell x)) :=
      hell.continuousAt.tendsto.comp tendsto_snd
    have hright : Tendsto
        (fun z : ℕ × P.M => redLength ((U).term (phi (co.φ z.1))).S 0 p
          (Phi.map (co.φ z.1) z.2) (1 - t)) (atTop ×ˢ 𝓝 x) (𝓝 (ell x)) :=
      hleft.congr_uniformity (hconv x)
    have hpair := (hf.continuousAt.tendsto.comp hleft).prodMk_nhds
      (hf.continuousAt.tendsto.comp hright)
    exact hpair.mono_right (nhds_le_uniformity (f (ell x)))
  let K : ℝ := max ((1 - t) ^ 2) ((1 / (1 - t)) ^ 2)
  have hK : 0 ≤ K := (sq_nonneg (1 - t)).trans (le_max_left _ _)
  have hcost (i : ℕ) : redLength ((U).term i).S 0 p (q i) (1 - t) ≤ K * A := by
    have hratio := ancient_redLength_le_mul_time_ratio ((U).term i) (hancient i)
      p (q i) zero_lt_one hlag
    simp only [div_one] at hratio
    exact hratio.trans (mul_le_mul_of_nonneg_left (hbase i) hK)
  obtain ⟨C, hC, hbound⟩ := exists_uniform_ancient_sqrt_redLength_mul_redDensity_integral_bound
    (I := I) (a := 1 - t) (b := 1 - t) (B := K * A) hlag le_rfl
  have htime : -(1 - t) = t - 1 := by ring
  have hmass (k : ℕ) :
      (∫⁻ y : ((Y).term (phi (co.φ k))).M, ENNReal.ofReal (density k y)
        ∂riemannianVolumeMeasure (I := I) (M := ((Y).term (phi (co.φ k))).M)
          (((Y).term (phi (co.φ k))).S.metric t)) =
      ∫⁻ y : F.M, ENNReal.ofReal (density k y)
        ∂riemannianVolumeMeasure (I := I) (M := F.M)
          (((U).term (phi (co.φ k))).S.metric (-(1 - t))) := by
    rw [poleEndpointRescaledFlowSeq_metric_eq_shift, htime]
    rfl
  have htail (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ k in atTop,
      (∫⁻ y in (riemannianClosedBallOf (I := I) (M := F.M)
        (((Y).term (phi (co.φ k))).S.metric t) (Phi.map (co.φ k) P.basepoint) r)ᶜ,
        ENNReal.ofReal (density k y)
          ∂riemannianVolumeMeasure (I := I) (M := ((Y).term (phi (co.φ k))).M)
            (((Y).term (phi (co.φ k))).S.metric t)) < ε := by
    obtain ⟨N, hN⟩ := exists_uniform_ancient_sqrt_redLength_mul_redDensity_closedBall_compl_bound
      (I := I) (a := 1 - t) (b := 1 - t) (B := K * A) hlag le_rfl hε
    refine ⟨N, Nat.cast_nonneg N, Eventually.of_forall ?_⟩
    intro k
    have hcenter : Phi.map (co.φ k) P.basepoint = q (phi (co.φ k)) :=
      Phi.basepoint_map (co.φ k)
    rw [hcenter, poleEndpointRescaledFlowSeq_metric_eq_shift, ← htime]
    exact hN ((U).term (phi (co.φ k))) (hancient (phi (co.φ k))) p
      (q (phi (co.φ k))) ⟨le_rfl, le_rfl⟩ (hcost (phi (co.φ k)))
  have hmain := Compactness.Fields.Open.HalfLineMetricConvergenceData.tendsto_lintegral_density_of_ball_tails
    Phi co ht hcomplete P.basepoint density (fun y => f (ell y))
    hDensity (hf.comp hell) hdensityConv hC
    (fun k => (hmass k).le.trans
      (hbound ((U).term (phi (co.φ k))) (hancient (phi (co.φ k))) p
        (q (phi (co.φ k))) ⟨le_rfl, le_rfl⟩ (hcost (phi (co.φ k))))) htail
  refine ⟨hellNonneg, ?_, ?_⟩
  · refine ⟨(hf.comp hell).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
      (fun y => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)))).2
    exact hmain.1.trans_lt hC
  · exact hmain.2.congr' (Eventually.of_forall hmass)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointCutoffResidualLimit.PoleEndpointSelectedWeightedDensityConvergence.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance PoleEndpointCutoffResidualLimit.PoleEndpointSelectedWeightedDensityConvergence.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance PoleEndpointCutoffResidualLimit.PoleEndpointSelectedWeightedDensityConvergence.instIsManifoldRealSomeENatTopM_2 : IsManifold I ∞ F.M := F.smooth
local instance PoleEndpointCutoffResidualLimit.PoleEndpointSelectedWeightedDensityConvergence.instSigmaCompactSpaceM_2 : SigmaCompactSpace F.M := F.sigmaCompact
local instance PoleEndpointCutoffResidualLimit.PoleEndpointSelectedWeightedDensityConvergence.instT2SpaceM_2 : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.tendsto_lintegral_poleEndpoint_sqrt_redLength_mul_redDensity_of_redLength
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {t : ℝ} (ht : t ≤ 0)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf t } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))) :
    let lag : Ici (1 : ℝ) := ⟨1 - t, by change 1 ≤ 1 - t; linarith⟩
    (∀ y, 0 ≤ ell (y, lag)) ∧
    Integrable (fun y => Real.sqrt (ell (y, lag)) * Real.exp (-ell (y, lag) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
      (riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) ∧
    Tendsto (fun k => ∫⁻ y : F.M,
      ENNReal.ofReal (Real.sqrt (redLength ((U).term (phi (co.φ (psi k)))).S 0 p y (1 - t)) *
        redDensity ((U).term (phi (co.φ (psi k)))).S 0 p y (1 - t))
        ∂riemannianVolumeMeasure (I := I) (M := F.M)
          (((U).term (phi (co.φ (psi k)))).S.metric (-(1 - t)))) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (Real.sqrt (ell (y, lag)) * Real.exp (-ell (y, lag) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t))) := by
  dsimp only
  let lag : Ici (1 : ℝ) := ⟨1 - t, by change 1 ≤ 1 - t; linarith⟩
  let co' := co.compSubseq Phi psi hpsi
  have hslice : Continuous (fun y : P.M => (y, lag)) :=
    continuous_id.prodMk continuous_const
  have hell : Continuous (fun y : P.M => ell (y, lag)) := ell.continuous.comp hslice
  have hcost : TendstoLocallyUniformly
      (fun k y => redLength ((U).term (phi (co'.φ k))).S 0 p
        (Phi.map (co'.φ k) y) (1 - t)) (fun y => ell (y, lag)) atTop := by
    simpa only [Function.comp_def, co', Compactness.Fields.Open.HalfLineMetricConvergenceData.compSubseq, lag]
      using hconv.comp (fun y : P.M => (y, lag)) hslice
  have hmain :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.tendsto_lintegral_poleEndpoint_sqrt_redLength_mul_redDensity
      F hcar hreg b hbmem tau q hsigma Phi co' kappa hancient p hbase ht hcomplete
      (fun y => ell (y, lag)) hell hcost
  simpa only [co', Compactness.Fields.Open.HalfLineMetricConvergenceData.compSubseq, Function.comp_apply, lag] using hmain

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointCutoffResidualLimit.PoleEndpointUniformWeightedDensityLimit.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance PoleEndpointCutoffResidualLimit.PoleEndpointUniformWeightedDensityLimit.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance PoleEndpointCutoffResidualLimit.PoleEndpointUniformWeightedDensityLimit.instIsManifoldM : IsManifold I ∞ F.M := F.smooth
local instance PoleEndpointCutoffResidualLimit.PoleEndpointUniformWeightedDensityLimit.instSigmaCompactSpaceM : SigmaCompactSpace F.M := F.sigmaCompact
local instance PoleEndpointCutoffResidualLimit.PoleEndpointUniformWeightedDensityLimit.instT2SpaceM : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_uniform_poleEndpoint_sqrt_redLength_limit_integral_bound
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {a c : ℝ} (ha : 1 ≤ a) (hac : a ≤ c)
    (hcomplete : ∀ s ∈ Icc a c, Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ s : Ici (1 : ℝ), (s : ℝ) ∈ Icc a c →
      (∫⁻ y, ENNReal.ofReal (Real.sqrt (ell (y, s)) * Real.exp (-ell (y, s) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))) ≤ C := by
  let K : ℝ := max (c ^ 2) ((1 / a) ^ 2)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨C, hC, hbound⟩ :=
    exists_uniform_ancient_sqrt_redLength_mul_redDensity_integral_bound
      (I := I) (a := a) (b := c) (B := K * A) ha0 hac
  refine ⟨C, hC, ?_⟩
  intro s hs
  have ht : 1 - (s : ℝ) ≤ 0 := sub_nonpos.mpr s.property
  have hmass := Compactness.Fields.Open.HalfLineMetricConvergenceData.tendsto_lintegral_poleEndpoint_sqrt_redLength_mul_redDensity_of_redLength
    F hcar hreg b hbmem tau q hsigma Phi co kappa hancient p hbase psi hpsi ell hconv
    ht (hcomplete s hs)
  have hlag : (1 : ℝ) - (1 - (s : ℝ)) = (s : ℝ) := by ring
  dsimp only at hmass
  have hmassConv := hmass.2.2
  simp only [hlag] at hmassConv
  apply le_of_tendsto hmassConv
  apply Eventually.of_forall
  intro k
  apply hbound ((U).term (phi (co.φ (psi k)))) (hancient (phi (co.φ (psi k))))
    p (q (phi (co.φ (psi k)))) hs
  exact ancient_redLength_le_uniform_time_ratio
    ((U).term (phi (co.φ (psi k)))) (hancient (phi (co.φ (psi k))))
    p (q (phi (co.φ (psi k)))) ha0 hs (hbase (phi (co.φ (psi k))))

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Distance
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointCutoffResidualLimit.PoleEndpointIntegratedRadialCutoffFlux.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance PoleEndpointCutoffResidualLimit.PoleEndpointIntegratedRadialCutoffFlux.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance PoleEndpointCutoffResidualLimit.PoleEndpointIntegratedRadialCutoffFlux.instIsManifoldRealSomeENatTopM : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_uniform_redDensity_limit_radialDistanceCutoff_flux_lintegral_bound
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {a c : ℝ} (ha : 1 ≤ a) (hac : a ≤ c)
    (hcomplete : ∀ s ∈ Icc a c, Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : P.M,
      ∀ s : Ici (1 : ℝ), (s : ℝ) ∈ Icc a c → ∀ r : ℝ, 0 < r →
        (∫⁻ y, ENNReal.ofReal |Real.exp (-ell (y, s) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
          (co.gInf (1 - s)).inner y
            (gradientFun (co.gInf (1 - s)) (fun x => ell (x, s)) y)
            (gradientFun (co.gInf (1 - s))
              (radialDistanceCutoff (co.gInf (1 - a)) z r) y)|
          ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))) ≤
        ENNReal.ofReal (C / r) := by
  obtain ⟨C, hC, hweight⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_uniform_poleEndpoint_sqrt_redLength_limit_integral_bound
      F hcar hreg b hbmem tau q hsigma Phi co kappa hancient p hbase psi hpsi ell hconv
      ha hac hcomplete
  let K : ℝ := Real.sqrt 3 / Real.sqrt a
  have hK : 0 ≤ K := by positivity
  refine ⟨K * C.toReal, mul_nonneg hK ENNReal.toReal_nonneg, ?_⟩
  intro z s hs r hr
  have hpointConv (x : P.M) : Tendsto
      (fun k => redLength ((U).term (phi (co.φ (psi k)))).S 0 p
        (Phi.map (co.φ (psi k)) x) (s : ℝ)) atTop (𝓝 (ell (x, s))) := by
    have hp := hconv.tendstoLocallyUniformlyOn.tendsto_at
      (a := (x, s)) (mem_univ (x, s))
    exact hp
  have hpoint (y : P.M) :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.abs_redDensity_limit_mul_inner_radialDistanceCutoff_le
      F hcar hreg b hbmem tau q hsigma Phi co kappa hancient p
      (a := a) (s := (s : ℝ)) ha hs.1 psi hpsi.tendsto_atTop
      (fun x => ell (x, s)) hpointConv (hcomplete s hs) z hr y
  have hKR : 0 ≤ K / r := div_nonneg hK hr.le
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal ((K / r) *
        (Real.sqrt (ell (y, s)) * Real.exp (-ell (y, s) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))))
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s)) :=
      lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hpoint y)
    _ = ENNReal.ofReal (K / r) *
        (∫⁻ y, ENNReal.ofReal (Real.sqrt (ell (y, s)) * Real.exp (-ell (y, s) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))) := by
      simp_rw [ENNReal.ofReal_mul hKR]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (K / r) * C := mul_le_mul_right (hweight s hs) _
    _ = ENNReal.ofReal (K / r) * ENNReal.ofReal C.toReal := by
      rw [ENNReal.ofReal_toReal hC.ne]
    _ = ENNReal.ofReal ((K / r) * C.toReal) := (ENNReal.ofReal_mul hKR).symm
    _ = ENNReal.ofReal ((K * C.toReal) / r) := congrArg ENNReal.ofReal (by ring)

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Distance
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointCutoffResidualLimit.instTopologicalSpace : TopologicalSpace F.M := F.topology
local instance PoleEndpointCutoffResidualLimit.instChartedSpace : ChartedSpace H F.M := F.charted
local instance PoleEndpointCutoffResidualLimit.instIsManifold : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_uniform_redDensity_limit_radialDistanceCutoff_flux_integral_bound
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {a c : ℝ} (ha : 1 ≤ a) (hac : a ≤ c)
    (hcomplete : ∀ s ∈ Icc a c, Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : P.M,
      ∀ s : Ici (1 : ℝ), (s : ℝ) ∈ Icc a c → ∀ r : ℝ, 0 < r →
        Integrable (fun y => Real.exp (-ell (y, s) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
          (co.gInf (1 - s)).inner y
            (gradientFun (co.gInf (1 - s)) (fun x => ell (x, s)) y)
            (gradientFun (co.gInf (1 - s))
              (radialDistanceCutoff (co.gInf (1 - a)) z r) y))
          (riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))) ∧
        |∫ y, Real.exp (-ell (y, s) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
          (co.gInf (1 - s)).inner y
            (gradientFun (co.gInf (1 - s)) (fun x => ell (x, s)) y)
            (gradientFun (co.gInf (1 - s))
              (radialDistanceCutoff (co.gInf (1 - a)) z r) y)
          ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))| ≤ C / r := by
  obtain ⟨C, hC, hbound⟩ :=
    co.exists_uniform_redDensity_limit_radialDistanceCutoff_flux_lintegral_bound
      F hcar hreg b hbmem tau q hsigma Phi kappa hancient p hbase psi hpsi ell hconv
      ha hac hcomplete
  refine ⟨C, hC, ?_⟩
  intro z s hs r hr
  let flux : P.M → ℝ := fun y => Real.exp (-ell (y, s) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
          (co.gInf (1 - s)).inner y
            (gradientFun (co.gInf (1 - s)) (fun x => ell (x, s)) y)
            (gradientFun (co.gInf (1 - s))
              (radialDistanceCutoff (co.gInf (1 - a)) z r) y)
  let μ := riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))
  change Integrable flux μ ∧ |∫ y, flux y ∂μ| ≤ C / r
  have hell : Continuous (fun y : P.M => ell (y, s)) :=
    ell.continuous.comp (continuous_id.prodMk continuous_const)
  have hdensity : Measurable (fun y : P.M => Real.exp (-ell (y, s) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))) :=
    (Real.continuous_exp.comp
      ((hell.neg.sub continuous_const).sub continuous_const)).measurable
  have hmeas : AEStronglyMeasurable flux μ := by
    have hm := hdensity.mul (Analysis.Integration.Measure.measurable_inner_gradientFun (co.gInf (1 - s))
      (fun y => ell (y, s)) (radialDistanceCutoff (co.gInf (1 - a)) z r))
    exact hm.aemeasurable.aestronglyMeasurable
  have hlintegral : (∫⁻ y, ENNReal.ofReal |flux y| ∂μ) ≤ ENNReal.ofReal (C / r) :=
    hbound z s hs r hr
  have hintegrable : Integrable flux μ := by
    refine ⟨hmeas, (hasFiniteIntegral_iff_norm flux).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using hlintegral.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hintegrable, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlintegral
  rw [ENNReal.toReal_ofReal (div_nonneg hC hr.le)] at hreal
  have hnorm := norm_integral_le_lintegral_norm (μ := μ) flux
  rw [Real.norm_eq_abs] at hnorm
  exact hnorm.trans hreal

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Distance
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance instTopology : TopologicalSpace F.M := F.topology
local instance instCharted : ChartedSpace H F.M := F.charted
local instance instSmooth : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

namespace HalfLineMetricConvergenceData

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.continuousOn_chartGramMatrix_time_sub
    {X : Compactness.Foundations.PointedFlowSeq (I := I)} (Phi : Compactness.Foundations.PointedCGHMaps X P phi)
    {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcarrier : Iic (0 : ℝ) ⊆ X.D.carrier) {a c : ℝ} (ha : 1 ≤ a)
    (alpha : P.M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun v : Ioo a c × P.M =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (co.gInf (1 - (v.1 : ℝ))) alpha v.2 i j)
      (univ ×ˢ (chartAt H alpha).source) := by
  have hc := Compactness.Fields.Open.HalfLineMetricConvergenceData.continuousOn_chartGramMatrix
    (I := I) (X := X) (P := P) (phi := phi) Phi
    (R := R) (bf := bf) (hsrc := hsrc) (htgt := htgt) co hcarrier alpha i j
  have hmap : Continuous (fun v : Ioo a c × P.M => (1 - (v.1 : ℝ), v.2)) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  have hmaps : MapsTo (fun v : Ioo a c × P.M => (1 - (v.1 : ℝ), v.2))
      (univ ×ˢ (chartAt H alpha).source)
      (Iic (0 : ℝ) ×ˢ (chartAt H alpha).source) := by
    intro v hv
    exact ⟨sub_nonpos.mpr (ha.trans v.1.property.1.le), hv.2⟩
  have hcomp := ContinuousOn.comp'
    (g := fun q : ℝ × P.M =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (co.gInf q.1) alpha q.2 i j)
    (f := fun v : Ioo a c × P.M => (1 - (v.1 : ℝ), v.2))
    (s := univ ×ˢ (chartAt H alpha).source)
    (t := Iic (0 : ℝ) ×ˢ (chartAt H alpha).source)
    hc hmap.continuousOn hmaps
  exact hcomp

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_integral_gaussian_gradient_pairing
    {a c : ℝ} (ha : 1 ≤ a) (qref : SmoothRiemannianMetric I P.M)
    (G : Ioo a c → SmoothRiemannianMetric I P.M)
    (ell : C(P.M × Ici (1 : ℝ), ℝ)) (cutoff : P.M → ℝ) (hcutoff : Continuous cutoff)
    (hgram : ∀ (alpha : P.M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun v : Ioo a c × P.M =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (G v.1) alpha v.2 i j)
        (univ ×ˢ (chartAt H alpha).source)) (C : ℝ)
    (hbound : ∀ s : Ioo a c,
      ∫ y, |Real.exp (-ell (y, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ))) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
        (G s).inner y (gradientFun (G s)
          (fun x => ell (x, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ)))) y)
          (gradientFun (G s) cutoff y)|
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (G s) ≤ C) :
    let f : Ioo a c → P.M → ℝ := fun s y =>
      ell (y, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ)))
    let w : Ioo a c × P.M → ℝ := fun v => Real.exp (-f v.1 v.2 -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (v.1 : ℝ) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
    let flux : Ioo a c → P.M → ℝ := fun s y =>
      w (s, y) * (G s).inner y (gradientFun (G s) (f s) y)
        (gradientFun (G s) cutoff y)
    Integrable (fun s => ∫ y, flux s y
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (G s)) volume ∧
      |∫ s : Ioo a c, ∫ y, flux s y
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (G s)| ≤
        C * volume.real (univ : Set (Ioo a c)) := by
  intro f w flux
  have hf : Continuous (Function.uncurry f) :=
    ell.continuous.comp (continuous_snd.prodMk
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _))
  have hh : Continuous (Function.uncurry (fun _ : Ioo a c => cutoff)) :=
    hcutoff.comp continuous_snd
  have hw : Continuous w := by
    have hlog : Continuous (fun v : Ioo a c × P.M => Real.log (v.1 : ℝ)) :=
      (continuous_subtype_val.comp continuous_fst).log (fun v =>
        ne_of_gt (zero_lt_one.trans_le (ha.trans v.1.property.1.le)))
    exact Real.continuous_exp.comp
      ((hf.neg.sub (continuous_const.mul hlog)).sub continuous_const)
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology P.M := ChartedSpace.secondCountable_of_sigmaCompact H P.M
  let : IsFiniteMeasure (volume : Measure (Ioo a c)) := ⟨by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Ioo.nullMeasurableSet]
    exact measure_Ioo_lt_top⟩
  obtain ⟨hi, hb⟩ := integrable_integral_mul_inner_gradientFun_family
    qref G volume f (fun _ => cutoff) w hf hh hgram hw.aestronglyMeasurable
    (integrable_const C) (Eventually.of_forall hbound)
  have hconst : (∫ _ : Ioo a c, C) = C * volume.real (univ : Set (Ioo a c)) := by
    rw [integral_const, smul_eq_mul, mul_comm]
  rw [hconst] at hb
  exact ⟨hi, hb⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_uniform_redDensity_limit_radialDistanceCutoff_time_integral_bound
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {a c : ℝ} (ha : 1 ≤ a) (hac : a ≤ c)
    (hcomplete : ∀ s ∈ Icc a c, Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : P.M, ∀ r : ℝ, 0 < r →
      let flux := fun (s : Ioo a c) (y : P.M) =>
        Real.exp (-ell (y, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ))) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
        (co.gInf (1 - (s : ℝ))).inner y
          (gradientFun (co.gInf (1 - (s : ℝ)))
            (fun x => ell (x, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ)))) y)
          (gradientFun (co.gInf (1 - (s : ℝ)))
            (radialDistanceCutoff (co.gInf (1 - a)) z r) y)
      (∀ s, Integrable (flux s)
        (riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - (s : ℝ))))) ∧
      Integrable (fun s : Ioo a c => ∫ y, flux s y
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - (s : ℝ)))) volume ∧
      |∫ s : Ioo a c, ∫ y, flux s y
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - (s : ℝ)))| ≤
        (C / r) * volume.real (univ : Set (Ioo a c)) := by
  obtain ⟨C, hC, hlintegral⟩ :=
    co.exists_uniform_redDensity_limit_radialDistanceCutoff_flux_lintegral_bound
      F hcar hreg b hbmem tau q hsigma Phi kappa hancient p hbase psi hpsi ell hconv
      ha hac hcomplete
  obtain ⟨_, _, hspatial⟩ :=
    co.exists_uniform_redDensity_limit_radialDistanceCutoff_flux_integral_bound
      F hcar hreg b hbmem tau q hsigma Phi kappa hancient p hbase psi hpsi ell hconv
      ha hac hcomplete
  refine ⟨C, hC, ?_⟩
  intro z r hr
  let G : Ioo a c → SmoothRiemannianMetric I P.M := fun s => co.gInf (1 - (s : ℝ))
  let f : Ioo a c → P.M → ℝ := fun s y =>
    ell (y, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ)))
  let w : Ioo a c × P.M → ℝ := fun v => Real.exp (-f v.1 v.2 -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (v.1 : ℝ) -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
  let cutoff := radialDistanceCutoff (co.gInf (1 - a)) z r
  let flux : Ioo a c → P.M → ℝ := fun s y =>
    w (s, y) * (G s).inner y (gradientFun (G s) (f s) y)
      (gradientFun (G s) cutoff y)
  change (∀ s, Integrable (flux s) (riemannianVolumeMeasure (I := I) (M := P.M) (G s))) ∧
    Integrable (fun s => ∫ y, flux s y
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (G s)) volume ∧
    |∫ s : Ioo a c, ∫ y, flux s y
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (G s)| ≤
      (C / r) * volume.real (univ : Set (Ioo a c))
  have hfi (s : Ioo a c) : Integrable (flux s)
      (riemannianVolumeMeasure (I := I) (M := P.M) (G s)) :=
    (hspatial z ⟨(s : ℝ), ha.trans s.property.1.le⟩
      ⟨s.property.1.le, s.property.2.le⟩ r hr).1
  have hnorm (s : Ioo a c) :
      (∫ y, |flux s y| ∂riemannianVolumeMeasure (I := I) (M := P.M) (G s)) ≤ C / r := by
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hlintegral z ⟨(s : ℝ), ha.trans s.property.1.le⟩
        ⟨s.property.1.le, s.property.2.le⟩ r hr)
    rw [ENNReal.toReal_ofReal (div_nonneg hC hr.le)] at hb
    have heq := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y => abs_nonneg (flux s y)) (hfi s).abs.aestronglyMeasurable
    exact heq.trans_le hb
  let : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace I P.M
  have hcutoff : Continuous cutoff :=
    continuous_radialDistanceCutoff (co.gInf (1 - a)) z hr
  have hgram : ∀ (alpha : P.M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun v : Ioo a c × P.M =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (G v.1) alpha v.2 i j)
        (univ ×ˢ (chartAt H alpha).source) :=
    fun alpha i j => Compactness.Fields.Open.HalfLineMetricConvergenceData.continuousOn_chartGramMatrix_time_sub (htgt := htgt) Phi co
      (fun _ ht => ht) ha alpha i j
  exact ⟨hfi, Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_integral_gaussian_gradient_pairing ha
    (co.gInf (1 - a)) G ell cutoff hcutoff hgram (C / r) hnorm⟩

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Distance
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointCutoffResidualLimit.instTopologicalSpaceFlow : TopologicalSpace F.M := F.topology
local instance PoleEndpointCutoffResidualLimit.instChartedSpaceFlow : ChartedSpace H F.M := F.charted
local instance PoleEndpointCutoffResidualLimit.instIsManifoldFlow : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.tendsto_integral_mul_redDensity_limit_radialDistanceCutoff_flux
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {a c : ℝ} (ha : 1 ≤ a) (hac : a ≤ c)
    (hcomplete : ∀ s ∈ Icc a c, Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    (z : P.M) (eta : Ioo a c → ℝ) (heta : AEStronglyMeasurable eta volume)
    {K : ℝ} (hetabound : ∀ᵐ s ∂volume, |eta s| ≤ K)
    {ι : Type*} {l : Filter ι} {radii : ι → ℝ} (hradii : Tendsto radii l atTop) :
    let flux := fun (r : ℝ) (s : Ioo a c) (y : P.M) =>
        Real.exp (-ell (y, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ))) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
        (co.gInf (1 - (s : ℝ))).inner y
          (gradientFun (co.gInf (1 - (s : ℝ)))
            (fun x => ell (x, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ)))) y)
          (gradientFun (co.gInf (1 - (s : ℝ)))
            (radialDistanceCutoff (co.gInf (1 - a)) z r) y)
    Tendsto (fun i => ∫ s : Ioo a c, eta s *
      ∫ y, flux (radii i) s y
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - (s : ℝ)))) l (𝓝 0) := by
  intro flux
  obtain ⟨_, _, htime⟩ :=
    co.exists_uniform_redDensity_limit_radialDistanceCutoff_time_integral_bound (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi kappa hancient p hbase psi hpsi ell hconv
      ha hac hcomplete
  obtain ⟨C, _, hspatial⟩ :=
    co.exists_uniform_redDensity_limit_radialDistanceCutoff_flux_integral_bound
      F hcar hreg b hbmem tau q hsigma Phi kappa hancient p hbase psi hpsi ell hconv
      ha hac hcomplete
  let innerFlux : ℝ → Ioo a c → ℝ := fun r s => ∫ y, flux r s y
    ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - (s : ℝ)))
  have hF (r : ℝ) (hr : 0 < r) : Integrable (innerFlux r) volume :=
    (htime z r hr).2.1
  have hb (r : ℝ) (hr : 0 < r) : ∀ᵐ s ∂volume, |innerFlux r s| ≤ C / r := by
    filter_upwards [] with s
    exact (hspatial z ⟨(s : ℝ), ha.trans s.property.1.le⟩
      ⟨s.property.1.le, s.property.2.le⟩ r hr).2
  let : IsFiniteMeasure (volume : Measure (Ioo a c)) := ⟨by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Ioo.nullMeasurableSet]
    exact measure_Ioo_lt_top⟩
  exact tendsto_integral_mul_of_uniform_abs_bound_div hF hb heta hetabound hradii

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Distance
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointCutoffResidualLimit.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance PoleEndpointCutoffResidualLimit.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance PoleEndpointCutoffResidualLimit.instIsManifoldM : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

namespace HalfLineMetricConvergenceData

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_deriv_and_integral_eq_zero_of_tsupport
    {η : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hη : ContDiff ℝ 1 η) (hηsupp : tsupport η ⊆ Ioo a c) :
    Integrable (deriv η) (volume.restrict (Ioc a c)) ∧
      (∫ t in Ioc a c, deriv η t) = 0 ∧
      Integrable (fun t : Ioo a c => deriv η (t : ℝ)) ∧
      (∫ t : Ioo a c, deriv η (t : ℝ)) = 0 := by
  have hηa : η a = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ha => (lt_irrefl a) (hηsupp ha).1)
  have hηc : η c = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hc => (lt_irrefl c) (hηsupp hc).2)
  have hD : IntervalIntegrable (deriv η) volume a c :=
    hη.continuous_deriv_one.intervalIntegrable a c
  have hDIoc : IntegrableOn (deriv η) (Ioc a c) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mp hD
  have hDIoo : IntegrableOn (deriv η) (Ioo a c) volume :=
    hDIoc.mono_set Ioo_subset_Ioc_self
  have hzero : (∫ t in Ioc a c, deriv η t) = 0 := by
    rw [← intervalIntegral.integral_of_le hac,
      intervalIntegral.integral_deriv_eq_sub (fun _ _ => hη.differentiable one_ne_zero _) hD,
      hηa, hηc, sub_self]
  have hDsub : Integrable (fun t : Ioo a c => deriv η (t : ℝ)) := by
    exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mp hDIoo
  refine ⟨hDIoc, hzero, hDsub, ?_⟩
  calc
    (∫ t : Ioo a c, deriv η (t : ℝ)) = ∫ t in Ioo a c, deriv η t :=
      integral_subtype measurableSet_Ioo (deriv η)
    _ = ∫ t in Ioc a c, deriv η t := integral_Ioc_eq_integral_Ioo.symm
    _ = 0 := hzero

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_integral_time_transport {a c : ℝ}
    (f : ℝ → ℝ) (fI : Ioo a c → ℝ)
    (hmatch : ∀ t : Ioo a c, fI t = f (t : ℝ)) :
    (Integrable f (volume.restrict (Ioc a c)) ↔ Integrable fI volume) ∧
      (∫ t in Ioc a c, f t) = ∫ t : Ioo a c, fI t := by
  have hfun : fI = (fun t : Ioo a c => f (t : ℝ)) := funext hmatch
  subst fI
  constructor
  · rw [← restrict_Ioo_eq_restrict_Ioc]
    exact integrableOn_iff_comap_subtypeVal measurableSet_Ioo
  · rw [integral_Ioc_eq_integral_Ioo]
    exact (integral_subtype measurableSet_Ioo f).symm

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.tendsto_integral_poleEndpoint_radialDistanceCutoff_residual_of_const_mass
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {a c : ℝ} (ha : 1 ≤ a) (hac : a ≤ c)
    (hcomplete : ∀ s ∈ Icc a c, Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    (ellG : P.M × ℝ → ℝ)
    (hagree : ∀ (s : Ioo a c) (x : P.M),
      ellG (x, (s : ℝ)) = ell (x, ⟨(s : ℝ), ha.trans s.property.1.le⟩))
    (m : ℝ)
    (hmass : ∀ᵐ s : Ioo a c, (∫ y,
      Real.exp (-ell (y, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ))) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - (s : ℝ)))) = m)
    (z : P.M) (eta : ℝ → ℝ) (heta : ContDiff ℝ 1 eta)
    (hetasupp : tsupport eta ⊆ Ioo a c)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {radii : ι → ℝ} (hradii : Tendsto radii l atTop) :
    let residual := fun (i : ι) (s : ℝ) (y : P.M) =>
      Real.exp (-ellG (y, s) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log s -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
        (deriv (fun t => eta t * radialDistanceCutoff (co.gInf (1 - a)) z (radii i) y) s +
          (co.gInf (1 - s)).inner y
            (gradientFun (co.gInf (1 - s)) (fun x => ellG (x, s)) y)
            (gradientFun (co.gInf (1 - s))
              (fun x => eta s * radialDistanceCutoff (co.gInf (1 - a)) z (radii i) x) y))
    Tendsto (fun i => ∫ s in Ioc a c, ∫ y, residual i s y
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))) l (𝓝 0) ∧
      ∀ᶠ i in l,
        (∀ᵐ s ∂volume.restrict (Ioc a c), Integrable (residual i s)
          (riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s)))) ∧
        Integrable (fun s => ∫ y, residual i s y
          ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s)))
          (volume.restrict (Ioc a c)) := by
  intro residual
  let _ : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace I P.M
  let _ : IsFiniteMeasure (volume : Measure (Ioo a c)) := ⟨by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Ioo.nullMeasurableSet]
    exact measure_Ioo_lt_top⟩
  let μ : Measure ℝ := volume.restrict (Ioc a c)
  let g : ℝ → SmoothRiemannianMetric I P.M := fun s => co.gInf (1 - s)
  let ν : ℝ → Measure P.M := fun s => riemannianVolumeMeasure (I := I) (M := P.M) (g s)
  let w : ℝ × P.M → ℝ := fun v => Real.exp (-ellG (v.2, v.1) -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log v.1 -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
  let X : ℝ → (y : P.M) → TangentSpace I y :=
    fun s => gradientFun (g s) (fun x => ellG (x, s))
  let χ : ι → P.M → ℝ := fun i => radialDistanceCutoff (co.gInf (1 - a)) z (radii i)
  let ellS : Ioo a c → P.M → ℝ := fun s y =>
    ell (y, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ)))
  let u : Ioo a c → P.M → ℝ := fun s y => Real.exp (-ellS s y -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
  let flux : ι → Ioo a c → P.M → ℝ := fun i s y =>
    u s y * (g s).inner y (gradientFun (g s) (ellS s) y) (gradientFun (g s) (χ i) y)
  have hw (s : Ioo a c) : (fun y => w ((s : ℝ), y)) = u s := by
    funext y
    dsimp only [w, u, ellS]
    rw [hagree s y]
  have hw_apply (s : Ioo a c) (y : P.M) : w ((s : ℝ), y) = u s y :=
    congrFun (hw s) y
  have hX (s : Ioo a c) : X s = gradientFun (g s) (ellS s) := by
    have hslices : (fun y => ellG (y, (s : ℝ))) = ellS s := funext (hagree s)
    dsimp only [X]
    rw [hslices]
  have hflux (i : ι) (s : Ioo a c) :
      (fun y => w ((s : ℝ), y) * (g s).inner y (X s y) (gradientFun (g s) (χ i) y)) =
        flux i s := by
    change (fun y => (fun x => w ((s : ℝ), x)) y *
      (g s).inner y (X s y) (gradientFun (g s) (χ i) y)) = _
    rw [hw s, hX s]
  have hu (s : Ioo a c) : Integrable (u s) (ν s) :=
    co.integrable_poleEndpoint_redDensity_of_redLength F hcar hreg b hbmem tau q hsigma
      Phi kappa hancient p hbase psi hpsi ell hconv
      (ha.trans s.property.1.le) (hcomplete s ⟨s.property.1.le, s.property.2.le⟩)
  have hwSpatial : ∀ᵐ s ∂μ, Integrable (fun y => w (s, y)) (ν s) := by
    dsimp only [μ]
    rw [← restrict_Ioo_eq_restrict_Ioc]
    apply (ae_restrict_iff_subtype measurableSet_Ioo).2
    exact Eventually.of_forall fun s => by rw [hw s]; exact hu s
  have hwnonneg : ∀ᵐ s ∂μ, ∀ᵐ y ∂ν s, 0 ≤ w (s, y) :=
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Real.exp_nonneg _
  have hwMass : ∀ᵐ s ∂μ, (∫ y, w (s, y) ∂ν s) = m := by
    dsimp only [μ]
    rw [← restrict_Ioo_eq_restrict_Ioc]
    apply (ae_restrict_iff_subtype measurableSet_Ioo).2
    filter_upwards [hmass] with s hs
    rw [hw s]
    exact hs
  have hpos : ∀ᶠ i in l, 0 < radii i := hradii.eventually (eventually_gt_atTop 0)
  have hχmeas : ∀ᶠ i in l, Measurable (χ i) := hpos.mono fun i hi =>
    (continuous_radialDistanceCutoff (co.gInf (1 - a)) z hi).measurable
  have hχbound : ∀ᶠ i in l, ∀ y, ‖χ i y‖ ≤ 1 := hpos.mono fun i hi y => by
    change ‖max 0 (1 - (riemannianEDistOf (co.gInf (1 - a)) z y).toReal / radii i)‖ ≤ 1
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one
      (sub_le_self 1 (div_nonneg ENNReal.toReal_nonneg hi.le))
  have hχone : ∀ y, Tendsto (fun i => χ i y) l (𝓝 1) :=
    tendsto_radialDistanceCutoff (co.gInf (1 - a)) z hradii
  obtain ⟨hD, hDzero, _, _⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_deriv_and_integral_eq_zero_of_tsupport hac heta hetasupp
  obtain ⟨tmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hac) heta.continuous.norm.continuousOn
  let K : ℝ := ‖eta tmax‖
  have hetaBound : ∀ᵐ s : Ioo a c, |eta (s : ℝ)| ≤ K := Eventually.of_forall fun s => by
    exact hmax ⟨s.property.1.le, s.property.2.le⟩
  have hetaNormBound : ∀ᵐ s : Ioo a c, ‖eta (s : ℝ)‖ ≤ K := hetaBound
  have hetaMeas : AEStronglyMeasurable (fun s : Ioo a c => eta (s : ℝ)) volume :=
    (heta.continuous.comp continuous_subtype_val).aestronglyMeasurable
  have hmassMeas : ∀ᶠ i in l,
      AEStronglyMeasurable (fun s => ∫ y, χ i y * w (s, y) ∂ν s) μ := by
    filter_upwards [hpos, hχbound] with i hi hbi
    have hmI : AEStronglyMeasurable (fun s : Ioo a c => ∫ y, χ i y * u s y ∂ν s) volume :=
      co.aestronglyMeasurable_integral_radialDistanceCutoff_mul_exp (htgt := htgt) Phi
        (fun _ ht => ht) ha volume ell z hi
    have hbI : ∀ᵐ s : Ioo a c, ‖∫ y, χ i y * u s y ∂ν s‖ ≤ m := by
      filter_upwards [hmass] with s hms
      have hnormmass : (∫ y, ‖u s y‖ ∂ν s) = m := by
        calc
          (∫ y, ‖u s y‖ ∂ν s) = ∫ y, u s y ∂ν s := by
            apply integral_congr_ae
            exact Eventually.of_forall fun y => Real.norm_of_nonneg (Real.exp_nonneg _)
          _ = m := hms
      rw [← hnormmass]
      apply norm_integral_le_of_norm_le (hu s).norm
      exact Eventually.of_forall fun y => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hbi y)
    have hmInt : Integrable (fun s : Ioo a c => ∫ y, χ i y * u s y ∂ν s) volume :=
      Integrable.of_bound hmI m hbI
    have htr := Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_integral_time_transport
      (fun s => ∫ y, χ i y * w (s, y) ∂ν s)
      (fun s : Ioo a c => ∫ y, χ i y * u s y ∂ν s)
      (fun s => by simp_rw [hw_apply s])
    exact (htr.1.mpr hmInt).aestronglyMeasurable
  obtain ⟨_, _, hfluxInt⟩ :=
    co.exists_uniform_redDensity_limit_radialDistanceCutoff_time_integral_bound (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi kappa hancient p hbase psi hpsi ell hconv
      ha hac hcomplete
  have hfluxSpatial : ∀ᶠ i in l, ∀ᵐ s ∂μ,
      Integrable (fun y => eta s *
        (w (s, y) * (g s).inner y (X s y) (gradientFun (g s) (χ i) y))) (ν s) := by
    filter_upwards [hpos] with i hi
    dsimp only [μ]
    rw [← restrict_Ioo_eq_restrict_Ioc]
    apply (ae_restrict_iff_subtype measurableSet_Ioo).2
    apply Eventually.of_forall
    intro s
    have hfi : Integrable (flux i s) (ν s) := (hfluxInt z (radii i) hi).1 s
    have hscaled := hfi.const_mul (eta s)
    simpa only [← hflux i s] using hscaled
  have hfluxTime : ∀ᶠ i in l, Integrable (fun s => eta s *
      (∫ y, w (s, y) * (g s).inner y (X s y) (gradientFun (g s) (χ i) y) ∂ν s)) μ := by
    filter_upwards [hpos] with i hi
    have hfi : Integrable (fun s : Ioo a c => ∫ y, flux i s y ∂ν s) volume :=
      (hfluxInt z (radii i) hi).2.1
    have hweighted := hfi.bdd_mul hetaMeas hetaNormBound
    exact (Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_integral_time_transport
      (fun s => eta s * (∫ y, w (s, y) *
        (g s).inner y (X s y) (gradientFun (g s) (χ i) y) ∂ν s))
      (fun s : Ioo a c => eta s * ∫ y, flux i s y ∂ν s)
      (fun s => by rw [hflux i s])).1.mpr hweighted
  have hfluxLimI := co.tendsto_integral_mul_redDensity_limit_radialDistanceCutoff_flux (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi kappa hancient p hbase psi hpsi ell hconv
    ha hac hcomplete z (fun s : Ioo a c => eta (s : ℝ))
    hetaMeas hetaBound hradii
  have hfluxLim : Tendsto (fun i => ∫ s, eta s *
      (∫ y, w (s, y) * (g s).inner y (X s y) (gradientFun (g s) (χ i) y) ∂ν s) ∂μ)
      l (𝓝 0) := by
    have heq : (fun i => ∫ s, eta s *
        (∫ y, w (s, y) * (g s).inner y (X s y) (gradientFun (g s) (χ i) y) ∂ν s) ∂μ) =
        (fun i => ∫ s : Ioo a c, eta s * ∫ y, flux i s y ∂ν s) := by
      funext i
      exact (Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_integral_time_transport
        (fun s => eta s * (∫ y, w (s, y) *
          (g s).inner y (X s y) (gradientFun (g s) (χ i) y) ∂ν s))
        (fun s : Ioo a c => eta s * ∫ y, flux i s y ∂ν s)
        (fun s => by rw [hflux i s])).2
    rw [heq]
    exact hfluxLimI
  have hmain :=
    Analysis.Parabolic.WeakEquation.integrable_and_tendsto_integral_integral_parabolic_test_residual_prod_zero_of_const_mass
    μ ν g w X eta χ hχmeas hχbound hχone hwSpatial hwnonneg m hwMass
    hD hDzero hmassMeas hfluxSpatial hfluxTime hfluxLim
  exact ⟨hmain.2, hmain.1⟩

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end
