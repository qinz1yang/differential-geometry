module

public import DifferentialGeometry.Analysis.Integration.Integral.ExponentialDistortion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.TraceCorollaries
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientNonflatness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedDensityMeasurability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedLengthMultiplicativeComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedVolumeConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceMass
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointFractionalDensityBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleRescaledReducedLength
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.MeasureTheory.Group.Arithmetic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section


namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.IsAncientKappaSolution

open Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} {F : PointedFlowData.{u, uE, uH} (I := I) D}

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_rmNormSq_ne_zero_at_of_negative
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {b : ℝ} (hb : b < 0) :
    ∃ x : F.M, F.rmNormSq (I := I) b x ≠ 0 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨t, htb, ht, y, hy⟩ := exists_rmNormSq_ne_zero_before hF b
  let _ : NeZero (Module.finrank ℝ E) :=
    ⟨finrank_ne_zero_of_normSq0S_ne_zero (I := I) (F.S.metric t) y
      (by decide : 0 < 4) (F.S.rm04 t y) hy⟩
  let _ : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
  have hsqrt_t : 0 < Real.sqrt (F.rmNormSq (I := I) t y) := by
    apply Real.sqrt_pos.2
    exact lt_of_le_of_ne
      (by
        simpa only [PointedFlowData.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
          normSq0S_nonneg (I := I) (F.S.metric t) y 4 (F.S.rm04 t y))
      (Ne.symm hy)
  have hscalar_t : 0 < F.S.scalar t y := by
    have hbound := hF.rmNorm_le_scalar t ht y
    by_contra h
    have hnonpos : (Module.finrank ℝ E : ℝ) ^ 2 * F.S.scalar t y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt h)
    exact (not_lt_of_ge (hbound.trans hnonpos)) hsqrt_t
  have hcomplete : ∀ s ∈ D.regular,
      RiemannianMetricComplete (I := I) (F.S.metric s) := by
    intro s hs
    exact ⟨hF.complete s (D.regular_subset hs)⟩
  obtain ⟨K, hK⟩ := hF.exists_rmNormSq_le
  have hcurv : ∀ a c : ℝ, Icc a c ⊆ D.regular →
      ∃ C : ℝ, ∀ s ∈ Icc a c, ∀ z : F.M,
        normSq0S (I := I) (F.S.metric s) z 4 (F.S.rm04 s z) ≤ C := by
    intro a c hslab
    exact ⟨K, fun s hs z => hK s (D.regular_subset (hslab hs)) z⟩
  have hR : ∀ s ∈ D.regular, ∀ z : F.M,
      metricAlgebraicCurvatureTensorAt (I := I) (F.S.metric s) z ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    intro s hs z
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c v w
    simpa only [algebraicCurvatureOperatorQuadraticEval,
      metricAlgebraicCurvatureTensorAt, tensor04StandardAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
      metricRm04_apply] using hF.nonnegativeCurvatureOperator s
      (D.regular_subset hs) z n c v w
  have hIic : Iic b ⊆ D.regular := by
    intro s hs
    simpa only [hF.regular_eq, mem_Iio] using hs.trans_lt hb
  have hscalar_b : 0 < F.S.scalar b y := by
    have hmono := hamilton_ancient_scalar_two_time (I := I) F.S F.isSolution
      hcomplete hcurv hR htb.le hIic y
    exact lt_of_lt_of_le hscalar_t hmono
  refine ⟨y, ?_⟩
  intro hzero
  have hbound := scalar_abs_le_rm (I := I) (M := F.M)
    (F.S.metric b) y
  have hz : normSq0S (I := I) (F.S.metric b) y 4
      (metricRm04At (I := I) (F.S.metric b) y) = 0 := hzero
  rw [hz, Real.sqrt_zero, mul_zero] at hbound
  have habs : |F.S.scalar b y| = 0 := le_antisymm hbound (abs_nonneg _)
  exact (ne_of_gt hscalar_b) (abs_eq_zero.mp habs)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.IsAncientKappaSolution

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointOriginalMass.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointOriginalMass.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointOriginalMass.instIsManifoldRealSomeENatTopM : IsManifold I ∞ F.M := F.smooth
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointOriginalMass.instT2SpaceM : T2Space F.M := F.t2
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointOriginalMass.instSigmaCompactSpaceM : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] in
private theorem volume_scale_inv_coefficient {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (Real.sqrt s⁻¹) ^ Module.finrank ℝ E =
      ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * Real.log s)) := by
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) _]
  congr 1
  rw [← Real.exp_log (pow_pos (Real.sqrt_pos.mpr (inv_pos.mpr hs)) _),
    Real.log_pow, Real.log_sqrt (inv_nonneg.mpr hs.le), Real.log_inv]
  congr 1
  ring

theorem poleEndpoint_lintegral_original_redLength
    (hcar : DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier = Iic 0) (hreg : DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular = Iio 0)
    (b : ℝ) (hbmem : b ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier)
    (tau : ℕ → ℝ) (q : ℕ → F.M)
    (hsigma : ∀ i, 0 < tau i + b) (i : ℕ) (p : F.M) :
    let Y := poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
    let c : ℝ := Real.exp
      (((Module.finrank ℝ E : ℝ) / 2) * (Real.log (tau i + b) - Real.log (tau i)))
    ENNReal.ofReal (c * Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))) *
      (∫⁻ x : F.M, ENNReal.ofReal (Real.exp (-redLength F.S 0 p x (tau i)))
        ∂riemannianVolumeMeasure (I := I) (M := F.M) ((Y.term i).S.metric 0)) =
      intrinsicReducedVolume F.S 0 p (tau i) := by
  dsimp only
  rw [poleEndpointRescaledFlowSeq_volume_zero F hcar hreg b hbmem tau q hsigma i,
    lintegral_smul_measure, smul_eq_mul, volume_scale_inv_coefficient (hsigma i)]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hcoeff :
      Real.exp (((Module.finrank ℝ E : ℝ) / 2) *
        (Real.log (tau i + b) - Real.log (tau i))) *
        Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
        Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * Real.log (tau i + b)) =
      Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * Real.log (tau i) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hcoeff]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold intrinsicReducedVolume
  rw [zero_sub]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  unfold redLength
  ring

theorem poleEndpoint_lintegral_pole_redLength
    (hcar : DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier = Iic 0) (hreg : DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular = Iio 0)
    (b : ℝ) (hbmem : b ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier)
    (tau : ℕ → ℝ) (q : ℕ → F.M)
    (hsigma : ∀ i, 0 < tau i + b) (i : ℕ) (p : F.M) :
    let U := poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
    let Y := poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
    ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))) *
      (∫⁻ x : F.M, ENNReal.ofReal (Real.exp (-redLength (U.term i).S 0 p x 1))
        ∂riemannianVolumeMeasure (I := I) (M := F.M) ((Y.term i).S.metric 0)) =
      intrinsicReducedVolume F.S b p (tau i + b) := by
  dsimp only
  simp_rw [poleRescaledFlowSeq_redLength_one F hcar hreg b hbmem tau q hsigma i p]
  rw [poleEndpointRescaledFlowSeq_volume_zero F hcar hreg b hbmem tau q hsigma i,
    lintegral_smul_measure, smul_eq_mul, volume_scale_inv_coefficient (hsigma i)]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold intrinsicReducedVolume
  rw [show b - (tau i + b) = -tau i by ring]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  unfold redLength
  ring

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.AncientPotentialMeasurability.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance instChartedSpaceAncientPotentialMeasurability : ChartedSpace H F.M := F.charted
local instance instIsManifoldAncientPotentialMeasurability : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
local instance instMeasurableSpaceAncientPotentialMeasurability : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

theorem measurable_exp_neg_redLength
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {T tau : ℝ} (hT : T ≤ 0) (htau : 0 < tau) (p : F.M) :
    Measurable (fun x => Real.exp (-redLength F.S T p x tau)) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hden := ancient_measurable_redDensity F hF hT htau p
  have heq : (fun x => Real.exp (-redLength F.S T p x tau)) = fun x =>
      redDensity F.S T p x tau * Real.exp
        (((Module.finrank ℝ E : ℝ) / 2) * Real.log tau +
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) := by
    funext x
    rw [redDensity, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact hden.mul_const _

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointPotentialIntegrability.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointPotentialIntegrability.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointPotentialIntegrability.instIsManifoldRealSomeENatTopM : IsManifold I ∞ F.M := F.smooth
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointPotentialIntegrability.instT2SpaceM : T2Space F.M := F.t2
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointPotentialIntegrability.instSigmaCompactSpaceM : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

theorem poleEndpoint_exp_redLength_integrable
    (hdim : 2 ≤ Module.finrank ℝ E) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) {b : ℝ} (hb : b < 0)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop)
    (q : ℕ → F.M) (hsigma : ∀ i, 0 < tau i + b)
    (p : F.M) {A : ℝ}
    (hancient : ∀ i, IsAncientKappaSolution kappa
      ((poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma).term i))
    (hbase : ∀ i, redLength
      ((poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma).term i).S
      0 p (q i) 1 ≤ A) :
    let U := poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma
    let Y := poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma
    (∀ i, Integrable (fun x : F.M => Real.exp (-redLength (U.term i).S 0 p x 1))
      (riemannianVolumeMeasure (I := I) (M := F.M) ((Y.term i).S.metric 0))) ∧
    ∀ᶠ i in atTop, Integrable (fun x : F.M => Real.exp (-redLength F.S 0 p x (tau i)))
      (riemannianVolumeMeasure (I := I) (M := F.M) ((Y.term i).S.metric 0)) := by
  dsimp only
  let U := poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma
  let Y := poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma
  let mu (i : ℕ) : Measure F.M :=
    riemannianVolumeMeasure (I := I) (M := F.M) ((Y.term i).S.metric 0)
  let g (i : ℕ) (x : F.M) := redLength (U.term i).S 0 p x 1
  have hgEq (i : ℕ) (x : F.M) : g i x = redLength F.S b p x (tau i + b) :=
    poleRescaledFlowSeq_redLength_one F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma i p x
  have hg0 (i : ℕ) (x : F.M) : 0 ≤ g i x := by
    rw [hgEq]
    obtain ⟨R, hR⟩ := hF.globalScalarBound
    exact div_nonneg (lCost_nonneg_of_scalar_nonneg F.S b (hsigma i).le
      (fun s hs z => (hR _ ((sub_le_self b hs.1).trans hb.le) z).1) p x) (by positivity)
  obtain ⟨C, hC, hQ⟩ := exists_poleEndpoint_lintegral_exp_neg_redLength_quarter_bound
    F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma p hancient hbase
  have hquarter (i : ℕ) : Integrable (fun x => Real.exp (-(g i x / 4))) (mu i) := by
    have hmeas : Measurable (fun x => Real.exp (-(g i x / 4))) := by
      have h := (measurable_exp_neg_redLength F hF hb.le (hsigma i) p).log
      have heq : (fun x => Real.exp (-(g i x / 4))) = fun x =>
          Real.exp (Real.log (Real.exp (-redLength F.S b p x (tau i + b))) / 4) := by
        funext x
        rw [Real.log_exp, hgEq, neg_div]
      rw [heq]
      exact (h.div_const 4).exp
    apply (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.exp_pos _).le)).mp
    exact ne_top_of_le_ne_top hC.ne (by simpa only [g, mu, neg_div] using hQ i)
  constructor
  · intro i
    apply (hquarter i).mono'
      (by
        have heq : (fun x => Real.exp (-g i x)) =
            (fun x => Real.exp (-redLength F.S b p x (tau i + b))) := by
          funext x
          rw [hgEq]
        rw [heq]
        exact (measurable_exp_neg_redLength F hF hb.le (hsigma i) p).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.mpr (by linarith [hg0 i x])
  · obtain ⟨D, T, _, _, hcompare⟩ := exists_ancientKappa_redLength_baseTime_mul_add_bounds
      F hdim hF (d := -b) (neg_pos.mpr hb) (delta := 1) zero_lt_one
    filter_upwards [hescape.eventually_gt_atTop T] with i hi
    let e : ℝ := D / Real.sqrt (tau i)
    apply ((hquarter i).const_mul (Real.exp (e / 2))).mono'
      (measurable_exp_neg_redLength F hF le_rfl (htau i) p).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
    have h := (hcompare (tau i) hi p x).1
    have h' : g i x ≤ 2 * redLength F.S 0 p x (tau i) + e := by
      simpa only [hgEq, e, neg_neg, sub_neg_eq_add, one_add_one_eq_two] using h
    apply Real.exp_le_exp.mpr
    linarith [hg0 i x]

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointPotentialMassComparison.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointPotentialMassComparison.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointPotentialMassComparison.instIsManifoldRealSomeENatTopM : IsManifold I ∞ F.M := F.smooth
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointPotentialMassComparison.instT2SpaceM : T2Space F.M := F.t2
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMassLimit.PoleEndpointPotentialMassComparison.instSigmaCompactSpaceM : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

private theorem measurable_redLength_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {T tau : ℝ} (hT : T ≤ 0) (htau : 0 < tau) (p : F.M) :
    Measurable (fun x => redLength F.S T p x tau) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hden := ancient_measurable_redDensity F hF hT htau p
  have hlog := hden.log
  have heq : (fun x => redLength F.S T p x tau) = fun x =>
      -Real.log (redDensity F.S T p x tau) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi) := by
    funext x
    rw [redDensity, Real.log_exp]
    ring
  rw [heq]
  exact (hlog.neg.sub measurable_const).sub measurable_const

theorem poleEndpoint_integral_exp_redLength_sub_tendsto_zero
    (hdim : 2 ≤ Module.finrank ℝ E) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) {b : ℝ} (hb : b < 0)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop)
    (q : ℕ → F.M) (hsigma : ∀ i, 0 < tau i + b)
    (p : F.M) {A : ℝ}
    (hancient : ∀ i, IsAncientKappaSolution kappa
      ((poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma).term i))
    (hbase : ∀ i, redLength
      ((poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma).term i).S
      0 p (q i) 1 ≤ A) :
    let U := poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma
    let Y := poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma
    Tendsto (fun i =>
      (∫ x : F.M, Real.exp (-redLength F.S 0 p x (tau i))
        ∂riemannianVolumeMeasure (I := I) (M := F.M) ((Y.term i).S.metric 0)) -
      ∫ x : F.M, Real.exp (-redLength (U.term i).S 0 p x 1)
        ∂riemannianVolumeMeasure (I := I) (M := F.M) ((Y.term i).S.metric 0))
      atTop (𝓝 0) := by
  dsimp only
  let U := poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma
  let Y := poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma
  let mu (i : ℕ) : Measure F.M :=
    riemannianVolumeMeasure (I := I) (M := F.M) ((Y.term i).S.metric 0)
  let f (i : ℕ) (x : F.M) := redLength F.S 0 p x (tau i)
  let g (i : ℕ) (x : F.M) := redLength (U.term i).S 0 p x 1
  have hgEq (i : ℕ) (x : F.M) : g i x = redLength F.S b p x (tau i + b) :=
    poleRescaledFlowSeq_redLength_one F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma i p x
  obtain ⟨C, hC, hquarter⟩ := exists_poleEndpoint_lintegral_exp_neg_redLength_quarter_bound
    F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma p hancient hbase
  have hCeq : ENNReal.ofReal C.toReal = C := ENNReal.ofReal_toReal hC.ne
  apply DifferentialGeometry.Analysis.Integration.Integral.tendsto_integral_exp_neg_sub_integral_exp_neg_zero
    mu f g (C := C.toReal)
  · exact Eventually.of_forall fun i =>
      (measurable_redLength_of_ancient F hF le_rfl (htau i) p).aemeasurable
  · apply Eventually.of_forall
    intro i
    have heq : g i = fun x => redLength F.S b p x (tau i + b) := funext (hgEq i)
    rw [heq]
    exact (measurable_redLength_of_ancient F hF hb.le (hsigma i) p).aemeasurable
  · exact Eventually.of_forall fun i => Eventually.of_forall fun x => by
      obtain ⟨R, hR⟩ := hF.globalScalarBound
      exact div_nonneg (lCost_nonneg_of_scalar_nonneg F.S 0 (htau i).le
        (fun s hs z => (hR _ ((sub_le_self 0 hs.1).trans le_rfl) z).1) p x) (by positivity)
  · exact Eventually.of_forall fun i => Eventually.of_forall fun x => by
      rw [hgEq]
      obtain ⟨R, hR⟩ := hF.globalScalarBound
      exact div_nonneg (lCost_nonneg_of_scalar_nonneg F.S b (hsigma i).le
        (fun s hs z => (hR _ ((sub_le_self b hs.1).trans hb.le) z).1) p x) (by positivity)
  · apply Eventually.of_forall
    intro i
    rw [hCeq]
    simpa only [mu, g, neg_div] using hquarter i
  · intro delta hdelta
    obtain ⟨D, T, hD, _, hcompare⟩ :=
      exists_ancientKappa_redLength_baseTime_mul_add_bounds F hdim hF
        (d := -b) (neg_pos.mpr hb) hdelta
    let e (i : ℕ) := D / Real.sqrt (tau i)
    have he : Tendsto e atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hescape)
      simpa only [e, div_eq_mul_inv, mul_zero, Function.comp_def] using h.const_mul D
    have hpair : ∀ᶠ i in atTop, ∀ x : F.M,
        f i x ≤ (1 + delta) * g i x + e i ∧
        g i x ≤ (1 + delta) * f i x + e i := by
      filter_upwards [hescape.eventually_gt_atTop T] with i hi x
      have h := hcompare (tau i) hi p x
      simpa only [f, hgEq, e, neg_neg, sub_neg_eq_add] using And.intro h.2 h.1
    refine ⟨e, he, Eventually.of_forall (fun i => div_nonneg hD (Real.sqrt_nonneg _)), ?_, ?_⟩
    · exact hpair.mono fun i hi => Eventually.of_forall fun x => (hi x).1
    · exact hpair.mono fun i hi => Eventually.of_forall fun x => (hi x).2

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance PoleEndpointMassLimit.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleEndpointMassLimit : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointMassLimit : IsManifold I ∞ F.M := F.smooth
local instance PoleEndpointMassLimit.instT2SpaceM : T2Space F.M := F.t2
local instance PoleEndpointMassLimit.instSigmaCompactSpaceM : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] in
private theorem tendsto_normalization_ratio
    {b : ℝ} {tau : ℕ → ℝ} (htau : Tendsto tau atTop atTop) :
    Tendsto (fun i => Real.exp (((Module.finrank ℝ E : ℝ) / 2) *
      (Real.log (tau i + b) - Real.log (tau i)))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun i => b / tau i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htau
  have hratio : Tendsto (fun i => (tau i + b) / tau i) atTop (𝓝 1) := by
    have hone : Tendsto (fun i => (1 : ℝ) + b / tau i) atTop (𝓝 (1 : ℝ)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds.add hinv : Tendsto (fun i => (1 : ℝ) + b / tau i)
          atTop (𝓝 ((1 : ℝ) + 0)))
    apply hone.congr'
    filter_upwards [htau.eventually_gt_atTop 0] with i hi
    rw [add_div, div_self hi.ne']
  have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
  have h := Real.continuous_exp.continuousAt.tendsto.comp
    (hlog.const_mul ((Module.finrank ℝ E : ℝ) / 2))
  have h' : Tendsto (fun i => Real.exp (((Module.finrank ℝ E : ℝ) / 2) *
      Real.log ((tau i + b) / tau i))) atTop (𝓝 1) := by
    simpa only [Real.log_one, mul_zero, Real.exp_zero, Function.comp_def] using h
  apply h'.congr'
  filter_upwards [htau.eventually_gt_atTop (max 0 (-b))] with i hi
  have hpos : 0 < tau i := lt_of_le_of_lt (le_max_left _ _) hi
  have hsigma : 0 < tau i + b := by
    have h := lt_of_le_of_lt (le_max_right 0 (-b)) hi
    linarith
  rw [Real.log_div hsigma.ne' hpos.ne']

private theorem asymptoticReducedVolume_pole_eq_of_ancient
    (hdim : 2 ≤ Module.finrank ℝ E) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) {b : ℝ} (hb : b < 0)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop)
    (q : ℕ → F.M) (hsigma : ∀ i, 0 < tau i + b)
    (p : F.M) {A : ℝ}
    (hancient : ∀ i, IsAncientKappaSolution kappa
      ((poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma).term i))
    (hbase : ∀ i, redLength
      ((poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma).term i).S
      0 p (q i) 1 ≤ A) :
    asymptoticReducedVolume F.S b p = asymptoticReducedVolume F.S 0 p := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let U := poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma
  let Y := poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma
  let mu (i : ℕ) : Measure F.M :=
    riemannianVolumeMeasure (I := I) (M := F.M) ((Y.term i).S.metric 0)
  let V0 (i : ℕ) : ℝ := ∫ x : F.M, Real.exp (-redLength F.S 0 p x (tau i)) ∂mu i
  let Vb (i : ℕ) : ℝ := ∫ x : F.M, Real.exp (-redLength (U.term i).S 0 p x 1) ∂mu i
  let k0 : ℝ := Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
  let c (i : ℕ) : ℝ := Real.exp (((Module.finrank ℝ E : ℝ) / 2) *
    (Real.log (tau i + b) - Real.log (tau i)))
  have hk0 : 0 < k0 := Real.exp_pos _
  have hmonoB : AntitoneOn (intrinsicReducedVolume F.S b p) (Ioi 0) :=
    ancient_reducedVolume_antitone_of_regular_base F hF p hb
  have hmono0 : AntitoneOn (intrinsicReducedVolume F.S 0 p) (Ioi 0) :=
    ancient_reducedVolume_antitone F hF p
  have hsigmaTop : Tendsto (fun i => tau i + b) atTop atTop := by
    apply tendsto_atTop.mpr
    intro R
    filter_upwards [hescape.eventually_ge_atTop (R - b)] with i hi
    linarith
  have hmassB : Tendsto (fun i => intrinsicReducedVolume F.S b p (tau i + b))
      atTop (𝓝 (asymptoticReducedVolume F.S b p)) := by
    simpa only [mul_one] using intrinsicReducedVolume_tendsto_mul_atTop_of_antitone
      F.S b p hmonoB hsigma hsigmaTop (a := 1) zero_lt_one
  have hmass0 : Tendsto (fun i => intrinsicReducedVolume F.S 0 p (tau i))
      atTop (𝓝 (asymptoticReducedVolume F.S 0 p)) := by
    simpa only [mul_one] using intrinsicReducedVolume_tendsto_mul_atTop_of_antitone
      F.S 0 p hmono0 htau hescape (a := 1) zero_lt_one
  obtain ⟨hIntB, hInt0⟩ := poleEndpoint_exp_redLength_integrable
    F hdim hF hb tau htau hescape q hsigma p hancient hbase
  have hfiniteIntegral :
      (∫⁻ x : F.M, ENNReal.ofReal (Real.exp (-redLength (U.term 0).S 0 p x 1))
        ∂mu 0) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (hIntB 0).aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.exp_pos _).le)).mpr (hIntB 0)
  have hmassSliceFinite : intrinsicReducedVolume F.S b p (tau 0 + b) ≠ ⊤ := by
    have hraw := poleEndpoint_lintegral_pole_redLength F hF.carrier_eq hF.regular_eq
      b hb.le tau q hsigma 0 p
    rw [← hraw]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfiniteIntegral
  have hmassFinite : asymptoticReducedVolume F.S b p ≠ ⊤ :=
    ne_top_of_le_ne_top hmassSliceFinite
      (iInf_le (fun t : Ioi (0 : ℝ) => intrinsicReducedVolume F.S b p t)
        ⟨tau 0 + b, hsigma 0⟩)
  have hmassBReal := (ENNReal.continuousAt_toReal hmassFinite).tendsto.comp hmassB
  have hBreal (i : ℕ) : k0 * Vb i = (intrinsicReducedVolume F.S b p (tau i + b)).toReal := by
    have hraw := poleEndpoint_lintegral_pole_redLength F hF.carrier_eq hF.regular_eq
      b hb.le tau q hsigma i p
    have hcast := congrArg ENNReal.toReal hraw
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk0.le] at hcast
    have hbochner : Vb i = (∫⁻ x : F.M,
        ENNReal.ofReal (Real.exp (-redLength (U.term i).S 0 p x 1)) ∂mu i).toReal := by
      apply integral_eq_lintegral_of_nonneg_ae
      · exact Eventually.of_forall fun x => (Real.exp_pos _).le
      · with_unfolding_all exact (hIntB i).aestronglyMeasurable
    change k0 * Vb i = _
    change k0 * (∫⁻ x : F.M, ENNReal.ofReal
      (Real.exp (-redLength (U.term i).S 0 p x 1)) ∂mu i).toReal = _ at hcast
    with_unfolding_all rw [← hbochner] at hcast
    exact hcast
  have hVb : Tendsto Vb atTop (𝓝 ((asymptoticReducedVolume F.S b p).toReal / k0)) := by
    have h := hmassBReal.div_const k0
    apply h.congr
    intro i
    simp only [Function.comp_apply]
    rw [← hBreal i]
    exact mul_div_cancel_left₀ (Vb i) hk0.ne'
  have hdiff : Tendsto (fun i => V0 i - Vb i) atTop (𝓝 0) :=
    poleEndpoint_integral_exp_redLength_sub_tendsto_zero
      F hdim hF hb tau htau hescape q hsigma p hancient hbase
  have hV0 : Tendsto V0 atTop (𝓝 ((asymptoticReducedVolume F.S b p).toReal / k0)) := by
    have h := hdiff.add hVb
    simpa only [sub_add_cancel, zero_add] using h
  have hc : Tendsto c atTop (𝓝 1) := tendsto_normalization_ratio (E := E) hescape
  have hscaled : Tendsto (fun i => c i * k0 * V0 i)
      atTop (𝓝 (asymptoticReducedVolume F.S b p).toReal) := by
    have h := (hc.mul_const k0).mul hV0
    have hcancel : k0 * ((asymptoticReducedVolume F.S b p).toReal / k0) =
        (asymptoticReducedVolume F.S b p).toReal :=
      mul_div_cancel₀ _ hk0.ne'
    simpa only [one_mul, hcancel] using h
  have hscaledENN := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hscaled
  have hscaledTarget : ENNReal.ofReal (asymptoticReducedVolume F.S b p).toReal =
      asymptoticReducedVolume F.S b p := ENNReal.ofReal_toReal hmassFinite
  rw [hscaledTarget] at hscaledENN
  have heq : ∀ᶠ i in atTop,
      ENNReal.ofReal (c i * k0 * V0 i) = intrinsicReducedVolume F.S 0 p (tau i) := by
    filter_upwards [hInt0] with i hi
    change ENNReal.ofReal (c i * k0 * (∫ x : F.M,
      Real.exp (-redLength F.S 0 p x (tau i)) ∂mu i)) = _
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hk0.le),
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (Real.exp_pos _).le)]
    exact poleEndpoint_lintegral_original_redLength F hF.carrier_eq hF.regular_eq
      b hb.le tau q hsigma i p
  exact tendsto_nhds_unique (hscaledENN.congr' heq) hmass0

private theorem asymptoticReducedVolume_eq_terminal_of_nonflat_pole
    (hdim : 2 ≤ Module.finrank ℝ E) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) {b : ℝ} (hb : b < 0)
    (x : F.M)
    (hx : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (F.S.metric b) x 4 (F.S.rm04 b x) ≠ 0)
    (p : F.M) :
    asymptoticReducedVolume F.S b p = asymptoticReducedVolume F.S 0 p := by
  let tau : ℕ → ℝ := fun i => (i : ℝ) + 1 - b
  have htau (i : ℕ) : 0 < tau i := by
    dsimp only [tau]
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have hsigma (i : ℕ) : 0 < tau i + b := by
    dsimp only [tau]
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have hescape : Tendsto tau atTop atTop := by
    apply tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    dsimp only [tau]
    linarith
  classical
  choose q hq using fun i => exists_redLength_le_half_finrank_of_ancient_of_neg
    F hF p hb (hsigma i)
  have hancient (i : ℕ) : IsAncientKappaSolution kappa
      ((poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma).term i) :=
    isAncientKappaSolution_curvatureNormalizedFlow_of_rmNormSq_ne_zero
      F hF b (tau i + b)⁻¹ (inv_pos.mpr (hsigma i)) hb.le (q i) le_rfl x hx
  have hbase (i : ℕ) : redLength
      ((poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma).term i).S
      0 p (q i) 1 ≤ (Module.finrank ℝ E : ℝ) / 2 := by
    rw [poleRescaledFlowSeq_redLength_one F hF.carrier_eq hF.regular_eq b hb.le tau q hsigma]
    exact hq i
  exact asymptoticReducedVolume_pole_eq_of_ancient
    F hdim hF hb tau htau hescape q hsigma p hancient hbase

theorem asymptoticReducedVolume_eq_terminal_of_negative
    (hdim : 2 ≤ Module.finrank ℝ E) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) {b : ℝ} (hb : b < 0) (p : F.M) :
    asymptoticReducedVolume F.S b p = asymptoticReducedVolume F.S 0 p := by
  obtain ⟨x, hx⟩ := hF.exists_rmNormSq_ne_zero_at_of_negative hb
  exact asymptoticReducedVolume_eq_terminal_of_nonflat_pole F hdim hF hb x hx p

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
