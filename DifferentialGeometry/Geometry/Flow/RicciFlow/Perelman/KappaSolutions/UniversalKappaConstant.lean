module

public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinkerNormalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NoncompactShrinkerMassClassification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NormalizedKLimMetricControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RoundBackwardSpaceForm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalKappaConstant.Defs
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMass
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section


open _root_.Bundle Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance collapsedBallTopology : TopologicalSpace F.M := F.topology
local instance collapsedBallCharted : ChartedSpace H F.M := F.charted
local instance collapsedBallSmooth : IsManifold I ∞ F.M := F.smooth
local instance collapsedBallC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance collapsedBallT2 : T2Space F.M := F.t2
local instance collapsedBallSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem curvature_controlled_point_scalar_le
    (hdim : Module.finrank ℝ E = 3) {r : ℝ} (hr : 0 < r) (x : F.M)
    (hcontrol : r ^ 4 * F.rmNormSq (I := I) 0 x ≤ 1) : F.S.scalar 0 x ≤ 9 / r ^ 2 := by
  have hcontrol' : r ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (F.S.metric 0) x 4
      (metricRm04At (I := I) (F.S.metric 0) x) ≤ 1 := by
    simpa only [PointedFlowData.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, metricRm04_apply] using hcontrol
  have hscalar := scalar_abs_le_div_sq_of_rm_bound (I := I) (F.S.metric 0) x
    (ne_of_gt hr) hcontrol'
  have hdim' : (Module.finrank ℝ E : ℝ) = 3 := by exact_mod_cast hdim
  rw [hdim'] at hscalar
  norm_num at hscalar
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
    (le_abs_self (metricScalarAt (I := I) (F.S.metric 0) x)).trans hscalar

private theorem ancientKappaThree_controlledBall_scalar_bound
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p : F.M) {r : ℝ} (hr : 0 < r)
    (hcontrol : ∀ x ∈ riemannianBallOf (F.S.metric 0) p r,
      r ^ 4 * F.rmNormSq (I := I) 0 x ≤ 1)
    {t : ℝ} (ht : t ≤ 0) {x : F.M} (hx : x ∈ riemannianBallOf (F.S.metric 0) p r) :
    0 ≤ F.S.scalar t x ∧ F.S.scalar t x ≤ 9 / r ^ 2 := by
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  refine ⟨(hC t ht x).1, ?_⟩
  exact ((ancientKappaThree_toKLim F hF hdim).scalar_le_terminal ht x).trans
    (curvature_controlled_point_scalar_le F hdim hr x (hcontrol x hx))

private theorem ancientKappaThree_controlledBall_backward_volume
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p : F.M) {r theta : ℝ} (hr : 0 < r) (htheta : 0 < theta)
    (hcontrol : ∀ x ∈ riemannianBallOf (F.S.metric 0) p r,
      r ^ 4 * F.rmNormSq (I := I) 0 x ≤ 1) :
    riemannianBallOf (F.S.metric (-(theta * r ^ 2))) p r ⊆
        riemannianBallOf (F.S.metric 0) p r ∧
    riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-(theta * r ^ 2)))
        (riemannianBallOf (F.S.metric (-(theta * r ^ 2))) p r) ≤
      ENNReal.ofReal (Real.exp ((27 / 2 : ℝ) * theta)) *
        riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric 0)
          (riemannianBallOf (F.S.metric 0) p r) := by
  have hK := ancientKappaThree_toKLim F hF hdim
  have htime : -(theta * r ^ 2) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hballs : riemannianBallOf (F.S.metric (-(theta * r ^ 2))) p r ⊆
      riemannianBallOf (F.S.metric 0) p r := by
    intro x hx
    exact (hK.edist_le htime le_rfl p x).trans_lt hx
  refine ⟨hballs, ?_⟩
  have hQ : Real.sqrt (Real.exp (9 * theta) ^ Module.finrank ℝ E) =
      Real.exp ((27 / 2 : ℝ) * theta) := by
    rw [hdim]
    have hsq : Real.exp ((27 / 2 : ℝ) * theta) ^ 2 = Real.exp (9 * theta) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hopen : MeasurableSet (riemannianBallOf (F.S.metric 0) p r) :=
    (isOpen_lt (continuous_riemannianEDist (F.S.metric 0) p) continuous_const).measurableSet
  have hmetric : ∀ x ∈ riemannianBallOf (F.S.metric 0) p r,
      ∀ v : TangentSpace I x,
        (F.S.metric (-(theta * r ^ 2))).inner x v v ≤
          Real.exp (9 * theta) * (F.S.metric 0).inner x v v := by
    intro x hx v
    have h := hK.metric_inner_le_exp_terminal_bound htime x
      (curvature_controlled_point_scalar_le F hdim hr x (hcontrol x hx)) v
    have heq : (9 / r ^ 2) * (-(-(theta * r ^ 2))) = 9 * theta := by
      field_simp [hr.ne']
    simpa only [heq] using h
  have hvolume := riemannianVolumeMeasure_le_on (F.S.metric 0)
    (F.S.metric (-(theta * r ^ 2))) hopen (Real.exp_pos (9 * theta)) hmetric
  rw [hQ] at hvolume
  exact (measure_mono hballs).trans hvolume

private theorem ancientKappaThree_controlledBall_pole_reducedCost
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p : F.M) {r theta : ℝ} (hr : 0 < r) (htheta : 0 < theta)
    (hcontrol : ∀ x ∈ riemannianBallOf (F.S.metric 0) p r,
      r ^ 4 * F.rmNormSq (I := I) 0 x ≤ 1) :
    lCost F.S 0 p p (theta * r ^ 2) / (2 * Real.sqrt (theta * r ^ 2)) ≤ 3 * theta := by
  have htau : 0 < theta * r ^ 2 := by positivity
  have hp : p ∈ riemannianBallOf (F.S.metric 0) p r := by
    change riemannianEDistOf (F.S.metric 0) p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hscalar : ∀ s ∈ Icc 0 (theta * r ^ 2), ∀ x : F.M, 0 ≤ F.S.scalar (0 - s) x := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    intro s hs x
    exact (hC (0 - s) (by change 0 - s ≤ 0; linarith [hs.1]) x).1
  have hbound : ∀ s ∈ Icc 0 (theta * r ^ 2), F.S.scalar (0 - s) p ≤ 9 / r ^ 2 := by
    intro s hs
    exact (ancientKappaThree_controlledBall_scalar_bound F hF hdim p hr hcontrol
      (by linarith [hs.1]) hp).2
  have hcontinuous : ContinuousOn (fun s : ℝ => F.S.scalar (0 - s) p) (Icc 0 (theta * r ^ 2)) := by
    have hmaps : MapsTo (fun s : ℝ => (0 - s, p)) (Icc 0 (theta * r ^ 2))
        (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier ×ˢ univ) := by
      intro s hs
      exact ⟨by change 0 - s ≤ 0; linarith [hs.1], mem_univ p⟩
    have h := F.isSolution.scalarCont.comp
      (((continuous_const.sub continuous_id).prodMk continuous_const).continuousOn)
      hmaps
    simpa only [Function.comp_def, Pi.sub_apply, id_eq] using h
  have h := reducedCost_at_pole_le F.S 0 htau hscalar p hbound hcontinuous
  convert h using 1
  field_simp [hr.ne']
  ring

end

section

open DifferentialGeometry.Analysis.Integration

open _root_.Bundle Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

private theorem reduced_volume_scale_factor {r theta : ℝ} (hr : 0 < r) (htheta : 0 < theta) :
    (4 * Real.pi * (theta * r ^ 2)) ^ (-(3 / 2 : ℝ)) * r ^ 3 =
      (4 * Real.pi * theta) ^ (-(3 / 2 : ℝ)) := by
  have hmul : 4 * Real.pi * (theta * r ^ 2) = (4 * Real.pi * theta) * r ^ 2 := by ring
  rw [hmul, Real.mul_rpow (by positivity) (sq_nonneg r)]
  have hpower : (r ^ 2) ^ (-(3 / 2 : ℝ)) = (r ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    change r ^ ((2 : ℝ) * (-(3 / 2 : ℝ))) = (r ^ 3)⁻¹
    have hexponent : (2 : ℝ) * (-(3 / 2 : ℝ)) = -(3 : ℝ) := by norm_num
    rw [hexponent, Real.rpow_neg hr.le, Real.rpow_ofNat]
  rw [hpower, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hr.ne'), mul_one]

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance collapsedReducedTopology : TopologicalSpace F.M := F.topology
local instance collapsedReducedCharted : ChartedSpace H F.M := F.charted
local instance collapsedReducedSmooth : IsManifold I ∞ F.M := F.smooth
local instance collapsedReducedC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance collapsedReducedT2 : T2Space F.M := F.t2
local instance collapsedReducedTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle
local instance collapsedReducedSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

private theorem ancientKappaThree_collapsedBall_reducedVolume_upper
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p : F.M) {r v theta : ℝ} (hr : 0 < r) (hv : 0 < v) (htheta : 0 < theta)
    (hcontrol : ∀ x ∈ riemannianBallOf (F.S.metric 0) p r,
      r ^ 4 * F.rmNormSq (I := I) 0 x ≤ 1)
    (hvolume : riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric 0)
      (riemannianBallOf (F.S.metric 0) p r) < ENNReal.ofReal (v * r ^ 3)) :
    intrinsicReducedVolume F.S 0 p (theta * r ^ 2) ≤
      ENNReal.ofReal ((4 * Real.pi * theta) ^ (-(3 / 2 : ℝ)) *
        Real.exp ((27 / 2 : ℝ) * theta) * v + collapsedReducedVolumeTail (27 / 2) theta) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ : ConnectedSpace F.M := hF.connected
  let tau := theta * r ^ 2
  have htau : 0 < tau := by dsimp only [tau]; positivity
  have htime : -tau ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by change -tau ≤ 0; linarith
  let L := F.atTime (I := I) (-tau)
  let _ : TopologicalSpace L.M := L.topology
  let P := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.properMetricOn L (hF.complete (-tau) htime) hF.connected
  let m : MetricSpace F.M := P.ms.replaceTopology (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.ProperMetricOn.top_eq L P).symm
  let _ : MetricSpace F.M := m
  let d : F.M → ℝ := fun x => dist p x
  let ell : F.M → ℝ := fun x => lCost F.S 0 p x tau / (2 * Real.sqrt tau)
  let A : ℝ := (4 * Real.pi * tau) ^ (-(3 / 2 : ℝ))
  let B : ℝ := 1 + (27 / 2 : ℝ) * theta / 3
  let mu := riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-tau))
  have hd (x : F.M) : riemannianEDistOf (F.S.metric (-tau)) p x = ENNReal.ofReal (d x) := by
    have h := P.realizes p x
    change riemannianEDistOf (F.S.metric (-tau)) p x = ENNReal.ofReal (d x) at h
    exact h
  have hballs (R : ℝ) : {x | d x < R} = riemannianBallOf (F.S.metric (-tau)) p R := by
    ext x
    change d x < R ↔ riemannianEDistOf (F.S.metric (-tau)) p x < ENNReal.ofReal R
    rw [hd x, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (dist_nonneg : 0 ≤ d x)]
  have hnonneg : ∀ x, 0 ≤ ell x := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    intro x
    apply div_nonneg (lCost_nonneg_of_scalar_nonneg F.S 0 htau.le _ p x) (by positivity)
    intro s hs y
    exact (hC (0 - s) (by change 0 - s ≤ 0; linarith [hs.1]) y).1
  have hcoercive : ∀ x, collapsedVolumeChi * (d x) ^ 2 / (theta * r ^ 2) - B ≤ ell x := by
    intro x
    have h := ancientKappaThree_reducedCost_two_point F hF hdim p x htau
    rw [hd x, ENNReal.toReal_ofReal (dist_nonneg : 0 ≤ d x)] at h
    have hp := ancientKappaThree_controlledBall_pole_reducedCost F hF hdim p hr htheta hcontrol
    dsimp only [B, ell, tau] at h ⊢
    linarith
  have hinner : mu {x | d x < r} ≤ ENNReal.ofReal
      ((Real.exp ((27 / 2 : ℝ) * theta) * v) * r ^ 3) := by
    rw [hballs]
    have h := (ancientKappaThree_controlledBall_backward_volume F hF hdim p hr htheta hcontrol).2
    apply h.trans
    have h' := mul_le_mul_of_nonneg_left hvolume.le
      (bot_le : (0 : ENNReal) ≤ ENNReal.ofReal (Real.exp ((27 / 2 : ℝ) * theta)))
    simpa only [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc] using h'
  have hRic : RicciBoundedBelow (I := I) (F.S.metric (-tau)) 0 := by
    intro x v
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (F.S.metric (-tau)) x).mpr
    intro n c a b
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hF.nonnegativeCurvatureOperator (-tau) htime x n c a b
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.metric (-tau)) :=
    ⟨hF.complete (-tau) htime⟩
  have houter : ∀ j : ℕ, mu {x | d x < r * ((j : ℝ) + 2)} ≤
      ENNReal.ofReal ((4 * Real.pi / 3) * ((j : ℝ) + 2) ^ 3 * r ^ 3) := by
    intro j
    rw [hballs]
    have h := (DifferentialGeometry.Geometry.Comparison.Volume.riemannianBallOf_volume_bishop_nonnegative
      (F.S.metric (-tau)) hcomplete hRic p).2 (r * ((j : ℝ) + 2)) (by positivity)
    have homega : DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 = ENNReal.ofReal (4 * Real.pi / 3) := by
      simp only [DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume, EuclideanSpace.volume_ball_fin_three,
        _root_.ENNReal.ofReal_one, one_pow, one_mul, mul_comm Real.pi 4]
    rw [hdim, homega, ← ENNReal.ofReal_mul (by positivity)] at h
    convert h using 1
    congr 1
    ring
  have hgauss := gaussian_lintegral_le_inner_add_cubic_tail mu d ell hr htheta
    (A := A) (B := B) (v := Real.exp ((27 / 2 : ℝ) * theta) * v) (W := 4 * Real.pi / 3)
    (by dsimp only [A]; positivity) (by positivity : 0 ≤ 4 * Real.pi / 3)
    hnonneg hcoercive hinner houter
  have hdensity : intrinsicReducedVolume F.S 0 p tau =
      ∫⁻ x, ENNReal.ofReal (A * Real.exp (-ell x)) ∂mu := by
    unfold intrinsicReducedVolume
    simp only [zero_sub, hdim]
    apply lintegral_congr
    intro x
    dsimp only [A, ell]
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add,
      Real.log_mul (by positivity : (4 * Real.pi : ℝ) ≠ 0) htau.ne']
    congr 2
    ring
  rw [← hdensity] at hgauss
  have hscale : A * r ^ 3 = (4 * Real.pi * theta) ^ (-(3 / 2 : ℝ)) :=
    reduced_volume_scale_factor hr htheta
  have hfirst : A * (Real.exp ((27 / 2 : ℝ) * theta) * v) * r ^ 3 =
      (4 * Real.pi * theta) ^ (-(3 / 2 : ℝ)) * Real.exp ((27 / 2 : ℝ) * theta) * v := by
    calc
      _ = (A * r ^ 3) * Real.exp ((27 / 2 : ℝ) * theta) * v := by ring
      _ = _ := by rw [hscale]
  have htail : A * Real.exp B * (4 * Real.pi / 3) * r ^ 3 *
      (∑' j : ℕ, ((j : ℝ) + 2) ^ 3 *
        Real.exp (-collapsedVolumeChi * ((j : ℝ) + 1) ^ 2 / theta)) =
      collapsedReducedVolumeTail (27 / 2) theta := by
    unfold collapsedReducedVolumeTail
    calc
      _ = Real.exp B * (A * r ^ 3) * (4 * Real.pi / 3) *
          (∑' j : ℕ, ((j : ℝ) + 2) ^ 3 *
            Real.exp (-collapsedVolumeChi * ((j : ℝ) + 1) ^ 2 / theta)) := by ring
      _ = _ := by rw [hscale]
  rw [hfirst, htail, ← ENNReal.ofReal_add (by positivity)
    (collapsedReducedVolumeTail_nonneg (27 / 2) htheta)] at hgauss
  exact hgauss

end

section

open scoped EuclideanSpace

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance universalVolumeTopology : TopologicalSpace F.M := F.topology
local instance universalVolumeCharted : ChartedSpace H F.M := F.charted
local instance universalVolumeSmooth : IsManifold I ∞ F.M := F.smooth
local instance universalVolumeC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance universalVolumeT2 : T2Space F.M := F.t2
local instance universalVolumeSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem ancientKappaThree_reducedVolume_lower
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F) (p : F.M)
    {tau0 : ℝ} (htau0 : 0 < tau0) :
    ENNReal.ofReal (Real.exp (-1)) ≤ intrinsicReducedVolume F.S 0 p tau0 := by
  let tau : ℕ → ℝ := fun i => (i : ℝ) + 1
  have htau : ∀ i, 0 < tau i := fun i => by dsimp only [tau]; positivity
  have hescape : Tendsto tau atTop atTop := by
    apply tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    dsimp only [tau]
    linarith
  obtain ⟨q, L, phi, hphi, _hcenters, Phi, C, hcanonical, hcomplete, hgeometry⟩ :=
    exists_samePole_normalized_asymptotic_shrinker F hF p tau htau hescape
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace H L.M := L.charted
  let _ : IsManifold I ∞ L.M := L.smooth
  let _ : IsManifold I 1 L.M := IsManifold.of_le (n := ∞) (by decide)
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  obtain ⟨hconnected, hnonflat, hnco, f, hsoliton, hnormal, hmass⟩ := hgeometry
  have hmassLower : ENNReal.ofReal (Real.exp (-1)) ≤ normalizedShrinkerMass L.metric f := by
    rcases normalized_nonflat_three_shrinker_classification L hdim hcomplete hconnected
      hnonflat hnco f hsoliton hnormal with hround | hdouble | hsingle
    · obtain ⟨hcompact, hscalar, hEin⟩ := hround
      obtain ⟨hT, D, e, hmetric⟩ :=
        ancient_sphericalSpaceFormFlow_of_round_backward_convergence F hdim hF.connected
          tau htau hescape q hphi Phi C hcanonical hcompact (by norm_num : 0 < (3 : ℝ) / 2)
          hscalar hEin
      exact False.elim (hnotround ⟨3 / (2 * F.S.scalar 0 F.basepoint), hT, D, e, hmetric⟩)
    · rw [hdouble]
      apply ENNReal.ofReal_le_ofReal
      have hpos := Real.exp_pos (-1 : ℝ)
      linarith
    · exact hsingle.ge
  apply hmassLower.trans
  apply le_of_tendsto hmass
  have htimes : Tendsto (fun i => tau (phi i)) atTop atTop :=
    hescape.comp hphi.tendsto_atTop
  filter_upwards [htimes.eventually_ge_atTop tau0] with i hi
  exact ancient_reducedVolume_antitone F hF p htau0 (htau (phi i)) hi

end

section

open DifferentialGeometry.Analysis.Integration

open Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

theorem universalKappaTheta_spec :
    0 < universalKappaTheta ∧ universalKappaTheta ≤ 1 ∧
      collapsedReducedVolumeTail (27 / 2) universalKappaTheta < Real.exp (-1) / 4 :=
  Classical.choose_spec (exists_collapsedVolumeTail_small (27 / 2))

theorem universalKappaConstant_pos : 0 < universalKappaConstant := by
  have htheta := universalKappaTheta_spec.1
  unfold universalKappaConstant
  positivity

theorem universalKappaConstant_normalization :
    (4 * Real.pi * universalKappaTheta) ^ (-(3 / 2 : ℝ)) *
      Real.exp ((27 / 2 : ℝ) * universalKappaTheta) * universalKappaConstant =
        Real.exp (-1) / 4 := by
  have hb : 0 < 4 * Real.pi * universalKappaTheta := by
    have htheta := universalKappaTheta_spec.1
    positivity
  have hp : (4 * Real.pi * universalKappaTheta) ^ (-(3 / 2 : ℝ)) *
      (4 * Real.pi * universalKappaTheta) ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  have he : Real.exp ((27 / 2 : ℝ) * universalKappaTheta) *
      Real.exp (-((27 / 2 : ℝ) * universalKappaTheta)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold universalKappaConstant
  calc
    _ = ((4 * Real.pi * universalKappaTheta) ^ (-(3 / 2 : ℝ)) *
          (4 * Real.pi * universalKappaTheta) ^ (3 / 2 : ℝ)) *
        (Real.exp ((27 / 2 : ℝ) * universalKappaTheta) *
          Real.exp (-((27 / 2 : ℝ) * universalKappaTheta))) * Real.exp (-1) / 4 := by ring
    _ = _ := by rw [hp, he]; ring

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance universalKappaTopology : TopologicalSpace F.M := F.topology
local instance universalKappaCharted : ChartedSpace H F.M := F.charted
local instance universalKappaSmooth : IsManifold I ∞ F.M := F.smooth
local instance universalKappaT2 : T2Space F.M := F.t2
local instance universalKappaSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

theorem ancientKappaThree_terminal_universal_noncollapsed
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F) (p : F.M)
    {r : ℝ} (hr : 0 < r)
    (hcontrol : ∀ x ∈ riemannianBallOf (F.S.metric 0) p r,
      r ^ 4 * F.rmNormSq (I := I) 0 x ≤ 1) :
    ENNReal.ofReal (universalKappaConstant * r ^ 3) ≤
      riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric 0)
        (riemannianBallOf (F.S.metric 0) p r) := by
  by_contra hvolume
  have htheta := universalKappaTheta_spec.1
  have hlower := ancientKappaThree_reducedVolume_lower F hF hdim hnotround p
    (mul_pos htheta (sq_pos_of_pos hr))
  have hupper := ancientKappaThree_collapsedBall_reducedVolume_upper F hF hdim p hr
    universalKappaConstant_pos htheta hcontrol (lt_of_not_ge hvolume)
  rw [universalKappaConstant_normalization] at hupper
  have hsmall : Real.exp (-1) / 4 +
      collapsedReducedVolumeTail (27 / 2) universalKappaTheta < Real.exp (-1) := by
    have htail := universalKappaTheta_spec.2.2
    have he := Real.exp_pos (-1 : ℝ)
    linarith
  have hnonneg : 0 ≤ Real.exp (-1) / 4 +
      collapsedReducedVolumeTail (27 / 2) universalKappaTheta :=
    add_nonneg (by positivity) (collapsedReducedVolumeTail_nonneg (27 / 2) htheta)
  exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).mpr hsmall)
    (hlower.trans hupper)

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
