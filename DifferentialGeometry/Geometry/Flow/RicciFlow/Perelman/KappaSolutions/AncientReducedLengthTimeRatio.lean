module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSqrtLipschitz
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientEndpoint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CarrierJoinCost
public import Mathlib.Topology.Order.LeftRight
public import DifferentialGeometry.Analysis.Calculus.Continuity.Sandwich
public import DifferentialGeometry.Analysis.Calculus.UpperSupport.Monotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCostTimeSupport

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section


open Set Filter MeasureTheory
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance AncientCostTimeLowerBound.topology : TopologicalSpace F.M := F.topology
local instance AncientCostTimeLowerBound.charted : ChartedSpace H F.M := F.charted
local instance AncientCostTimeLowerBound.smooth : IsManifold I ∞ F.M := F.smooth
local instance AncientCostTimeLowerBound.c1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
private local instance lowerT2 : T2Space F.M := F.t2
private local instance lowerSigma : SigmaCompactSpace F.M := F.sigmaCompact

omit [I.Boundaryless] in
private theorem ancient_metric_inner_antitone
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (x : F.M) (v : TangentSpace I x) :
    AntitoneOn (fun t ↦ (F.S.base.metric t).inner x v v) (Iic 0) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro s hs t ht hst
  have hRic : ∀ r ∈ Ioo s t, ∀ y : F.M, ∀ w : TangentSpace I y,
      0 ≤ F.S.ricciAt r y (vec2 w w) := by
    intro r hr y w
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (F.S.base.metric r) y).mpr
    intro n c a b
    simpa only [SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hF.nonnegativeCurvatureOperator r (hr.2.le.trans ht) y n c a b
  exact CanonicalNeighborhood.metric_inner_antitoneOn_of_ricci_nonnegative_interior
    F.S F.isSolution (fun _ hr ↦ hr.2.trans ht)
    (fun _ hr ↦ hr.2.trans_le ht) hRic x v
    ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst

omit [I.Boundaryless] in
private theorem ancient_lRegularizedAction_nonneg
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ lRegularizedAction F.S 0 alpha a b := by
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  apply intervalIntegral.integral_nonneg hab
  intro r _hr
  have hR : 0 ≤ F.S.scalar (0 - r ^ 2) (alpha r) :=
    (hC (0 - r ^ 2) (by
      simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using
        neg_nonpos.mpr (sq_nonneg r)) (alpha r)).1
  exact add_nonneg
    (mul_nonneg (by norm_num) (lRegularizedSpeedSq_nonneg F.S 0 alpha r))
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r)) hR)

omit [I.Boundaryless] in
private theorem ancient_lRegularizedLagrangian_intervalIntegrable
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha) (a b : ℝ) :
    IntervalIntegrable (lRegularizedLagrangian F.S 0 alpha) volume a b := by
  have hcont : ContinuousOn (lRegularizedLagrangian F.S 0 alpha) (uIcc a b) := by
    apply (lRegularizedLagrangian_continuousOn_carrier F.S F.isSolution alpha halpha).comp
      (continuous_const.prodMk continuous_id).continuousOn
    intro r _hr
    change 0 - r ^ 2 ∈ ancientTimeInterval.carrier
    simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using
      neg_nonpos.mpr (sq_nonneg r)
  exact hcont.intervalIntegrable

omit [I.Boundaryless] in
private theorem ancient_minimizer_tail_edist_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (hend : alpha b = q)
    (hcost : lRegularizedAction F.S 0 alpha 0 b = lCost F.S 0 p q (b ^ 2)) :
    riemannianEDistOf (F.S.base.metric (-(a ^ 2))) (alpha a) q ≤
      ENNReal.ofReal (Real.sqrt (b - a) * Real.sqrt (2 * lCost F.S 0 p q (b ^ 2))) := by
  let g := F.S.base.metric (-(a ^ 2))
  have hE := integrableOn_inner_mfderiv_self_of_contMDiffOn g
    (halpha.contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I 1 alpha (Icc a b))
  have href : IntervalIntegrable
      (fun r ↦ g.inner (alpha r) (lVelocity (I := I) alpha r)
        (lVelocity (I := I) alpha r)) volume a b := by
    apply IntegrableOn.intervalIntegrable
    simpa only [uIcc_of_le hab, lVelocity] using hE
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  have hcoerc := lRegularizedAction_ge_reference_energy_add_constant F.S 0 alpha g
    a b 1 0 hab (fun r hr ↦ by
      simp only [one_mul, zero_sub]
      exact ancient_metric_inner_antitone F hF (alpha r) (lVelocity alpha r)
        (neg_nonpos.mpr (sq_nonneg r)) (neg_nonpos.mpr (sq_nonneg a))
        (neg_le_neg ((sq_le_sq₀ ha.le (ha.le.trans hr.1)).mpr hr.1)))
    (fun r _hr ↦ by
      have hR : 0 ≤ F.S.scalar (0 - r ^ 2) (alpha r) :=
        (hC (0 - r ^ 2) (by
          simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using
            neg_nonpos.mpr (sq_nonneg r)) (alpha r)).1
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r)) hR)
    href (ancient_lRegularizedLagrangian_intervalIntegrable F alpha halpha a b)
  have henergy : curveEnergy g alpha a b ≤ 2 * lRegularizedAction F.S 0 alpha a b := by
    simp only [one_div, zero_mul, add_zero, intervalIntegral.integral_const_mul] at hcoerc
    have hcoerc' : (1 / 2 : ℝ) * curveEnergy g alpha a b ≤
        lRegularizedAction F.S 0 alpha a b := by
      simpa only [curveEnergy, lVelocity, one_div] using hcoerc
    linarith
  have hadd := lRegularizedAction_add F.S 0 alpha 0 a b
    (ancient_lRegularizedLagrangian_intervalIntegrable F alpha halpha 0 a)
    (ancient_lRegularizedLagrangian_intervalIntegrable F alpha halpha a b)
  have hhead := ancient_lRegularizedAction_nonneg F hF alpha ha.le
  have htail : lRegularizedAction F.S 0 alpha a b ≤ lCost F.S 0 p q (b ^ 2) := by
    rw [hcost] at hadd
    linarith
  have hbudget := henergy.trans (mul_le_mul_of_nonneg_left htail (by norm_num))
  simpa only [g, hend] using edistOf_le_budget g hab halpha.contMDiffOn hE hbudget

private theorem ancient_sqrt_lCost_le_mul_of_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.sqrt (lCost F.S 0 p q (a ^ 2)) ≤
      (1 + (Real.sqrt (2 * a) * Real.sqrt 3 / (2 * a)) *
        Real.sqrt (b - a) * Real.sqrt 2) *
        Real.sqrt (lCost F.S 0 p q (b ^ 2)) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _ht, x, hx⟩ := hF.notFlat
    exact ⟨finrank_ne_zero_of_normSq0S_ne_zero (F.S.base.metric t) x
      (by norm_num : 0 < 4) _ hx⟩
  have hb : 0 < b := ha.trans_le hab
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  obtain ⟨alpha, halpha, hstart, hend, _, hcost⟩ :=
    exists_lRegularized_minimizer_of_ancient F hF p q hb2
  rw [Real.sqrt_sq hb.le] at hend hcost
  rw [hend] at hcost
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  have hscalar : ∀ r ∈ Icc 0 (b ^ 2), ∀ x : F.M, 0 ≤ F.S.scalar (0 - r) x := by
    intro r hr x
    exact (hC (0 - r) (by
      simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using
        neg_nonpos.mpr hr.1) x).1
  have hscalarA : ∀ r ∈ Icc 0 (a ^ 2), ∀ x : F.M, 0 ≤ F.S.scalar (0 - r) x := by
    intro r hr x
    exact hscalar r ⟨hr.1, hr.2.trans ((sq_le_sq₀ ha.le hb.le).mpr hab)⟩ x
  have hCa := lCost_nonneg_of_scalar_nonneg F.S 0 ha2.le hscalarA p q
  have hCb := lCost_nonneg_of_scalar_nonneg F.S 0 hb2.le hscalar p q
  have hprefix := lCost_le_lRegularizedAction_of_scalar_nonneg F.S ha2.le hscalarA
    alpha halpha
  rw [hstart, Real.sqrt_sq ha.le] at hprefix
  have hadd := lRegularizedAction_add F.S 0 alpha 0 a b
    (ancient_lRegularizedLagrangian_intervalIntegrable F alpha halpha 0 a)
    (ancient_lRegularizedLagrangian_intervalIntegrable F alpha halpha a b)
  have htail := ancient_lRegularizedAction_nonneg F hF alpha hab
  have hprefixCost : lCost F.S 0 p (alpha a) (a ^ 2) ≤ lCost F.S 0 p q (b ^ 2) := by
    rw [hcost] at hadd
    linarith
  have hdist := ancient_minimizer_tail_edist_le F hF p q ha hab alpha halpha hend hcost
  have hdistReal := ENNReal.toReal_le_of_le_ofReal (by positivity) hdist
  have hspatial := sqrt_redLength_sub_le_distance_of_continuous_and_minimizers
    F hF p (alpha a) q ha2 (continuous_redLength_of_ancient F hF p ha2)
    (fun x ↦ exists_lRegularized_minimizer_of_ancient F hF p x ha2)
  unfold redLength at hspatial
  rw [Real.sqrt_sq ha.le] at hspatial
  have hbound : Real.sqrt (lCost F.S 0 p q (a ^ 2) / (2 * a)) ≤
      Real.sqrt (lCost F.S 0 p q (b ^ 2) / (2 * a)) +
        Real.sqrt 3 / (2 * a) *
          (Real.sqrt (b - a) * Real.sqrt (2 * lCost F.S 0 p q (b ^ 2))) := by
    refine hspatial.trans (add_le_add ?_ ?_)
    · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hprefixCost (by positivity))
    · exact mul_le_mul_of_nonneg_left hdistReal (by positivity)
  rw [Real.sqrt_div hCa, Real.sqrt_div hCb,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)
      (lCost F.S 0 p q (b ^ 2))] at hbound
  have hroot : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.mpr (by positivity)
  have hmul := (div_le_iff₀ hroot).mp hbound
  refine hmul.trans_eq ?_
  rw [add_mul, div_mul_cancel₀ _ hroot.ne']
  simp only [div_eq_mul_inv]
  ring

end

section


open Set Filter MeasureTheory
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

section Scalar

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance timeRatioTopology : TopologicalSpace F.M := F.topology
local instance timeRatioCharted : ChartedSpace H F.M := F.charted
local instance timeRatioSmooth : IsManifold I ∞ F.M := F.smooth
local instance timeRatioC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance timeRatioT2 : T2Space F.M := F.t2
local instance timeRatioSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem ancient_scalar_le_of_time_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {s t : ℝ} (hst : s ≤ t) (ht : t < 0) (q : F.M) :
    F.S.scalar s q ≤ F.S.scalar t q := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    obtain ⟨r, hr, x, hx⟩ := hF.notFlat
    exact finrank_ne_zero_of_normSq0S_ne_zero (F.S.base.metric r) x
      (by norm_num : 0 < 4) (F.S.base.rm04 r x) hx⟩
  have hcomplete : ∀ r ∈ ancientTimeInterval.regular,
      RiemannianMetricComplete (I := I) (F.S.base.metric r) :=
    fun r hr => ⟨hF.complete r (ancientTimeInterval.regular_subset hr)⟩
  have hR : ∀ r ∈ ancientTimeInterval.regular, ∀ x : F.M,
      metricAlgebraicCurvatureTensorAt (I := I) (F.S.base.metric r) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    intro r hr x
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c v w
    have h := hF.nonnegativeCurvatureOperator r
      (ancientTimeInterval.regular_subset hr) x n c v w
    simpa only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt, SolutionFamily.rm04, metricRm04_apply] using h
  apply hamilton_ancient_scalar_two_time F.S F.isSolution hcomplete
    (ancientKappa_regularSlabBound_finrank F hF) hR hst
  intro r hr
  simpa only [ancientTimeInterval_regular, mem_Iio] using hr.trans_lt ht

end Scalar

section InnerProduct

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance timeRatioInnerTopology : TopologicalSpace F.M := F.topology
local instance timeRatioInnerCharted : ChartedSpace H F.M := F.charted
local instance timeRatioInnerSmooth : IsManifold I ∞ F.M := F.smooth
local instance timeRatioInnerC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance timeRatioInnerT2 : T2Space F.M := F.t2
local instance timeRatioInnerSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem ancient_lCost_mul_cube_le_of_le_of_innerProductSpace
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a ^ 3 * lCost F.S 0 p q (b ^ 2) ≤ b ^ 3 * lCost F.S 0 p q (a ^ 2) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I F.M
  let _ : PseudoMetricSpace F.M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  have hb : 0 < b := ha.trans hab
  obtain ⟨alpha, halpha, hstart, hend, hgeo, hcost⟩ :=
    exists_lRegularized_minimizer_of_ancient F hF p q (sq_pos_of_pos ha)
  rw [Real.sqrt_sq ha.le] at hend hgeo hcost
  have henergy := lRegularizedLagrangian_mul_le_three_mul_action_of_ancientKappa
    F hF alpha halpha ha.le (fun r hr => hgeo r ⟨hr.1, hr.2.le⟩)
  rw [hcost, hend] at henergy
  have hspeed := metric_inner_self_nonneg (F.S.base.metric (-(a ^ 2))) (alpha a)
    (lVelocity (I := I) alpha a)
  dsimp only [lRegularizedLagrangian] at henergy
  rw [zero_sub, hend] at henergy
  rw [hend] at hspeed
  have hscalar : 2 * a ^ 3 * F.S.scalar (-(a ^ 2)) q ≤
      3 * lCost F.S 0 p q (a ^ 2) := by
    nlinarith only [henergy, mul_nonneg ha.le hspeed]
  obtain ⟨K, hK⟩ := ancientKappa_rmNormSqBounded_finrank F hF
  have hback : ∀ r ∈ Icc (0 : ℝ) b, 0 - r ^ 2 ∈ ancientTimeInterval.carrier := by
    intro r _
    simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using
      neg_nonpos.mpr (sq_nonneg r)
  have hRm : ∃ B : ℝ, ∀ t ∈ Icc (0 - b ^ 2) 0, ∀ y : F.M,
      normSq0S (I := I) (F.S.base.metric t) y 4 (F.S.base.rm04 t y) ≤ B :=
    ⟨K, fun t ht y => hK t ht.2 y⟩
  have hjoin : lCost F.S 0 (alpha 0) q (b ^ 2) ≤
      lRegularizedAction F.S 0 alpha 0 a +
        lRegularizedAction F.S 0 (fun _ : ℝ => q) a b :=
    lCost_le_join_on_carrier_of_bounded_rm
      (I := I) (M := F.M) (D := ancientTimeInterval) F.S F.isSolution 0 b ha hab
      alpha (fun _ : ℝ => q) halpha.contMDiffOn contMDiffOn_const hend hback hRm
  rw [hstart, hcost, hend] at hjoin
  have hlag : lRegularizedLagrangian F.S 0 (fun _ => q) =
      fun r : ℝ => 2 * r ^ 2 * F.S.scalar (-(r ^ 2)) q := by
    funext r
    have hvel : lVelocity (I := I) (fun _ : ℝ => q) r = 0 := by
      simp only [lVelocity, mfderiv_const]
      rfl
    simp only [lRegularizedLagrangian, hvel, map_zero, mul_zero, zero_add, zero_sub]
  have hleft : IntervalIntegrable
      (fun r : ℝ => 2 * r ^ 2 * F.S.scalar (-(r ^ 2)) q) volume a b := by
    rw [← hlag]
    apply lRegLag_integrable_on_carrier F.S F.isSolution.smoothMetric
      ⟨F.isSolution.scalarCont⟩ 0 a b (fun _ => q) contMDiff_const
    intro r _
    simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using
      neg_nonpos.mpr (sq_nonneg r)
  have hright : IntervalIntegrable
      (fun r : ℝ => 2 * r ^ 2 * F.S.scalar (-(a ^ 2)) q) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  have htail : lRegularizedAction F.S 0 (fun _ => q) a b ≤
      2 * F.S.scalar (-(a ^ 2)) q * (b ^ 3 - a ^ 3) / 3 := by
    have hint := intervalIntegral.integral_mono_on hab.le hleft hright
      (fun r hr => mul_le_mul_of_nonneg_left
        (ancient_scalar_le_of_time_le F hF
          (neg_le_neg ((pow_le_pow_left₀ ha.le hr.1 2)))
          (neg_neg_of_pos (sq_pos_of_pos ha)) q) (by positivity))
    change (∫ r in a..b, lRegularizedLagrangian F.S 0 (fun _ => q) r) ≤ _
    rw [hlag]
    refine hint.trans_eq ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have hcube : 0 ≤ b ^ 3 - a ^ 3 :=
    sub_nonneg.mpr (pow_le_pow_left₀ ha.le hab.le 3)
  have hscalar' := mul_le_mul_of_nonneg_right hscalar hcube
  have hjoin' := mul_le_mul_of_nonneg_left (hjoin.trans (add_le_add_right htail _))
    (pow_nonneg ha.le 3)
  nlinarith only [hscalar', hjoin']

end InnerProduct

section Normed

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance timeRatioTransferTopology : TopologicalSpace F.M := F.topology
local instance timeRatioTransferCharted : ChartedSpace H F.M := F.charted
local instance timeRatioTransferSmooth : IsManifold I ∞ F.M := F.smooth
local instance timeRatioTransferC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance timeRatioTransferT2 : T2Space F.M := F.t2
local instance timeRatioTransferSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem ancient_lCost_mul_cube_le_of_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a ^ 3 * lCost F.S 0 p q (b ^ 2) ≤ b ^ 3 * lCost F.S 0 p q (a ^ 2) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let J := I.transContinuousLinearEquiv e
  let Phi : F.M ≃ₘ⟮I, J⟯ F.M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I F.M e
  let G := F.pullback Phi.symm
  have hG : IsAncientKappaSolution kappa G := F.pullback_isAncientKappaSolution Phi.symm hF
  have h := ancient_lCost_mul_cube_le_of_le_of_innerProductSpace G hG p q ha hab
  have hcostA := lCost_pullback F.S Phi.symm 0 p q (a ^ 2)
  have hcostB := lCost_pullback F.S Phi.symm 0 p q (b ^ 2)
  change lCost (F.S.pullback Phi.symm) 0 p q (a ^ 2) = lCost F.S 0 p q (a ^ 2) at hcostA
  change lCost (F.S.pullback Phi.symm) 0 p q (b ^ 2) = lCost F.S 0 p q (b ^ 2) at hcostB
  change a ^ 3 * lCost (F.S.pullback Phi.symm) 0 p q (b ^ 2) ≤
    b ^ 3 * lCost (F.S.pullback Phi.symm) 0 p q (a ^ 2) at h
  rwa [hcostA, hcostB] at h

private theorem ancient_redLength_le_mul_time_ratio_of_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau₁ tau₂ : ℝ} (h₁ : 0 < tau₁) (h₁₂ : tau₁ ≤ tau₂) :
    redLength F.S 0 p q tau₂ ≤
      (tau₂ / tau₁) * redLength F.S 0 p q tau₁ := by
  have h₂ : 0 < tau₂ := h₁.trans_le h₁₂
  have ha := Real.sqrt_pos.mpr h₁
  have hb := Real.sqrt_pos.mpr h₂
  have h := ancient_lCost_mul_cube_le_of_le F hF p q ha (Real.sqrt_le_sqrt h₁₂)
  rw [Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le] at h
  have ha3 : (Real.sqrt tau₁) ^ 3 = tau₁ * Real.sqrt tau₁ := by
    rw [pow_succ, Real.sq_sqrt h₁.le]
  have hb3 : (Real.sqrt tau₂) ^ 3 = tau₂ * Real.sqrt tau₂ := by
    rw [pow_succ, Real.sq_sqrt h₂.le]
  rw [ha3, hb3] at h
  unfold redLength
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt tau₂)).mpr
  have halgebra :
      (tau₂ / tau₁ * (lCost F.S 0 p q tau₁ / (2 * Real.sqrt tau₁))) *
          (2 * Real.sqrt tau₂) =
        (tau₂ * lCost F.S 0 p q tau₁ * (2 * Real.sqrt tau₂)) /
          (tau₁ * (2 * Real.sqrt tau₁)) := by
    field_simp
  rw [halgebra]
  apply (le_div_iff₀ (by positivity : 0 < tau₁ * (2 * Real.sqrt tau₁))).mpr
  nlinarith

end Normed

end

section


open Set Filter
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance AncientCostTimeContinuity.topology : TopologicalSpace F.M := F.topology
local instance AncientCostTimeContinuity.charted : ChartedSpace H F.M := F.charted
local instance AncientCostTimeContinuity.smooth : IsManifold I ∞ F.M := F.smooth
private local instance t2 : T2Space F.M := F.t2
private local instance sigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem ancient_lCost_continuousOn
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p q : F.M) :
    ContinuousOn (fun b ↦ lCost F.S 0 p q (b ^ 2)) (Ioi 0) := by
  let f : ℝ → ℝ := fun b ↦ lCost F.S 0 p q (b ^ 2)
  let k : ℝ → ℝ → ℝ := fun a b ↦
    1 + (Real.sqrt (2 * a) * Real.sqrt 3 / (2 * a)) *
      Real.sqrt (b - a) * Real.sqrt 2
  have hf : ∀ a, 0 < a → 0 ≤ f a := by
    intro a ha
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    apply lCost_nonneg_of_scalar_nonneg F.S 0 (sq_nonneg a)
    intro r hr x
    exact (hC (0 - r) (by
      simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using
        neg_nonpos.mpr hr.1) x).1
  have hkpos : ∀ a, 0 < a → ∀ b, 0 < k a b := by
    intro a ha b
    dsimp only [k]
    positivity
  have hkdiag : ∀ a, 0 < a → k a a = 1 := by
    intro a _
    simp only [k, sub_self, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
  have hkcont : ∀ a, 0 < a → ContinuousAt (Function.uncurry k) (a, a) := by
    intro a ha
    dsimp only [Function.uncurry, k]
    fun_prop (disch := positivity)
  have hlower : ∀ a b, 0 < a → a ≤ b → f a ≤ (k a b) ^ 2 * f b := by
    intro a b ha hab
    have hb : 0 < b := ha.trans_le hab
    have hroot : Real.sqrt (f a) ≤ k a b * Real.sqrt (f b) :=
      ancient_sqrt_lCost_le_mul_of_le F hF p q ha hab
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg (f a))
      (mul_nonneg (hkpos a ha b).le (Real.sqrt_nonneg (f b)))).mpr hroot
    simpa only [mul_pow, Real.sq_sqrt (hf a ha), Real.sq_sqrt (hf b hb)] using hsquare
  have hupper : ∀ a b, 0 < a → a ≤ b → a ^ 3 * f b ≤ b ^ 3 * f a := by
    intro a b ha hab
    exact ancient_lCost_mul_cube_le_of_le F hF p q ha hab
  exact DifferentialGeometry.Analysis.continuousOn_of_cube_and_sqrt_bounds
    hf hkcont hkdiag hlower hupper

private theorem ancient_redLength_continuousOn_time
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p q : F.M) :
    ContinuousOn (fun tau ↦ redLength F.S 0 p q tau) (Ioi 0) := by
  have hcost : ContinuousOn (fun tau ↦ lCost F.S 0 p q tau) (Ioi 0) := by
    have hcomp := (ancient_lCost_continuousOn F hF p q).comp
      Real.continuous_sqrt.continuousOn (fun t ht ↦ Real.sqrt_pos.mpr ht)
    apply hcomp.congr
    intro t ht
    have htpos : 0 < t := ht
    simp only [Function.comp_apply, Real.sq_sqrt htpos.le]
  exact hcost.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
    (fun t ht ↦ mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr ht).ne')

end

section


open Set Filter
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance AncientReducedLengthTimeRatio.ratioTopology : TopologicalSpace F.M := F.topology
local instance AncientReducedLengthTimeRatio.ratioCharted : ChartedSpace H F.M := F.charted
local instance AncientReducedLengthTimeRatio.ratioSmooth : IsManifold I ∞ F.M := F.smooth
private local instance ratioT2 : T2Space F.M := F.t2
private local instance ratioSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem ancient_cube_mul_lCost_le_of_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a ^ 3 * lCost F.S 0 p q (a ^ 2) ≤ b ^ 3 * lCost F.S 0 p q (b ^ 2) := by
  have hcont : ContinuousOn (fun r => lCost F.S 0 p q (r ^ 2)) (Icc a b) :=
    (ancient_lCost_continuousOn F hF p q).mono (fun _ hr => ha.trans_le hr.1)
  have hmono : MonotoneOn (fun r => r ^ 3 * lCost F.S 0 p q (r ^ 2))
      (Icc a b) := by
    apply DifferentialGeometry.monotoneOn_of_deriv_upper_support_nonneg
      ((continuousOn_id.pow 3).mul hcont)
    intro t ht
    have htpos : 0 < t := ha.trans ht.1
    obtain ⟨phi, d, htouch, hupper, hderiv, hbound⟩ :=
      exists_lCost_time_upper_support_of_ancient F hF p q htpos
    refine ⟨fun r => r ^ 3 * phi r, 3 * t ^ 2 * phi t + t ^ 3 * d, ?_, ?_, ?_, ?_⟩
    · change t ^ 3 * phi t = t ^ 3 * lCost F.S 0 p q (t ^ 2)
      rw [htouch]
    · have hupper' := hupper.filter_mono (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t)
      have hpos' := Filter.Eventually.filter_mono
        (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t) (Ioi_mem_nhds htpos)
      filter_upwards [hupper', hpos'] with r hr hrpos
      exact mul_le_mul_of_nonneg_left hr (pow_nonneg hrpos.le 3)
    · convert! ((hasDerivAt_id t).pow 3).mul hderiv using 1
      all_goals norm_num
    · rw [htouch]
      have htd := (div_le_iff₀ htpos).mp hbound
      have hp := mul_le_mul_of_nonneg_left htd (sq_nonneg t)
      nlinarith
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private theorem ancient_redLength_le_mul_sq_time_ratio_of_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau₁ tau₂ : ℝ} (h₁ : 0 < tau₁) (h₁₂ : tau₁ ≤ tau₂) :
    redLength F.S 0 p q tau₁ ≤
      (tau₂ / tau₁) ^ 2 * redLength F.S 0 p q tau₂ := by
  have h₂ : 0 < tau₂ := h₁.trans_le h₁₂
  have ha := Real.sqrt_pos.mpr h₁
  have hb := Real.sqrt_pos.mpr h₂
  have h := ancient_cube_mul_lCost_le_of_le F hF p q ha (Real.sqrt_le_sqrt h₁₂)
  rw [Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le] at h
  have hsq₁ : tau₁ ^ 2 = (Real.sqrt tau₁) ^ 4 := by
    calc
      tau₁ ^ 2 = ((Real.sqrt tau₁) ^ 2) ^ 2 :=
        congrArg (fun x : ℝ => x ^ 2) (Real.sq_sqrt h₁.le).symm
      _ = (Real.sqrt tau₁) ^ 4 := by ring
  have hsq₂ : tau₂ ^ 2 = (Real.sqrt tau₂) ^ 4 := by
    calc
      tau₂ ^ 2 = ((Real.sqrt tau₂) ^ 2) ^ 2 :=
        congrArg (fun x : ℝ => x ^ 2) (Real.sq_sqrt h₂.le).symm
      _ = (Real.sqrt tau₂) ^ 4 := by ring
  unfold redLength
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt tau₁)).mpr
  have halgebra :
      (tau₂ / tau₁) ^ 2 * (lCost F.S 0 p q tau₂ / (2 * Real.sqrt tau₂)) *
          (2 * Real.sqrt tau₁) =
        ((Real.sqrt tau₂) ^ 3 * lCost F.S 0 p q tau₂) /
          (Real.sqrt tau₁) ^ 3 := by
    rw [div_pow, hsq₁, hsq₂]
    field_simp [ha.ne', hb.ne']
  rw [halgebra]
  apply (le_div_iff₀ (pow_pos ha 3)).mpr
  simpa only [mul_comm] using h

theorem ancient_redLength_le_mul_time_ratio
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau₁ tau₂ : ℝ} (h₁ : 0 < tau₁) (h₂ : 0 < tau₂) :
    redLength F.S 0 p q tau₂ ≤
      max ((tau₂ / tau₁) ^ 2) ((tau₁ / tau₂) ^ 2) * redLength F.S 0 p q tau₁ := by
  have hnonneg : 0 ≤ redLength F.S 0 p q tau₁ := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    apply div_nonneg _ (by positivity)
    apply lCost_nonneg_of_scalar_nonneg F.S 0 h₁.le
    intro r hr x
    exact (hC (0 - r) (by
      simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using
        neg_nonpos.mpr hr.1) x).1
  rcases le_total tau₁ tau₂ with h₁₂ | h₂₁
  · have hratio : 1 ≤ tau₂ / tau₁ := (le_div_iff₀ h₁).mpr (by simpa using h₁₂)
    have hsq : tau₂ / tau₁ ≤ (tau₂ / tau₁) ^ 2 := by nlinarith
    exact (ancient_redLength_le_mul_time_ratio_of_le F hF p q h₁ h₁₂).trans
      (mul_le_mul_of_nonneg_right (hsq.trans (le_max_left _ _)) hnonneg)
  · exact (ancient_redLength_le_mul_sq_time_ratio_of_le F hF p q h₂ h₂₁).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg)

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
