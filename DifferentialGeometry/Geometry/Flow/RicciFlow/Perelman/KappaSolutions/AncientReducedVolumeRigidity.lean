module

public import DifferentialGeometry.Analysis.Integration.Integral.CutoffProfile
public import DifferentialGeometry.Analysis.Integration.Integral.GradientCutoff
public import DifferentialGeometry.Analysis.Integration.Integral.SubtypeSupport
public import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability
public import DifferentialGeometry.Analysis.Parabolic.MetricDivergenceChart
public import DifferentialGeometry.Analysis.Parabolic.WeakEquationExhaustion
public import DifferentialGeometry.Analysis.Parabolic.WeakEquationManifold
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.RicciSoliton
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Viscosity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.WeakEquation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Lipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Viscosity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientAsymptoticReducedVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedDensityGradient
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedLengthContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedLengthHeatTest
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarPositive
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Approximation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Defs
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities
public import DifferentialGeometry.Geometry.Metric.Family.TimeComposition
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import DifferentialGeometry.Geometry.Metric.RadialCurvature

@[expose] public section

section

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Perelman
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem redLength_self_le_of_scalar_bounds [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (p : M) {tau : ℝ} (htau : 0 < tau) (K : ℝ)
    (htime : ∀ s ∈ Icc 0 tau, T - s ∈ D.carrier)
    (hscalar : ∀ s ∈ Icc 0 tau, ∀ z : M, 0 ≤ S.scalar (T - s) z)
    (hupper : ∀ s ∈ Icc 0 tau, S.scalar (T - s) p ≤ K) :
    redLength S T p p tau ≤ K * tau / 3 := by
  have hsqrt := Real.sqrt_pos.mpr htau
  have hsquare (s : ℝ) (hs : s ∈ Icc 0 (Real.sqrt tau)) : s ^ 2 ∈ Icc 0 tau := by
    refine ⟨sq_nonneg s, ?_⟩
    calc
      s ^ 2 ≤ (Real.sqrt tau) ^ 2 := (sq_le_sq₀ hs.1 hsqrt.le).mpr hs.2
      _ = tau := Real.sq_sqrt htau.le
  have hcont : ContinuousOn (fun s : ℝ => S.scalar (T - s ^ 2) p)
      (Icc 0 (Real.sqrt tau)) := by
    have hmap : ContinuousOn (fun s : ℝ => (T - s ^ 2, p)) (Icc 0 (Real.sqrt tau)) :=
      (continuous_const.sub (continuous_id.pow 2)).continuousOn.prodMk continuousOn_const
    have hc : ContinuousOn (fun z : ℝ × M => S.scalar z.1 z.2) (D.carrier ×ˢ univ) := hS.scalarCont
    have hh := hc.comp hmap (fun s hs => ⟨htime _ (hsquare s hs), mem_univ _⟩)
    exact hh
  have hleft : IntervalIntegrable (fun s : ℝ => 2 * s ^ 2 * S.scalar (T - s ^ 2) p)
      volume 0 (Real.sqrt tau) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hsqrt.le]
    exact (continuousOn_const.mul (continuousOn_id.pow 2)).mul hcont
  have hright : IntervalIntegrable (fun s : ℝ => 2 * s ^ 2 * K) volume 0 (Real.sqrt tau) :=
    (by fun_prop : Continuous (fun s : ℝ => 2 * s ^ 2 * K)).intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on hsqrt.le hleft hright
    (fun s hs => mul_le_mul_of_nonneg_left (hupper _ (hsquare s hs)) (by positivity))
  have hint : (∫ s in (0 : ℝ)..Real.sqrt tau, 2 * s ^ 2 * K) =
      2 * K * (Real.sqrt tau) ^ 3 / 3 := by
    simp_rw [mul_right_comm (2 : ℝ) _ K]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have hcost := lCost_le_lRegularizedAction_of_scalar_nonneg S htau.le hscalar
    (fun _ : ℝ => p) contMDiff_const
  rw [lRegularizedAction_const] at hcost
  rw [hint] at hle
  unfold redLength
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt tau)).mpr
  calc
    lCost S T p p tau ≤ 2 * K * (Real.sqrt tau) ^ 3 / 3 := hcost.trans hle
    _ = K * tau / 3 * (2 * Real.sqrt tau) := by
      rw [pow_succ, Real.sq_sqrt htau.le]
      ring

theorem exists_redLength_self_lt_scalar_mul [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (p : M) {delta : ℝ} (hdelta : 0 < delta)
    (htime : ∀ s ∈ Icc 0 delta, T - s ∈ D.carrier)
    (hscalar : ∀ s ∈ Icc 0 delta, ∀ z : M, 0 ≤ S.scalar (T - s) z)
    (hpos : 0 < S.scalar T p) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon ≤ delta ∧ ∀ tau ∈ Ioo 0 epsilon,
      redLength S T p p tau < tau * S.scalar (T - tau) p := by
  have hc : ContinuousOn (fun z : ℝ × M => S.scalar z.1 z.2) (D.carrier ×ˢ univ) := hS.scalarCont
  have hmap : ContinuousOn (fun s : ℝ => (T - s, p)) (Icc 0 delta) :=
    (continuous_const.sub continuous_id).continuousOn.prodMk continuousOn_const
  have hcont : ContinuousOn (fun s : ℝ => S.scalar (T - s) p) (Icc 0 delta) := by
    have hh := hc.comp hmap (fun s hs => ⟨htime s hs, mem_univ _⟩)
    exact hh
  obtain ⟨r, hr, hnear⟩ := Metric.continuousWithinAt_iff.mp
    (hcont 0 ⟨le_rfl, hdelta.le⟩) (S.scalar T p / 2) (by positivity)
  refine ⟨min r delta, lt_min hr hdelta, min_le_right _ _, ?_⟩
  intro tau htau
  have hsub : Icc 0 tau ⊆ Icc 0 delta :=
    Icc_subset_Icc le_rfl (htau.2.le.trans (min_le_right _ _))
  have hbound (s : ℝ) (hs : s ∈ Icc 0 tau) :
      |S.scalar (T - s) p - S.scalar T p| < S.scalar T p / 2 := by
    have hdist : dist s 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (htau.2.trans_le (min_le_left _ _))
    simpa only [Real.dist_eq, sub_zero] using hnear (hsub hs) hdist
  have hupper : ∀ s ∈ Icc 0 tau, S.scalar (T - s) p ≤ 3 * S.scalar T p / 2 := by
    intro s hs
    have h := (abs_lt.mp (hbound s hs)).2
    linarith
  have hlower : S.scalar T p / 2 < S.scalar (T - tau) p := by
    have h := (abs_lt.mp (hbound tau ⟨htau.1.le, le_rfl⟩)).1
    linarith
  calc
    redLength S T p p tau ≤ (3 * S.scalar T p / 2) * tau / 3 :=
      redLength_self_le_of_scalar_bounds S hS T p htau.1 (3 * S.scalar T p / 2)
        (fun s hs => htime s (hsub hs)) (fun s hs => hscalar s (hsub hs)) hupper
    _ = tau * (S.scalar T p / 2) := by ring
    _ < tau * S.scalar (T - tau) p := mul_lt_mul_of_pos_left hlower htau.1

theorem scalar_eq_zero_of_hamiltonNormalized_redLength [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (p : M) {delta : ℝ} (hdelta : 0 < delta)
    (htime : ∀ s ∈ Icc 0 delta, T - s ∈ D.carrier)
    (hscalar : ∀ s ∈ Icc 0 delta, ∀ z : M, 0 ≤ S.scalar (T - s) z)
    (hnormal : ∀ tau ∈ Ioo 0 delta,
      ∃ hf : ContMDiff I 𝓘(ℝ) ∞ (fun x => redLength S T p x tau),
        Geometry.hamiltonNormalized (S.metric (T - tau))
          ⟨(fun x => redLength S T p x tau), hf⟩ (1 / tau)) :
    S.scalar T p = 0 := by
  have hn : 0 ≤ S.scalar T p := by
    simpa only [sub_zero] using hscalar 0 ⟨le_rfl, hdelta.le⟩ p
  apply le_antisymm _ hn
  by_contra h
  have hp : 0 < S.scalar T p := lt_of_not_ge h
  obtain ⟨epsilon, hepsilon, he, hlt⟩ :=
    exists_redLength_self_lt_scalar_mul S hS T p hdelta htime hscalar hp
  have ht : epsilon / 2 ∈ Ioo 0 epsilon := ⟨half_pos hepsilon, half_lt_self hepsilon⟩
  obtain ⟨hf, hh⟩ := hnormal (epsilon / 2) ⟨ht.1, ht.2.trans_le he⟩
  have hnorm := hh p
  change S.scalar (T - epsilon / 2) p +
    (S.metric (T - epsilon / 2)).inner p
      (Geometry.Operator.gradFun (S.metric (T - epsilon / 2))
        (fun x => redLength S T p x (epsilon / 2)) p)
      (Geometry.Operator.gradFun (S.metric (T - epsilon / 2))
        (fun x => redLength S T p x (epsilon / 2)) p) =
      1 / (epsilon / 2) * redLength S T p p (epsilon / 2) at hnorm
  have hg := Geometry.Operator.normGradSqFun_nonneg (S.metric (T - epsilon / 2))
    (fun x => redLength S T p x (epsilon / 2)) p
  rw [Geometry.Operator.normGradSqFun_def] at hg
  have hle : (epsilon / 2) * S.scalar (T - epsilon / 2) p ≤
      redLength S T p p (epsilon / 2) := by
    calc
      _ ≤ (epsilon / 2) * (1 / (epsilon / 2) * redLength S T p p (epsilon / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hnorm, hg]) ht.1.le
      _ = _ := by rw [one_div, ← mul_assoc, mul_inv_cancel₀ ht.1.ne', one_mul]
  exact (not_lt_of_ge hle) (hlt _ ht)

end DifferentialGeometry.RicciFlow.Perelman
end
end


noncomputable section

section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Analysis.Integration.Measure Entropy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
local instance instMeasurableSpaceAncientReducedDensityIntegrability : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

private theorem integrable_ancient_perelmanDensity
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {a b : ℝ} (ha : 0 < a) (μ : Measure (Icc a b)) [IsFiniteMeasure μ]
    (R : SmoothRiemannianMetric I F.M) :
    Integrable (fun z : Icc a b × F.M =>
      riemannianVolumeDensity R (F.S.metric (-z.1)) z.2 *
        perelmanDensity (Module.finrank ℝ E) z.1 (fun y => redLength F.S 0 p y z.1) z.2)
      (μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) R)) := by
  have hρ := riemannianVolumeDensity_family_continuousOn R F.S.metric
    F.isSolution.smoothMetric.chartGramMatrix_continuousOn_carrier
  have hρc : Continuous (fun z : Icc a b × F.M =>
      riemannianVolumeDensity R (F.S.metric (-z.1)) z.2) :=
    hρ.comp_continuous ((continuous_subtype_val.comp continuous_fst).neg.prodMk continuous_snd)
      (fun z => ⟨show -(z.1 : ℝ) ≤ 0 from neg_nonpos.mpr (ha.le.trans z.1.property.1), mem_univ _⟩)
  have hl : Continuous (fun z : Icc a b × F.M => redLength F.S 0 p z.2 z.1) :=
    (continuousOn_redLength_space_time_of_ancient F hF p).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨ha.trans_le z.1.property.1, mem_univ _⟩)
  have hu : Continuous (fun z : Icc a b × F.M =>
      perelmanDensity (Module.finrank ℝ E) z.1 (fun y => redLength F.S 0 p y z.1) z.2) := by
    unfold perelmanDensity perelmanDensityPrefactor
    apply Continuous.mul
    · apply Continuous.rpow_const (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
      intro z
      exact Or.inl (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (ne_of_gt (ha.trans_le z.1.property.1)))
    · exact Real.continuous_exp.comp hl.neg
  have hw := (hρc.mul hu).aestronglyMeasurable
    (μ := μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) R))
  apply integrable_prod_volumeDensity_smul_of_lintegral_norm_le μ R
    (fun tau => F.S.metric (-tau))
    (fun z => perelmanDensity (Module.finrank ℝ E) z.1 (fun y => redLength F.S 0 p y z.1) z.2)
    hw (C := 1) ENNReal.one_ne_top
  filter_upwards [] with tau
  have htau : 0 < (tau : ℝ) := ha.trans_le tau.property.1
  have hnonneg (x : F.M) : 0 ≤ perelmanDensity (Module.finrank ℝ E) tau
      (fun y => redLength F.S 0 p y tau) x :=
    (mul_pos (prefactor_pos _ htau) (Real.exp_pos _)).le
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
  have hmass := LGeometry.ReducedVolume.intrinsicReducedVolume_eq_normalizedShrinkerMass F.S 0 p htau
  rw [normalizedShrinkerMass_scaleMetric_inv_eq_lintegral_perelmanDensity _ htau, zero_sub] at hmass
  rw [← hmass]
  exact ancient_reducedVolume_le_one F hF le_rfl p htau

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Filter Set _root_.MeasureTheory _root_.Bundle
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Analysis.Integration.Measure Entropy
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Comparison.Distance
open scoped _root_.Manifold ContDiff ENNReal NNReal _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
local instance instMeasurableSpaceAncientReducedDensityFlux : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

private theorem ancient_cutoff_flux_integrable_and_tendsto
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p o : F.M)
    {a b : ℝ} (ha : 0 < a)
    (μ : Measure (Icc a b)) [IsFiniteMeasure μ] (ψ : C(Icc a b, ℝ)) :
    let f : ℝ≥0 → Icc a b × F.M → ℝ := fun r z =>
      riemannianVolumeDensity (F.S.metric (-a)) (F.S.metric (-z.1)) z.2 * ψ z.1 *
        (F.S.metric (-z.1)).inner z.2
          (gradFun (F.S.metric (-z.1))
            (perelmanDensity (Module.finrank ℝ E) z.1 (fun y => redLength F.S 0 p y z.1)) z.2)
          (gradFun (F.S.metric (-z.1)) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
            ((r : ℝ≥0∞) * riemannianEDistOf (F.S.metric (-a)) o y)) z.2)
    (∀ r, Integrable (f r)
      (μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-a))))) ∧
      ∀ {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
        (r : ι → ℝ≥0), Tendsto r l (𝓝 0) →
          Tendsto (fun i => ∫ z, |f (r i) z|
            ∂(μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-a))))) l (𝓝 0) := by
  intro f
  let _ : SecondCountableTopology H := I.secondCountableTopology
  let _ : SecondCountableTopology F.M := ChartedSpace.secondCountable_of_sigmaCompact H F.M
  let g := F.S.metric (-a)
  let h : Icc a b → SmoothRiemannianMetric I F.M := fun t => F.S.metric (-t)
  let ρ : Icc a b × F.M → ℝ := fun z => riemannianVolumeDensity g (h z.1) z.2
  let u : Icc a b → F.M → ℝ := fun t =>
    perelmanDensity (Module.finrank ℝ E) t (fun y => redLength F.S 0 p y t)
  have hm : Integrable (fun z => ρ z * u z.1 z.2)
      (μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) g)) :=
    integrable_ancient_perelmanDensity F hF p ha μ g
  have hw : Integrable (fun z => |ψ z.1| * (ρ z * u z.1 z.2))
      (μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) g)) :=
    hm.bdd_mul (c := ‖ψ‖) (ψ.continuous.comp continuous_fst).abs.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs, abs_abs] using ψ.norm_coe_le_norm z.1)
  have hu0 (z : Icc a b × F.M) : 0 ≤ u z.1 z.2 :=
    (mul_pos (prefactor_pos _ (ha.trans_le z.1.property.1)) (Real.exp_pos _)).le
  have hρ0 (z : Icc a b × F.M) : 0 ≤ ρ z := (riemannianVolumeDensity_pos _ _ _).le
  have hw' : Integrable (fun z => |ρ z * ψ z.1| * u z.1 z.2)
      (μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) g)) := by
    apply hw.congr
    filter_upwards [] with z
    rw [abs_mul, abs_of_nonneg (hρ0 z)]
    ring
  have hgh (t : Icc a b) (x : F.M) (v : TangentSpace I x) :
      g.inner x v v ≤ (h t).inner x v v :=
    ancientModel_metric_inner_antitoneOn F hF x v
      (neg_nonpos.mpr (ha.le.trans t.property.1)) (neg_nonpos.mpr ha.le)
      (neg_le_neg t.property.1)
  obtain ⟨C, hC⟩ := exists_ancient_perelmanDensity_gradient_le_linear_distance F hF p o (b := b) ha
  have hρc : Continuous ρ :=
    (riemannianVolumeDensity_family_continuousOn g F.S.metric
      F.isSolution.smoothMetric.chartGramMatrix_continuousOn_carrier).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).neg.prodMk continuous_snd)
      (fun z => ⟨show -(z.1 : ℝ) ≤ 0 from neg_nonpos.mpr (ha.le.trans z.1.property.1), mem_univ _⟩)
  have hl : Continuous (fun z : Icc a b × F.M => redLength F.S 0 p z.2 z.1) :=
    (continuousOn_redLength_space_time_of_ancient F hF p).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨ha.trans_le z.1.property.1, mem_univ _⟩)
  have huc : Continuous u.uncurry := by
    unfold u perelmanDensity perelmanDensityPrefactor Function.uncurry
    apply Continuous.mul
    · apply Continuous.rpow_const (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
      intro z
      exact Or.inl (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (ne_of_gt (ha.trans_le z.1.property.1)))
    · exact Real.continuous_exp.comp hl.neg
  have hhc : Continuous (fun z : Icc a b × F.M => (⟨z.2, (h z.1).inner z.2⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
    F.isSolution.smoothMetric.metricCLMSection_continuousOn_carrier.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).neg.prodMk continuous_snd)
      (fun z => ⟨show -(z.1 : ℝ) ≤ 0 from neg_nonpos.mpr (ha.le.trans z.1.property.1), mem_univ _⟩)
  have hv := (hρc.mul (ψ.continuous.comp continuous_fst)).measurable
  constructor
  · intro r
    exact Analysis.integrable_mul_inner_grad_distance_cutoff
      (μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) g)) r g h hhc
      (Eventually.of_forall fun z => hgh z.1) huc (Eventually.of_forall hu0) hv hw' o C
      (Eventually.of_forall fun z => hC z.1 z.1.property z.2)
  · intro ι l _ r hr
    exact Analysis.tendsto_integral_abs_mul_inner_grad_distance_cutoff
      (μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) g)) r hr g h hhc
      (Eventually.of_forall fun z => hgh z.1) huc (Eventually.of_forall hu0) hv hw' o C
      (Eventually.of_forall fun z => hC z.1 z.1.property z.2)

private theorem integrable_ancient_perelmanDensity_cutoff_flux
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p o : F.M)
    {a b : ℝ} (ha : 0 < a)
    (μ : MeasureTheory.Measure (Icc a b)) [IsFiniteMeasure μ]
    (ψ : C(Icc a b, ℝ))
    (r : NNReal) :
    Integrable (fun z : Icc a b × F.M =>
      riemannianVolumeDensity (F.S.metric (-a)) (F.S.metric (-z.1)) z.2 * ψ z.1 *
        (F.S.metric (-z.1)).inner z.2
          (gradFun (F.S.metric (-z.1))
            (perelmanDensity (Module.finrank ℝ E) z.1 (fun y => redLength F.S 0 p y z.1)) z.2)
          (gradFun (F.S.metric (-z.1)) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
            ((r : ℝ≥0∞) * riemannianEDistOf (F.S.metric (-a)) o y)) z.2))
      (μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-a)))) := by
  exact (ancient_cutoff_flux_integrable_and_tendsto.{u, uE, uH, 0} F hF p o ha μ ψ).1 r

private theorem tendsto_integral_abs_ancient_perelmanDensity_cutoff_flux
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p o : F.M)
    {a b : ℝ} (ha : 0 < a)
    (μ : MeasureTheory.Measure (Icc a b)) [IsFiniteMeasure μ]
    (ψ : C(Icc a b, ℝ))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (r : ι → ℝ≥0) (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => ∫ z : Icc a b × F.M,
      |riemannianVolumeDensity (F.S.metric (-a)) (F.S.metric (-z.1)) z.2 * ψ z.1 *
        (F.S.metric (-z.1)).inner z.2
          (gradFun (F.S.metric (-z.1))
            (perelmanDensity (Module.finrank ℝ E) z.1 (fun y => redLength F.S 0 p y z.1)) z.2)
          (gradFun (F.S.metric (-z.1)) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
            ((r i : ℝ≥0∞) * riemannianEDistOf (F.S.metric (-a)) o y)) z.2)|
      ∂(μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-a))))) l (𝓝 0) := by
  exact (ancient_cutoff_flux_integrable_and_tendsto F hF p o ha μ ψ).2 r hr

private theorem tendsto_integral_ancient_perelmanDensity_cutoff_flux
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p o : F.M)
    {a b : ℝ} (ha : 0 < a)
    (μ : MeasureTheory.Measure (Icc a b)) [IsFiniteMeasure μ]
    (ψ : C(Icc a b, ℝ))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (r : ι → ℝ≥0) (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => ∫ theta : Icc a b, ψ theta *
      ∫ x : F.M, (F.S.metric (-theta)).inner x
        (gradFun (F.S.metric (-theta))
          (perelmanDensity (Module.finrank ℝ E) theta (fun y => redLength F.S 0 p y theta)) x)
        (gradFun (F.S.metric (-theta)) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
          ((r i : ℝ≥0∞) * riemannianEDistOf (F.S.metric (-a)) o y)) x)
        ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-theta)) ∂μ)
      l (𝓝 0) := by
  let g : Icc a b → SmoothRiemannianMetric I F.M := fun theta => F.S.metric (-theta)
  let V : ι → Icc a b × F.M → ℝ := fun i z =>
    (g z.1).inner z.2
      (gradFun (g z.1) (perelmanDensity (Module.finrank ℝ E) z.1 (fun y => redLength F.S 0 p y z.1)) z.2)
      (gradFun (g z.1) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
        ((r i : ℝ≥0∞) * riemannianEDistOf (F.S.metric (-a)) o y)) z.2)
  let w : ι → Icc a b × F.M → ℝ := fun i z =>
    riemannianVolumeDensity (F.S.metric (-a)) (g z.1) z.2 * ψ z.1 * V i z
  have hi (i : ι) : Integrable (w i)
      (μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-a)))) :=
    integrable_ancient_perelmanDensity_cutoff_flux F hF p o ha μ ψ (r i)
  have habs : Tendsto (fun i => ∫ z, |w i z|
      ∂μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-a)))) l (𝓝 0) :=
    tendsto_integral_abs_ancient_perelmanDensity_cutoff_flux F hF p o ha μ ψ r hr
  have hlimw : Tendsto (fun i => ∫ z, w i z
      ∂μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-a)))) l (𝓝 0) := by
    apply squeeze_zero_norm (fun i => ?_) habs
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (w i)
  have heq (i : ι) : (∫ z, w i z
      ∂μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-a)))) =
      ∫ theta, ψ theta * ∫ x, V i (theta, x)
        ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g theta) ∂μ := by
    have hf : Integrable (fun z : Icc a b × F.M =>
        riemannianVolumeDensity (F.S.metric (-a)) (g z.1) z.2 • (ψ z.1 * V i z))
        (μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-a)))) := by
      convert hi i using 1
      funext z
      simp only [w, smul_eq_mul, mul_assoc]
    calc
      _ = ∫ z, riemannianVolumeDensity (F.S.metric (-a)) (g z.1) z.2 • (ψ z.1 * V i z)
          ∂μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-a))) := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp only [w, smul_eq_mul, mul_assoc]
      _ = ∫ theta, ∫ x, ψ theta * V i (theta, x)
          ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g theta) ∂μ :=
        integral_prod_volumeDensity_smul μ (F.S.metric (-a)) g (fun z => ψ z.1 * V i z) hf
      _ = _ := by simp only [integral_const_mul]
  simp_rw [heq] at hlimw
  exact hlimw
end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.RicciFlow.Entropy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private theorem ancient_perelmanDensity_upper_test_in_chart
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p a : F.M)
    {z : ℝ × E} (hz : z ∈ Ioi 0 ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 2 phi z) :
    let u := fun w : ℝ × E => perelmanDensity (Module.finrank ℝ E) w.1
      (fun x => redLength F.S 0 p x w.1) ((extChartAt I a).symm w.2)
    IsLocalMax (fun w => u w - phi w) z →
      fderiv ℝ phi z (1, 0) -
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (F.S.metric (-z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                ChartBridge.Christoffel.chartChristoffel (F.S.metric (-z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k))) +
        F.S.scalar (-z.1) ((extChartAt I a).symm z.2) * u z ≤ 0 := by
  let n := Module.finrank ℝ E
  let f := fun w : ℝ × E => redLength F.S 0 p ((extChartAt I a).symm w.2) w.1
  let A := fun i j => chartInvGramOnE (I := I) (F.S.metric (-z.1)) a i j z.2
  let B := fun i j k => ChartBridge.Christoffel.chartChristoffel (I := I) (F.S.metric (-z.1)) a i j k z.2
  let d : E := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (A i j * B i j k) • chartModelBasis E k
  have htime : 0 < z.1 := hz.1
  have hD (P : (ℝ × E) →L[ℝ] ℝ) : P (1, d) = P (1, 0) +
      ∑ i : Fin n, ∑ j : Fin n, A i j * ∑ k : Fin n, B i j k * P (0, chartModelBasis E k) := by
    have heq : ((1 : ℝ), d) = (1, (0 : E)) + (0, d) := by ext <;> simp
    rw [heq, map_add]
    change P (1, 0) + P ((ContinuousLinearMap.inr ℝ ℝ E) d) = _
    simp only [d, map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.inr_apply, Finset.mul_sum, mul_assoc]
  have hop (P : (ℝ × E) →L[ℝ] ℝ) (C : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) :
      P (1, d) - (∑ i : Fin n, ∑ j : Fin n, A i j * C (0, chartModelBasis E i) (0, chartModelBasis E j)) =
        P (1, 0) - ∑ i : Fin n, ∑ j : Fin n, A i j *
          (C (0, chartModelBasis E i) (0, chartModelBasis E j) -
            ∑ k : Fin n, B i j k * P (0, chartModelBasis E k)) := by
    rw [hD]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hquad (P : (ℝ × E) →L[ℝ] ℝ) :
      (∑ i : Fin n, ∑ j : Fin n, A i j * P (0, chartModelBasis E i) * P (0, chartModelBasis E j)) =
        ∑ i : Fin n, ∑ j : Fin n, A i j * P (0, chartModelBasis E j) * P (0, chartModelBasis E i) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  dsimp only
  intro hmax
  have hh := perelmanDensity_upper_test_of_conjugate_heat_lower_test n f htime d
    (chartModelBasis E) A (F.S.scalar (-z.1) ((extChartAt I a).symm z.2))
    (fun psi hpsi hmin => ?_) phi hphi hmax
  · rw [hop] at hh
    exact hh
  · have hq : (extChartAt I a).symm z.2 ∈ (chartAt H a).source := by
      simpa only [extChartAt_source] using (extChartAt I a).map_target hz.2
    have he : extChartAt I a ((extChartAt I a).symm z.2) = z.2 :=
      (extChartAt I a).right_inv hz.2
    have hp : (z.1, extChartAt I a ((extChartAt I a).symm z.2)) = z := by
      rw [he]
    have h := ancient_redLength_conjugate_heat_lower_test_in_chart F hF htime p a
      ((extChartAt I a).symm z.2) hq psi (hp.symm ▸ hpsi) (hp.symm ▸ hmin)
    rw [hop, hquad]
    simpa only [he, Prod.eta] using h

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

open Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private theorem exists_redLength_spacetime_lipschitz_bound_on_ball
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p o : F.M)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ x ∈ riemannianClosedBallOf (F.S.metric (-b)) o R,
      ∀ y ∈ riemannianClosedBallOf (F.S.metric (-b)) o R,
      ∀ s t : Icc a b,
        |redLength F.S 0 p x s - redLength F.S 0 p y t| ≤
          (K : ℝ) * ((riemannianEDistOf (F.S.metric (-b)) x y).toReal + |(s : ℝ) - t|) := by
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _ht, z, hz⟩ := hF.notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.metric t) z (by norm_num : 0 < 4) _ hz⟩
  let _ : ConnectedSpace F.M := hF.connected
  let g := F.S.metric (-b)
  have hb : 0 < b := ha.trans_le hab
  have hg : RiemannianMetricComplete g :=
    ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (F.atTime (-b)) (hF.complete (-b) (neg_nonpos.mpr hb.le))⟩
  let B := riemannianClosedBallOf g o R
  have hB : IsCompact B := hg.closedEBall_isCompact o R
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod hB).bddAbove_image
    ((continuousOn_redLength_space_time_of_ancient F hF p).mono
      (fun z hz => ⟨ha.trans_le hz.1.1, mem_univ _⟩))
  have hbound (x : F.M) (hx : x ∈ B) (t : Icc a b) :
      redLength F.S 0 p x t ≤ A := hA ⟨(t, x), ⟨t.2, hx⟩, rfl⟩
  have hratio : 1 ≤ b / a := (le_div_iff₀ ha).mpr (by simpa only [one_mul] using hab)
  obtain ⟨Kt, hKt⟩ := exists_lipschitzOnWith_redLength_rescaled_time F hF p (A := A) hratio
  let Ks : ℝ := Real.sqrt 3 / 2 * (Real.sqrt a)⁻¹
  have hKs : 0 ≤ Ks := by positivity
  let K : ℝ≥0 := ⟨Ks * (2 * Real.sqrt A) + (Kt : ℝ) / a, by positivity⟩
  refine ⟨K, ?_⟩
  intro x hx y hy s t
  have htime : |redLength F.S 0 p y s - redLength F.S 0 p y t| ≤
      ((Kt : ℝ) / a) * |(s : ℝ) - t| := by
    have hs : (s : ℝ) / a ∈ Icc 1 (b / a) :=
      ⟨(le_div_iff₀ ha).mpr (by simpa only [one_mul] using s.2.1), (div_le_div_iff_of_pos_right ha).mpr s.2.2⟩
    have ht : (t : ℝ) / a ∈ Icc 1 (b / a) :=
      ⟨(le_div_iff₀ ha).mpr (by simpa only [one_mul] using t.2.1), (div_le_div_iff_of_pos_right ha).mpr t.2.2⟩
    have hh := (hKt a ha y (hbound y hy ⟨a, le_rfl, hab⟩)).dist_le_mul _ hs _ ht
    simpa only [mul_div_cancel₀ _ ha.ne', Real.dist_eq, ← sub_div, abs_div,
      abs_of_pos ha, div_mul_eq_mul_div, mul_div_assoc] using hh
  have hspace : |Real.sqrt (redLength F.S 0 p x s) - Real.sqrt (redLength F.S 0 p y s)| ≤
      Ks * (riemannianEDistOf g x y).toReal := by
    have hs : 0 < (s : ℝ) := ha.trans_le s.2.1
    have hd := edistOf_mono (F.S.metric (-(s : ℝ))) g
      (fun z v => ancientModel_metric_inner_antitoneOn F hF z v
        (neg_nonpos.mpr hb.le) (neg_nonpos.mpr hs.le) (neg_le_neg s.2.2)) x y
    have hdr := ENNReal.toReal_mono (riemannianEDistOf_ne_top g x y) hd
    have hh := abs_sqrt_redLength_sub_le_rescaled_distance F hF p x y hs
    rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_inv] at hh
    calc
      _ ≤ Real.sqrt 3 / 2 * ((Real.sqrt (s : ℝ))⁻¹ *
          (riemannianEDistOf (F.S.metric (-(s : ℝ))) x y).toReal) := hh
      _ ≤ Real.sqrt 3 / 2 * ((Real.sqrt a)⁻¹ * (riemannianEDistOf g x y).toReal) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt s.2.1)) hdr
            ENNReal.toReal_nonneg (by positivity)) (by positivity)
      _ = _ := by dsimp only [Ks]; ring
  have hn (z : F.M) : 0 ≤ redLength F.S 0 p z s := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    apply div_nonneg _ (by positivity)
    apply lCost_nonneg_of_scalar_nonneg F.S 0 (ha.le.trans s.2.1)
    intro r hr w
    simpa only [zero_sub] using (hC (-r) (neg_nonpos.mpr hr.1) w).1
  have hsum : Real.sqrt (redLength F.S 0 p x s) + Real.sqrt (redLength F.S 0 p y s) ≤
      2 * Real.sqrt A := by
    linarith only [Real.sqrt_le_sqrt (hbound x hx s), Real.sqrt_le_sqrt (hbound y hy s)]
  have hspace' : |redLength F.S 0 p x s - redLength F.S 0 p y s| ≤
      Ks * (2 * Real.sqrt A) * (riemannianEDistOf g x y).toReal := by
    have heq : redLength F.S 0 p x s - redLength F.S 0 p y s =
        (Real.sqrt (redLength F.S 0 p x s) - Real.sqrt (redLength F.S 0 p y s)) *
          (Real.sqrt (redLength F.S 0 p x s) + Real.sqrt (redLength F.S 0 p y s)) := by
      nlinarith only [Real.sq_sqrt (hn x), Real.sq_sqrt (hn y)]
    calc
      _ = |Real.sqrt (redLength F.S 0 p x s) - Real.sqrt (redLength F.S 0 p y s)| *
          (Real.sqrt (redLength F.S 0 p x s) + Real.sqrt (redLength F.S 0 p y s)) := by
        rw [heq, abs_mul, abs_of_nonneg (by positivity :
          0 ≤ Real.sqrt (redLength F.S 0 p x s) + Real.sqrt (redLength F.S 0 p y s))]
      _ ≤ (Ks * (riemannianEDistOf g x y).toReal) * (2 * Real.sqrt A) :=
        mul_le_mul hspace hsum (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ |redLength F.S 0 p x s - redLength F.S 0 p y s| +
        |redLength F.S 0 p y s - redLength F.S 0 p y t| := abs_sub_le _ _ _
    _ ≤ Ks * (2 * Real.sqrt A) * (riemannianEDistOf g x y).toReal +
        ((Kt : ℝ) / a) * |(s : ℝ) - t| := add_le_add hspace' htime
    _ ≤ _ := by
      change _ ≤ (Ks * (2 * Real.sqrt A) + (Kt : ℝ) / a) *
        ((riemannianEDistOf g x y).toReal + |(s : ℝ) - t|)
      nlinarith only [mul_nonneg (show 0 ≤ Ks * (2 * Real.sqrt A) by positivity)
        (abs_nonneg ((s : ℝ) - t)), mul_nonneg (show 0 ≤ (Kt : ℝ) / a by positivity)
        (ENNReal.toReal_nonneg (a := riemannianEDistOf g x y))]

private theorem ancient_redLength_locallyLipschitzOn_in_chart
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p alpha : F.M) :
    LocallyLipschitzOn (Ioi 0 ×ˢ (extChartAt I alpha).target)
      (fun z : ℝ × E => redLength F.S 0 p ((extChartAt I alpha).symm z.2) z.1) := by
  let _ : ConnectedSpace F.M := hF.connected
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace F.M := ChartedSpace.locallyCompactSpace H F.M
  intro z hz
  let a := z.1 / 2
  let b := z.1 + 1
  have ha : 0 < a := half_pos hz.1
  have haz : a < z.1 := half_lt_self hz.1
  have hzb : z.1 < b := by dsimp only [b]; linarith
  have hab : a ≤ b := (haz.trans hzb).le
  let ell : F.M × Icc a b → ℝ := fun w => redLength F.S 0 p w.1 w.2
  have hLip := DifferentialGeometry.Geometry.Metric.ChartLipschitz.locallyLipschitzOn_comp_extChartAt_symm_of_spacetime_bounds
    (F.S.metric (-b)) p hab ell
    (fun R _ => exists_redLength_spacetime_lipschitz_bound_on_ball F hF p p ha hab R) alpha
  obtain ⟨K, U, hU, hKU⟩ := hLip ⟨mem_univ _, hz.2⟩
  have hUn : U ∈ 𝓝[Ioi 0 ×ˢ (extChartAt I alpha).target] z :=
    nhdsWithin_mono _ (prod_mono (subset_univ _) Subset.rfl) hU
  have ht : {w : ℝ × E | w.1 ∈ Ioo a b} ∈ 𝓝 z :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨haz, hzb⟩)
  refine ⟨K, U ∩ {w : ℝ × E | w.1 ∈ Ioo a b},
    inter_mem hUn (mem_nhdsWithin_of_mem_nhds ht), ?_⟩
  intro x hx y hy
  have h := hKU hx.1 hy.1
  simpa only [ell, projIcc_of_mem hab (Ioo_subset_Icc_self hx.2),
    projIcc_of_mem hab (Ioo_subset_Icc_self hy.2)] using h

private theorem ancient_perelmanDensity_locallyLipschitzOn_in_chart
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p alpha : F.M) :
    LocallyLipschitzOn (Ioi 0 ×ˢ (extChartAt I alpha).target)
      (fun z : ℝ × E => Entropy.perelmanDensity (Module.finrank ℝ E) z.1
        (fun x => redLength F.S 0 p x z.1) ((extChartAt I alpha).symm z.2)) :=
  Entropy.locallyLipschitzOn_perelmanDensity
    LipschitzWith.prod_fst.locallyLipschitz.locallyLipschitzOn
    (ancient_redLength_locallyLipschitzOn_in_chart F hF p alpha)
    (fun _ hz => hz.1) (Module.finrank ℝ E)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

open Set MeasureTheory
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates DifferentialGeometry.Analysis.Integration.Measure Entropy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private theorem ancient_perelmanDensity_weak_le_in_chart
    [MeasurableSpace (ℝ × E)] [BorelSpace (ℝ × E)]
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p a : F.M)
    (μ : Measure (ℝ × E)) [μ.IsAddHaarMeasure]
    {φ : ℝ × E → ℝ} (hφ : LocallyLipschitzOn (Ioi 0 ×ˢ (extChartAt I a).target) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioi 0 ×ˢ (extChartAt I a).target)
    (hφ0 : ∀ x, 0 ≤ φ x) :
    let u := fun w : ℝ × E => perelmanDensity (Module.finrank ℝ E) w.1
      (fun x => redLength F.S 0 p x w.1) ((extChartAt I a).symm w.2)
    let ρ := fun w : ℝ × E => Chart.chartDensityOnE (F.S.metric (-w.1)) a w.2
    let A := fun w : ℝ × E => fun i j : Fin (Module.finrank ℝ E) =>
      chartInvGramOnE (F.S.metric (-w.1)) a i j w.2;
    (∑ i, ∑ j, ∫ w, (A w i j * ρ w) * lineDeriv ℝ u w (0, chartModelBasis E j) *
      fderiv ℝ φ w (0, chartModelBasis E i) ∂μ) ≤
        ∫ w, ρ w * u w * fderiv ℝ φ w (1, 0) ∂μ := by
  have hu := (ancient_perelmanDensity_locallyLipschitzOn_in_chart F hF p a).mono
    (_root_.Set.prod_mono Subset.rfl interior_subset)
  have hreg : ∀ t ∈ Ioi (0 : ℝ), 0 - t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := by
    intro t ht
    simpa only [zero_sub, DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, mem_Iio] using neg_neg_of_pos ht
  have hs : tsupport φ ⊆ Ioi 0 ×ˢ interior (extChartAt I a).target := by
    simpa only [(isOpen_extChartAt_target (I := I) a).interior_eq] using hφs
  have hh := conjugate_heat_weak_le_in_chart_of_upper_tests F.S F.isSolution 0 isOpen_Ioi hreg a
    hu (fun z hz phi hphi hm => ?_) μ
    (hφ.mono (_root_.Set.prod_mono Subset.rfl interior_subset)) hφc hs hφ0
  · simpa only [zero_sub] using hh
  · simpa only [zero_sub] using ancient_perelmanDensity_upper_test_in_chart F hF p a
      ⟨hz.1, interior_subset hz.2⟩ phi hphi hm

private theorem ancient_perelmanDensity_tensor_weak_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (R : SmoothRiemannianMetric I F.M)
    (χ : C(F.M, ℝ)) (hχc : HasCompactSupport (χ : F.M → ℝ)) (hχ0 : ∀ x, 0 ≤ χ x)
    {C : ℝ≥0} (hχ : ∀ x y, edist (χ x) (χ y) ≤ C * riemannianEDistOf R x y)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ioi 0) (hψ0 : ∀ t, 0 ≤ ψ t) :
    let u := fun t => perelmanDensity (Module.finrank ℝ E) t
      (fun x => redLength F.S 0 p x t)
    let g := fun t => F.S.metric (-t)
    Integrable (fun t => ψ t * ∫ x, (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) χ x)
      ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t)) volume ∧
    Integrable (fun t => deriv ψ t * ∫ x, u t x * χ x
      ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t)) volume ∧
    (∫ t, ψ t * ∫ x, (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) χ x)
      ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t)) ≤
      ∫ t, deriv ψ t * ∫ x, u t x * χ x
        ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t) := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace F.M := ChartedSpace.locallyCompactSpace H F.M
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hc (t : ℝ) : Continuous
      (perelmanDensity (Module.finrank ℝ E) t (fun x => redLength F.S 0 p x t)) := by
    have hl : Continuous (fun x => redLength F.S 0 p x t) := by
      by_cases ht : 0 < t
      · exact continuous_redLength_of_ancient F hF p ht
      · simp only [redLength, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ht), mul_zero, div_zero]
        exact continuous_const
    exact continuous_const.mul (Real.continuous_exp.comp hl.neg)
  let u : ℝ → C(F.M, ℝ) := fun t =>
    ⟨perelmanDensity (Module.finrank ℝ E) t (fun x => redLength F.S 0 p x t), hc t⟩
  apply Analysis.Parabolic.integral_tensor_test_le_of_chart_weak_le isOpen_Ioi
    (fun t => F.S.metric (-t)) u
    (fun alpha => ancient_perelmanDensity_locallyLipschitzOn_in_chart F hF p alpha)
    (fun alpha i j => ?_)
    (fun alpha phi hphi hphic hphis hphi0 => ancient_perelmanDensity_weak_le_in_chart F hF p alpha
      (volume.prod (Chart.modelHaar (E := E))) hphi hphic hphis hphi0)
    R χ hχc hχ0 hχ hψ hψc hψs hψ0
  have hmap : ContinuousOn (fun z : ℝ × F.M => (-z.1, z.2))
      (Ioi 0 ×ˢ (trivializationAt E (TangentSpace I) alpha).baseSet) :=
    (continuous_fst.neg.prodMk continuous_snd).continuousOn
  have hmaps : MapsTo (fun z : ℝ × F.M => (-z.1, z.2))
      (Ioi 0 ×ˢ (trivializationAt E (TangentSpace I) alpha).baseSet)
      (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier ×ˢ (trivializationAt E (TangentSpace I) alpha).baseSet) :=
    fun z hz => ⟨show -z.1 ≤ 0 from neg_nonpos.mpr hz.1.le, hz.2⟩
  have hgram := (F.isSolution.smoothMetric.chartGramMatrix_continuousOn_carrier alpha i j).comp hmap hmaps
  exact hgram

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Filter Set _root_.MeasureTheory _root_.Bundle
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Analysis.Integration.Measure Entropy
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Comparison.Distance
open scoped _root_.Manifold ContDiff ENNReal NNReal _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
local instance instMeasurableSpaceAncientReducedDensityHeatEquation : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

private theorem tendsto_ancient_cutoff_tensor_mass
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p o : F.M)
    {a b : ℝ} (ha : 0 < a) {c : ℝ≥0∞}
    (hmass : ∀ t ∈ Icc a b, intrinsicReducedVolume F.S 0 p t = c)
    (μ : Measure (Icc a b)) [IsFiniteMeasure μ] (ψ : C(Icc a b, ℝ))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (r : ι → ℝ≥0) (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => ∫ t : Icc a b, ψ t *
      ∫ x : F.M, perelmanDensity (Module.finrank ℝ E) t (fun y => redLength F.S 0 p y t) x *
        Analysis.Calculus.Cutoff.Profile.evalue
          ((r i : ℝ≥0∞) * riemannianEDistOf (F.S.metric (-a)) o x)
        ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-t)) ∂μ)
      l (𝓝 ((∫ t, ψ t ∂μ) * c.toReal)) := by
  let _ : ConnectedSpace F.M := hF.connected
  let R := F.S.metric (-a)
  let g : Icc a b → SmoothRiemannianMetric I F.M := fun t => F.S.metric (-t)
  let u : Icc a b → F.M → ℝ := fun t =>
    perelmanDensity (Module.finrank ℝ E) t (fun y => redLength F.S 0 p y t)
  let χ : ι → F.M → ℝ := fun i x => Analysis.Calculus.Cutoff.Profile.evalue
    ((r i : ℝ≥0∞) * riemannianEDistOf R o x)
  let w : ι → Icc a b × F.M → ℝ := fun i z =>
    χ i z.2 * (ψ z.1 * (riemannianVolumeDensity R (g z.1) z.2 * u z.1 z.2))
  have hm : Integrable (fun z : Icc a b × F.M =>
      riemannianVolumeDensity R (g z.1) z.2 * u z.1 z.2)
      (μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) R)) :=
    integrable_ancient_perelmanDensity F hF p ha μ R
  have hp := hm.bdd_mul (c := ‖ψ‖) (ψ.continuous.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun z => ψ.norm_coe_le_norm z.1)
  have hi (i : ι) : Integrable (w i)
      (μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) R)) := by
    have hc : Continuous (fun z : Icc a b × F.M => χ i z.2) :=
      Analysis.Calculus.Cutoff.Profile.continuous_evalue.comp
        ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
          ((continuous_riemannianEDist R o).comp continuous_snd))
    exact hp.bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Analysis.Calculus.Cutoff.Profile.evalue_mem_Icc _).1]
      exact (Analysis.Calculus.Cutoff.Profile.evalue_mem_Icc _).2)
  have hu (t : Icc a b) : Continuous (u t) := by
    have hl : Continuous (fun x : F.M => redLength F.S 0 p x t) :=
      (continuousOn_redLength_space_time_of_ancient F hF p).comp_continuous
        (continuous_const.prodMk continuous_id) (fun x => ⟨ha.trans_le t.property.1, mem_univ x⟩)
    exact continuous_const.mul (Real.continuous_exp.comp hl.neg)
  have hM (t : Icc a b) : (∫ x, u t x
      ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t)) = c.toReal := by
    have ht : 0 < (t : ℝ) := ha.trans_le t.property.1
    have hnonneg (x : F.M) : 0 ≤ u t x :=
      (mul_pos (prefactor_pos _ ht) (Real.exp_pos _)).le
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg) (hu t).aestronglyMeasurable]
    apply congrArg ENNReal.toReal
    have h := LGeometry.ReducedVolume.intrinsicReducedVolume_eq_normalizedShrinkerMass F.S 0 p ht
    rw [normalizedShrinkerMass_scaleMetric_inv_eq_lintegral_perelmanDensity _ ht, zero_sub] at h
    exact h.symm.trans (hmass t t.property)
  have htotal : (∫ z : Icc a b × F.M,
      ψ z.1 * (riemannianVolumeDensity R (g z.1) z.2 * u z.1 z.2)
      ∂μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) R)) = (∫ t, ψ t ∂μ) * c.toReal := by
    have hh : Integrable (fun z : Icc a b × F.M =>
        riemannianVolumeDensity R (g z.1) z.2 • (ψ z.1 * u z.1 z.2))
        (μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) R)) := by
      apply hp.congr
      filter_upwards [] with z
      simp only [smul_eq_mul, Function.comp_apply]
      ring
    calc
      _ = ∫ z : Icc a b × F.M, riemannianVolumeDensity R (g z.1) z.2 • (ψ z.1 * u z.1 z.2)
          ∂μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) R) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [smul_eq_mul]
        ring
      _ = ∫ t, ∫ x, ψ t * u t x ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t) ∂μ :=
        integral_prod_volumeDensity_smul μ R g (fun z => ψ z.1 * u z.1 z.2) hh
      _ = _ := by simp only [integral_const_mul, hM, integral_mul_const]
  have hlimit := Analysis.Integration.Integral.tendsto_integral_evalue_smul
    ((continuous_riemannianEDist R o).comp continuous_snd).aemeasurable
    (Eventually.of_forall fun z => riemannianEDistOf_ne_top R o z.2) hp r hr
  simp only [Function.comp_apply] at hlimit
  rw [htotal] at hlimit
  have heq (i : ι) : (∫ z, w i z
      ∂μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) R)) =
      ∫ t, ψ t * ∫ x, u t x * χ i x
        ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t) ∂μ := by
    have hf : Integrable (fun z : Icc a b × F.M =>
        riemannianVolumeDensity R (g z.1) z.2 • (ψ z.1 * (u z.1 z.2 * χ i z.2)))
        (μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) R)) := by
      apply (hi i).congr
      filter_upwards [] with z
      dsimp only [w]
      rw [smul_eq_mul]
      ring
    calc
      _ = ∫ z, riemannianVolumeDensity R (g z.1) z.2 • (ψ z.1 * (u z.1 z.2 * χ i z.2))
          ∂μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) R) := by
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp only [w]
        rw [smul_eq_mul]
        ring
      _ = ∫ t, ∫ x, ψ t * (u t x * χ i x)
          ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t) ∂μ :=
        integral_prod_volumeDensity_smul μ R g (fun z => ψ z.1 * (u z.1 z.2 * χ i z.2)) hf
      _ = _ := by simp only [integral_const_mul]
  change Tendsto (fun i => ∫ z, w i z
    ∂μ.prod (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) R)) l (𝓝 _) at hlimit
  simp_rw [heq] at hlimit
  exact hlimit

private theorem tendsto_ancient_cutoff_defect
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p o : F.M)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {c : ℝ≥0∞}
    (hmass : ∀ t ∈ Icc a b, intrinsicReducedVolume F.S 0 p t = c)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψs : tsupport ψ ⊆ Ioo a b)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (r : ι → ℝ≥0) (hr : Tendsto r l (𝓝 0)) :
    let u := fun t => perelmanDensity (Module.finrank ℝ E) t
      (fun x => redLength F.S 0 p x t)
    let g := fun t => F.S.metric (-t)
    let χ := fun i x => Analysis.Calculus.Cutoff.Profile.evalue
      ((r i : ℝ≥0∞) * riemannianEDistOf (F.S.metric (-a)) o x)
    Tendsto (fun i =>
      (∫ t, deriv ψ t * ∫ x, u t x * χ i x
        ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t)) -
      ∫ t, ψ t * ∫ x, (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) (χ i) x)
        ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t)) l (𝓝 0) := by
  let μ : MeasureTheory.Measure (Icc a b) := volume.comap Subtype.val
  let _ : IsFiniteMeasure μ := by
    let _ : MeasureSpace (Icc a b) := Measure.Subtype.measureSpace
    constructor
    change (volume.comap (Subtype.val : Icc a b → ℝ)) univ < ⊤
    rw [← Measure.Subtype.volume_def, Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top
  let ψ₀ : C(Icc a b, ℝ) := ⟨fun t => ψ t, hψ.continuous.comp continuous_subtype_val⟩
  let ψ₁ : C(Icc a b, ℝ) := ⟨fun t => deriv ψ t,
    (hψ.continuous_deriv le_rfl).comp continuous_subtype_val⟩
  have hm := tendsto_ancient_cutoff_tensor_mass F hF p o ha hmass μ ψ₁ r hr
  have hz : (∫ t : Icc a b, ψ₁ t ∂μ) = 0 := by
    change (∫ t : Icc a b, deriv ψ t ∂volume.comap Subtype.val) = 0
    rw [integral_subtype_comap measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab.le]
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hψ.differentiable (by norm_num) t)
      ((hψ.continuous_deriv le_rfl).intervalIntegrable a b)]
    have ha0 : ψ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hψs h).1.false)
    have hb0 : ψ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hψs h).2.false)
    rw [ha0, hb0, sub_self]
  rw [hz, zero_mul] at hm
  have hf := tendsto_integral_ancient_perelmanDensity_cutoff_flux F hF p o ha μ ψ₀ r hr
  have hresult := hm.sub hf
  simp only [sub_zero] at hresult
  have hψcc : tsupport ψ ⊆ Icc a b := hψs.trans Ioo_subset_Icc_self
  have hdcc : tsupport (deriv ψ) ⊆ Icc a b := tsupport_deriv_subset.trans hψcc
  have heq (φ : ℝ → ℝ) (f : ℝ → ℝ) (hs : tsupport φ ⊆ Icc a b) :
      (∫ t : Icc a b, φ t * f t ∂μ) = ∫ t, φ t * f t := by
    exact Analysis.integral_subtype_comap_smul_eq_of_tsupport_subset φ f hs
  convert hresult using 1
  funext i
  congr 1
  · rw [← heq (deriv ψ) _ hdcc]
    apply integral_congr_ae
    filter_upwards [] with theta
    simp only [ψ₁, ContinuousMap.coe_mk]
  · rw [← heq ψ _ hψcc]
    apply integral_congr_ae
    filter_upwards [] with theta
    simp only [ψ₀, ContinuousMap.coe_mk]

private theorem integrable_ancient_cutoff_flux_slice
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p o : F.M)
    {a b : ℝ} (ha : 0 < a) (r : ℝ≥0) (t : Icc a b) :
    Integrable (fun x : F.M => (F.S.metric (-t)).inner x
      (gradFun (F.S.metric (-t))
        (perelmanDensity (Module.finrank ℝ E) t (fun y => redLength F.S 0 p y t)) x)
      (gradFun (F.S.metric (-t)) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
        ((r : ℝ≥0∞) * riemannianEDistOf (F.S.metric (-a)) o y)) x))
      (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (-t))) := by
  let _ := Riemannian.riemannianVolumeMeasure_sigmaFinite (F.S.metric (-a))
  let ψ : C(Icc a b, ℝ) := ⟨fun _ => 1, continuous_const⟩
  have hi := integrable_ancient_perelmanDensity_cutoff_flux F hF p o ha (Measure.dirac t) ψ r
  simp only [ψ, ContinuousMap.coe_mk, mul_one] at hi
  have hi' := hi.prod_right_ae
  rw [ae_dirac_eq] at hi'
  exact (integrable_riemannianVolumeMeasure_iff (F.S.metric (-a))
    (F.S.metric (-t)) _).mpr hi'

private theorem continuous_ancient_density_slice
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M) (t : ℝ) :
    Continuous (perelmanDensity (Module.finrank ℝ E) t (fun x => redLength F.S 0 p x t)) := by
  have hl : Continuous (fun x => redLength F.S 0 p x t) := by
    by_cases ht : 0 < t
    · exact continuous_redLength_of_ancient F hF p ht
    · simp only [redLength, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ht), mul_zero, div_zero]
      exact continuous_const
  exact continuous_const.mul (Real.continuous_exp.comp hl.neg)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Filter Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates DifferentialGeometry.Analysis.Integration.Measure Entropy
open scoped _root_.Manifold ContDiff _root_.Topology NNReal ENNReal
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
local instance instMeasurableSpaceAncientReducedDensityHeatEquation2 : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

private theorem ancient_perelmanDensity_tensor_weak_eq_in_chart_of_constant_reducedVolume
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {c : ℝ≥0∞}
    (hmass : ∀ t ∈ Icc a b, intrinsicReducedVolume F.S 0 p t = c)
    (α : F.M) (χ : C(F.M, ℝ)) (hχc : HasCompactSupport (χ : F.M → ℝ)) (hχ0 : ∀ x, 0 ≤ χ x)
    (hχsm : ContMDiff I 𝓘(ℝ) ∞ (χ : F.M → ℝ))
    (hχs : tsupport (χ : F.M → ℝ) ⊆ (chartAt H α).source)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ioo a b) (hψ0 : ∀ t, 0 ≤ ψ t) :
    let u := fun t => perelmanDensity (Module.finrank ℝ E) t
      (fun x => redLength F.S 0 p x t)
    let g := fun t => F.S.metric (-t)
    Integrable (fun t => ψ t * ∫ x, (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) χ x)
      ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t)) volume ∧
    Integrable (fun t => deriv ψ t * ∫ x, u t x * χ x
      ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t)) volume ∧
    (∫ t, ψ t * ∫ x, (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) χ x)
      ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t)) =
      ∫ t, deriv ψ t * ∫ x, u t x * χ x
        ∂Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t) := by
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _ht, z, hz⟩ := hF.notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.metric t) z (by norm_num : 0 < 4) _ hz⟩
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace F.M := ChartedSpace.locallyCompactSpace H F.M
  let _ : ConnectedSpace F.M := hF.connected
  let u : ℝ → C(F.M, ℝ) := fun t =>
    ⟨perelmanDensity (Module.finrank ℝ E) t (fun x => redLength F.S 0 p x t),
      continuous_ancient_density_slice F hF p t⟩
  let g : ℝ → SmoothRiemannianMetric I F.M := fun t => F.S.metric (-t)
  have hR : RiemannianMetricComplete (F.S.metric (-a)) :=
    ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (F.atTime (-a)) (hF.complete (-a) (neg_nonpos.mpr ha.le))⟩
  obtain ⟨Cχ, hCχ⟩ := DifferentialGeometry.Geometry.Operator.Gradient.exists_lipschitz_constant_of_smooth_compact_support
    (F.S.metric (-a)) hR hχsm hχc
  have hψpos : tsupport ψ ⊆ Ioi 0 := fun t ht => ha.trans (hψs ht).1
  have hwχ := ancient_perelmanDensity_tensor_weak_le F hF p (F.S.metric (-a))
    χ hχc hχ0 hCχ hψ hψc hψpos hψ0
  refine ⟨hwχ.1, hwχ.2.1, ?_⟩
  let r : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr0 (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  let ζ : ℕ → C(F.M, ℝ) := fun n =>
    ⟨fun x => Analysis.Calculus.Cutoff.Profile.evalue
      ((r n : ℝ≥0∞) * riemannianEDistOf (F.S.metric (-a)) F.basepoint x),
      Analysis.Calculus.Cutoff.Profile.continuous_evalue.comp
        ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
          (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (F.S.metric (-a)) F.basepoint))⟩
  have hu : LocallyLipschitzOn (Ioo a b ×ˢ (extChartAt I α).target)
      (fun z : ℝ × E => u z.1 ((extChartAt I α).symm z.2)) :=
    (ancient_perelmanDensity_locallyLipschitzOn_in_chart F hF p α).mono
      (fun _ hw => ⟨ha.trans hw.1.1, hw.2⟩)
  have hχi (t : ℝ) (ht : t ∈ Ioo a b) :
      Integrable (fun x => (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) χ x))
        (Riemannian.riemannianVolumeMeasure (I := I) (M := F.M) (g t)) := by
    have hus : LocallyLipschitzOn (extChartAt I α).target (scalarOnE (I := I) α (u t)) := by
      apply locallyLipschitzOn_iff_restrict.mpr
      have hmap : LipschitzWith 1 (fun x : (extChartAt I α).target =>
          (⟨(t, x.1), ht, x.2⟩ : Ioo a b ×ˢ (extChartAt I α).target)) := by
        simpa only [one_mul, Function.comp_apply] using
          ((LipschitzWith.prodMk_left t).comp (LipschitzWith.subtype_val (extChartAt I α).target)).subtype_mk
            (fun x => ⟨ht, x.2⟩)
      have hh : LocallyLipschitz
          (((Ioo a b ×ˢ (extChartAt I α).target).domRestrict
            (fun z : ℝ × E => u z.1 ((extChartAt I α).symm z.2))) ∘
            (fun x : (extChartAt I α).target =>
              (⟨(t, x.1), ht, x.2⟩ : Ioo a b ×ˢ (extChartAt I α).target))) :=
        hu.restrict.comp hmap.locallyLipschitz
      exact hh
    have hχchart : ContDiffOn ℝ 1 (scalarOnE (I := I) α χ) (extChartAt I α).target :=
      (scalarOnE_contDiffOn α hχsm).of_le (by simp)
    exact Analysis.integrable_inner_gradFun_of_locallyLipschitzOn_chart (g t) α (u t) χ hus
      (hχchart.locallyLipschitzOn_of_isOpen (isOpen_extChartAt_target (I := I) α)) hχc hχs
  apply Analysis.Parabolic.integral_tensor_test_eq_of_exhaustion (F.S.metric (-a)) g u hψs
    (fun η hηc hη0 hηL => by
      obtain ⟨Cη, hCη⟩ := hηL
      exact ancient_perelmanDensity_tensor_weak_le F hF p (F.S.metric (-a))
        η hηc hη0 hCη hψ hψc hψpos hψ0)
    χ hχc hχ0 ⟨Cχ, hCχ⟩ hχi ζ
    (fun n => DifferentialGeometry.Geometry.Comparison.hasCompactSupport_distance_cutoff
      (F.S.metric (-a)) hR F.basepoint (hr0 n))
    (fun n x => (Analysis.Calculus.Cutoff.Profile.evalue_mem_Icc _).1)
    (fun n => ⟨⟨Analysis.Calculus.Cutoff.Profile.derivBound, Analysis.Calculus.Cutoff.Profile.derivBound_nonneg⟩ * r n,
      DifferentialGeometry.Geometry.Comparison.edist_distance_cutoff_le (F.S.metric (-a)) F.basepoint (r n)⟩)
    (fun n t ht => ?_)
    (DifferentialGeometry.Geometry.Comparison.eventually_distance_cutoff_eq_one_on_isCompact
      (F.S.metric (-a)) F.basepoint hχc r hr)
    (tendsto_ancient_cutoff_defect F hF p F.basepoint ha hab hmass hψ hψs r hr)
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hi := integrable_ancient_cutoff_flux_slice F hF p F.basepoint ha (r n) ⟨t, ht'⟩
  simpa only [g, u, ζ, ContinuousMap.coe_mk] using hi

local instance instMeasurableSpaceAncientReducedDensityHeatEquation3 : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private theorem ancient_perelmanDensity_weak_eq_in_chart_of_constant_reducedVolume
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {c : ℝ≥0∞}
    (hmass : ∀ t ∈ Icc a b, intrinsicReducedVolume F.S 0 p t = c)
    (α : F.M) {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ (extChartAt I α).target) :
    let u := fun w : ℝ × E => perelmanDensity (Module.finrank ℝ E) w.1
      (fun x => redLength F.S 0 p x w.1) ((extChartAt I α).symm w.2)
    let ρ := fun w : ℝ × E => Chart.chartDensityOnE (F.S.metric (-w.1)) α w.2
    let A := fun w : ℝ × E => fun i j : Fin (Module.finrank ℝ E) =>
      chartInvGramOnE (F.S.metric (-w.1)) α i j w.2;
    (∑ i, ∑ j, ∫ w, (A w i j * ρ w) * lineDeriv ℝ u w (0, chartModelBasis E j) *
      fderiv ℝ φ w (0, chartModelBasis E i) ∂volume.prod (Chart.modelHaar (E := E))) =
        ∫ w, ρ w * u w * fderiv ℝ φ w (1, 0) ∂volume.prod (Chart.modelHaar (E := E)) := by
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _ht, z, hz⟩ := hF.notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.metric t) z (by norm_num : 0 < 4) _ hz⟩
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace F.M := ChartedSpace.locallyCompactSpace H F.M
  let u : ℝ → C(F.M, ℝ) := fun t =>
    ⟨perelmanDensity (Module.finrank ℝ E) t (fun x => redLength F.S 0 p x t),
      continuous_ancient_density_slice F hF p t⟩
  apply Analysis.Parabolic.integral_chart_test_eq_of_tensor_test
    (I := I) (M := F.M) (J := Ioo a b) isOpen_Ioo
    (fun t => F.S.metric (-t)) α u
    ((ancient_perelmanDensity_locallyLipschitzOn_in_chart F hF p α).mono
      (fun _ hw => ⟨ha.trans hw.1.1, hw.2⟩))
    (fun i j => ?_)
    (fun ψ hψ hψc hψs hψ0 => ancient_perelmanDensity_weak_le_in_chart F hF p α
      (volume.prod (Chart.modelHaar (E := E)))
      ((hψ.of_le (by simp) : ContDiff ℝ 1 ψ).locallyLipschitz.locallyLipschitzOn)
      hψc (hψs.trans (_root_.Set.prod_mono (fun _ ht => ha.trans ht.1) Subset.rfl)) hψ0)
    (fun χ hχsm hχc hχs hχ0 ψ hψ hψc hψs hψ0 =>
      (ancient_perelmanDensity_tensor_weak_eq_in_chart_of_constant_reducedVolume
        F hF p ha hab hmass α χ hχc hχ0 hχsm hχs (hψ.of_le (by simp)) hψc hψs hψ0).2.2)
    hφ hφc hφs
  have hmap : ContinuousOn (fun z : ℝ × F.M => (-z.1, z.2))
      (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    (continuous_fst.neg.prodMk continuous_snd).continuousOn
  have hmaps : MapsTo (fun z : ℝ × F.M => (-z.1, z.2))
      (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)
      (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    fun z hz => ⟨show -z.1 ≤ 0 from neg_nonpos.mpr (ha.trans hz.1.1).le, hz.2⟩
  have hc : ContinuousOn
      ((fun z : ℝ × F.M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (F.S.metric z.1) α z.2 i j) ∘
        (fun z : ℝ × F.M => (-z.1, z.2)))
      (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    (F.isSolution.smoothMetric.chartGramMatrix_continuousOn_carrier α i j).comp hmap hmaps
  exact hc

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

open Set Filter MeasureTheory
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates DifferentialGeometry.Analysis.Integration.Measure Entropy
open scoped _root_.Manifold ContDiff _root_.Topology NNReal ENNReal
universe u uH
variable {n : ℕ} {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [I.Boundaryless]
  (F : PointedFlowData.{u, 0, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private theorem ancient_density_contDiffOn_in_chart_of_constant_reducedVolume
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {c : ℝ≥0∞}
    (hmass : ∀ t ∈ Icc a b, intrinsicReducedVolume F.S 0 p t = c) (α : F.M) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ × EuclideanSpace ℝ (Fin n) => perelmanDensity n w.1
        (fun x => redLength F.S 0 p x w.1) ((extChartAt I α).symm w.2))
      (Ioo a b ×ˢ (extChartAt I α).target) := by
  let _ : NeZero n := ⟨by
    have hn := neZero_finrank_of_isAncientKappaSolution F hF
    simpa only [finrank_euclideanSpace_fin] using hn.out⟩
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace F.M := ChartedSpace.locallyCompactSpace H F.M
  let Dr := Analysis.TimeInterval.RealTimeInterval.openInfinite 0 1 zero_lt_one
  have hGrev : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn Dr (fun t => F.S.metric (-t)) :=
    F.isSolution.smoothMetric.comp_time contDiff_id.neg.contDiffOn continuous_id.neg.continuousOn
      (fun t ht => show -t < 0 from neg_neg_of_pos ht)
      (fun t ht => show -t ≤ 0 from neg_nonpos.mpr ht.le)
  have hu := (ancient_perelmanDensity_locallyLipschitzOn_in_chart F hF p α).mono
    (show Ioo a b ×ˢ (extChartAt I α).target ⊆ Ioi 0 ×ˢ (extChartAt I α).target from
      fun _ hw => ⟨ha.trans hw.1.1, hw.2⟩)
  apply Analysis.Parabolic.contDiffOn_of_chart_weak_equation hGrev
    (fun t ht => ha.trans ht.1) α (isOpen_extChartAt_target (I := I) α)
    (by rw [(isOpen_extChartAt_target (I := I) α).interior_eq])
    (by simpa using hu)
  intro φ hφ hφc hφs
  simpa using (ancient_perelmanDensity_weak_eq_in_chart_of_constant_reducedVolume
    F hF p ha hab hmass α hφ hφc hφs).symm

private theorem ancient_perelmanDensity_contMDiffOn_of_constant_reducedVolume
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {c : ℝ≥0∞}
    (hmass : ∀ t ∈ Icc a b, intrinsicReducedVolume F.S 0 p t = c) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun w : ℝ × F.M => perelmanDensity n w.1 (fun x => redLength F.S 0 p x w.1) w.2)
      (Ioo a b ×ˢ univ) := by
  intro w hw
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_source, ModelWithCorners.Boundaryless.range_eq_univ,
    contMDiffWithinAt_univ]
  have hz : (w.1, extChartAt I w.2 w.2) ∈ Ioo a b ×ˢ (extChartAt I w.2).target :=
    ⟨hw.1, mem_extChartAt_target (I := I) w.2⟩
  have h := ((ancient_density_contDiffOn_in_chart_of_constant_reducedVolume F hF p ha hab hmass w.2).contDiffAt
      ((isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) w.2)).mem_nhds hz)).contMDiffAt
  simpa only [Function.comp_def, extChartAt_prod, PartialEquiv.prod_coe_symm,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    extChartAt_coe_symm, Function.id_def, PartialEquiv.prod_coe] using h

private theorem ancient_redLength_contMDiffOn_of_constant_reducedVolume
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {c : ℝ≥0∞}
    (hmass : ∀ t ∈ Icc a b, intrinsicReducedVolume F.S 0 p t = c) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun w : ℝ × F.M => redLength F.S 0 p w.2 w.1) (Ioo a b ×ˢ univ) := by
  have hu := ancient_perelmanDensity_contMDiffOn_of_constant_reducedVolume F hF p ha hab hmass
  have ht (w : ℝ × F.M) (hw : w ∈ Ioo a b ×ˢ (univ : Set F.M)) : 0 < w.1 := ha.trans hw.1.1
  have hp (w : ℝ × F.M) (hw : w ∈ Ioo a b ×ˢ (univ : Set F.M)) :
      0 < perelmanDensity n w.1 (fun x => redLength F.S 0 p x w.1) w.2 :=
    mul_pos (prefactor_pos _ (ht w hw)) (Real.exp_pos _)
  have hf := contMDiffOn_perelmanPotential n
    (u := fun r => perelmanDensity n r (fun x => redLength F.S 0 p x r)) hu ht hp
  apply hf.congr
  intro w hw
  exact (congrFun (potential_density n (ht w hw) (fun x => redLength F.S 0 p x w.1)) w.2).symm

private theorem ancient_perelmanDensity_isHeatPotOn_of_constant_reducedVolume
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {c : ℝ≥0∞}
    (hmass : ∀ t ∈ Icc a b, intrinsicReducedVolume F.S 0 p t = c) :
    Analysis.Parabolic.IsHeatPotOn
      (Analysis.TimeInterval.RealTimeInterval.openInterval a b ((a + b) / 2) ⟨by linarith, by linarith⟩)
      (reverseFamily (DifferentialGeometry.Geometry.Metric.Family.flowG F.S) 0) (fun r x => -F.S.scalar (-r) x)
      (fun r => perelmanDensity n r (fun x => redLength F.S 0 p x r)) := by
  have hu := ancient_perelmanDensity_contMDiffOn_of_constant_reducedVolume F hF p ha hab hmass
  refine ⟨hu, hu.continuousOn, ?_, ?_⟩
  · intro t ht
    have h := hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (s := (univ : Set F.M)) (fun y _ => ⟨ht, mem_univ y⟩)
    exact contMDiffOn_univ.mp h
  · intro t ht x
    have he := hasDerivAt_of_conjugate_heat_weak_equation F.S F.isSolution 0
      (u := fun r => perelmanDensity n r (fun x => redLength F.S 0 p x r)) isOpen_Ioo
      (fun r hr => show 0 - r < 0 from sub_neg.mpr (ha.trans hr.1)) hu (by
        intro α φ hφ hφc hφs
        simpa only [zero_sub, finrank_euclideanSpace_fin] using
          (ancient_perelmanDensity_weak_eq_in_chart_of_constant_reducedVolume
            F hF p ha hab hmass α hφ hφc hφs).symm) ht x
    simpa only [sub_eq_add_neg, zero_add, neg_mul] using he

private theorem ancient_redLength_gradientRicciSoliton_and_hamiltonNormalized_of_constant_reducedVolume
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {c : ℝ≥0∞}
    (hmass : ∀ t ∈ Icc a b, intrinsicReducedVolume F.S 0 p t = c)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ hf : ContMDiff I 𝓘(ℝ) ∞ (fun x => redLength F.S 0 p x t),
      Geometry.gradientRicciSoliton (I := I) (F.S.metric (-t))
        ⟨fun x => redLength F.S 0 p x t, hf⟩ (1 / t) ∧
      Geometry.hamiltonNormalized (I := I) (F.S.metric (-t))
        ⟨fun x => redLength F.S 0 p x t, hf⟩ (1 / t) := by
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    neZero_finrank_of_isAncientKappaSolution F hF
  let Dr := Analysis.TimeInterval.RealTimeInterval.openInterval a b ((a + b) / 2) ⟨by linarith, by linarith⟩
  have hu := ancient_perelmanDensity_isHeatPotOn_of_constant_reducedVolume F hF p ha hab hmass
  have hpot := ancient_redLength_contMDiffOn_of_constant_reducedVolume F hF p ha hab hmass
  have hu' : Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (DifferentialGeometry.Geometry.Metric.Family.flowG F.S) 0) (fun r x => -F.S.scalar (0 - r) x)
      (fun r => perelmanDensity (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) r
        (fun x => redLength F.S 0 p x r)) := by
    simpa only [finrank_euclideanSpace_fin, zero_sub] using hu
  have h := gradientRicciSoliton_and_hamiltonNormalized_of_conjugate_density_and_hamilton_jacobi
    F.S F.isSolution 0 (fun r x => redLength F.S 0 p x r) hu' (show t ∈ Dr.regular from ht)
    (ha.trans ht.1) (show 0 - t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular by
      simpa only [zero_sub, DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, mem_Iio] using neg_neg_of_pos (ha.trans ht.1))
    (by
      intro r hr hrpos x
      have hnhds : Ioo a b ×ˢ (univ : Set F.M) ∈ 𝓝 (r, x) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hr, mem_univ x⟩
      have hmd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ)
          (fun w : ℝ × F.M => redLength F.S 0 p w.2 w.1) (r, x) :=
        (hpot.contMDiffAt hnhds).mdifferentiableAt
          (by simp)
      have hj := ancient_redLength_hamilton_jacobi_of_mdifferentiableAt_terminal F hF hrpos p x hmd
      change 2 * deriv (fun q => redLength F.S 0 p x q) r +
        (F.S.metric (0 - r)).inner x
          (gradientFun (F.S.metric (0 - r)) (fun y => redLength F.S 0 p y r) x)
          (gradientFun (F.S.metric (0 - r)) (fun y => redLength F.S 0 p y r) x) -
        F.S.scalar (0 - r) x + redLength F.S 0 p x r / r = 0
      simpa only [zero_sub] using hj)
  change ∃ hf : ContMDiff I 𝓘(ℝ) ∞ (fun x => redLength F.S 0 p x t),
    Geometry.gradientRicciSoliton (I := I) (F.S.metric (0 - t))
      ⟨fun x => redLength F.S 0 p x t, hf⟩ (1 / t) ∧
    Geometry.hamiltonNormalized (I := I) (F.S.metric (0 - t))
      ⟨fun x => redLength F.S 0 p x t, hf⟩ (1 / t) at h
  simpa only [zero_sub] using h

theorem ancient_asymptoticReducedVolume_lt_one
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M) :
    asymptoticReducedVolume F.S 0 p < 1 := by
  apply lt_of_le_of_ne (ancient_asymptoticReducedVolume_le_one F hF p)
  intro heq
  have hmass (r : ℝ) (hr : 0 < r) : intrinsicReducedVolume F.S 0 p r = 1 := by
    apply le_antisymm (ancient_reducedVolume_le_one F hF le_rfl p hr)
    rw [← heq]
    exact asymptoticReducedVolume_le_redVolume F.S 0 p hr
  have hzero : F.S.scalar 0 p = 0 := by
    apply scalar_eq_zero_of_hamiltonNormalized_redLength F.S F.isSolution 0 p (delta := 1) zero_lt_one
      (fun s hs => show 0 - s ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier by
        simpa only [zero_sub, DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic] using neg_nonpos.mpr hs.1)
      (fun s hs x => by
        simpa only [zero_sub] using ancientKappa_scalar_nonneg F hF (neg_nonpos.mpr hs.1) x)
    intro tau htau
    have ha : 0 < tau / 2 := half_pos htau.1
    have hab : tau / 2 < tau + 1 := by linarith
    have hvol : ∀ r ∈ Icc (tau / 2) (tau + 1), intrinsicReducedVolume F.S 0 p r = 1 :=
      fun r hr => hmass r (ha.trans_le hr.1)
    obtain ⟨hf, _, hn⟩ :=
      ancient_redLength_gradientRicciSoliton_and_hamiltonNormalized_of_constant_reducedVolume
        F hF p ha hab hvol (t := tau) ⟨half_lt_self htau.1, by linarith⟩
    exact ⟨hf, by simpa only [zero_sub] using hn⟩
  exact (ne_of_gt (ancientKappa_scalar_pos F hF le_rfl p)) hzero

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
