module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.UniformMetricComparison
public import DifferentialGeometry.Geometry.Measure.MetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialVolumeLower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence
public import DifferentialGeometry.Geometry.Neck.StandardCap.InjectivityRadius
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
@[expose] public section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.InjectivityRadius
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Exponential
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3 := EuclideanSpace ℝ (Fin 3)

private local instance : MeasurableSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3 := borel DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3
private local instance : BorelSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3 := ⟨rfl⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem standard_initial_ball_volume_lower :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ S : PartialStandardSolution, ∀ p : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ENNReal.ofReal (intrinsicBallVolumeCoeff 3 * r ^ 3) ≤
          riemannianVolumeMeasure (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3) (S.metric 0)
            {y | riemannianEDistOf (S.metric 0) p y < ENNReal.ofReal r} := by
  let : NeZero (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3) := ⟨by simp⟩
  let g := DifferentialGeometry.Geometry.Neck.metric
  let : RiemannianBundle (fun x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3 ↦ TangentSpace (𝓡 3) x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3 (fun x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3 ↦ TangentSpace (𝓡 3) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let metricSpace : EMetricSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3 := EMetricSpace.ofRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3
  let : PseudoEMetricSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3 := metricSpace.toPseudoEMetricSpace
  let : @CompleteSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3 metricSpace.toUniformSpace :=
    Geometry.Neck.StandardCap.metric_complete.complete
  have hnorm : ∀ (p : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3) (v : TangentSpace (𝓡 3) p),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
    intro p v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  obtain ⟨K, hK, hcurv⟩ :=
    DifferentialGeometry.Geometry.Neck.exists_pos_bound_iterCov_metricRm04 0
  obtain ⟨c, hc, hinj⟩ :=
    Geometry.Neck.StandardCap.exists_pos_le_intrinsicInjectivityRadius
  have hRm : ∀ p : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3, Real.sqrt (normSq0S g p 4 (metricRm04At g p)) ≤ K :=
    fun p ↦ hcurv p
  have hInj : ∀ p : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3, ENNReal.ofReal c ≤ intrinsicInjRadius g hnorm p := hinj
  refine ⟨min (c / 2) (intrinsicNormalMetricRadius 3 K),
    lt_min (half_pos hc) (intrinsicNormalMetricRadius_pos 3 K hK.le), ?_⟩
  intro S p r hr hrad
  rw [S.initial]
  have hrad' : r ≤ min (c / 2) (intrinsicNormalMetricRadius (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3) K) := by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using hrad
  have h := intrinsicBall_volume_lower_bound_of_curvature_and_injRadius K hK.le c hc g hnorm hRm hInj p hr hrad'
  simpa only [finrank_euclideanSpace, Fintype.card_fin, DifferentialGeometry.Geometry.Comparison.Convexity.smallNormalBall,
    riemannianEDistOf] using h

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem standard_uniform_initial_reducedVolume_lower (H : ℝ) (hH : 0 < H) :
    Nonempty StandardSolution ∧ ∃ v : ℝ, 0 < v ∧
      ∀ S : StandardSolution, ∀ T : ℝ, T ∈ S.val.domain → 0 < T → T ≤ H →
        ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3, ENNReal.ofReal v ≤
          DifferentialGeometry.RicciFlow.redVolume S.val.toSolutionOn T x T := by
  let : NeZero (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3) := ⟨by simp⟩
  obtain ⟨K, hK, hinit⟩ :=
    DifferentialGeometry.Geometry.Neck.exists_pos_bound_iterCov_metricRm04 0
  obtain ⟨c, hc, hinj⟩ :=
    Geometry.Neck.StandardCap.exists_pos_le_intrinsicInjectivityRadius
  refine ⟨standard_solution_nonempty, initialReducedVolumeLowerCoeff 3 H K c,
    initialReducedVolumeLowerCoeff_pos 3 H K c hH hK hc, ?_⟩
  intro S T hTmem hT hTH x
  have hTlife := ((mem_lifetimeInterval_carrier S.val.lifetime S.val.lifetime_pos T).mp hTmem).2
  have hslab : Icc (0 : ℝ) T ⊆ S.val.domain :=
    (Icc_subset_lifetimeInterval_iff S.val.lifetime S.val.lifetime_pos T hT.le).mpr hTlife
  have hreg : Ioc (0 : ℝ) T ⊆ (lifetimeInterval S.val.lifetime S.val.lifetime_pos).regular := by
    intro t ht
    exact (mem_lifetimeInterval_regular S.val.lifetime S.val.lifetime_pos t).mpr
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hTlife⟩
  obtain ⟨B, _hB, hbound⟩ := S.val.curvature_bound T hT.le hTlife
  have hb : ∃ B' : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3,
      normSq0S (I := 𝓡 3) (S.val.toSolutionOn.metric t) z 4
        (S.val.toSolutionOn.rm04 t z) ≤ B' :=
    ⟨B ^ 2, fun t ht z ↦ (Real.sqrt_le_iff.mp (hbound t ht z)).2⟩
  have hi : ∀ z : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3, Real.sqrt (normSq0S (I := 𝓡 3)
      (S.val.toSolutionOn.metric 0) z 4 (S.val.toSolutionOn.rm04 0 z)) ≤ K := by
    intro z
    change Real.sqrt (normSq0S (S.val.metric 0) z 4 (metricRm04 (S.val.metric 0) z)) ≤ K
    rw [S.val.initial]
    exact hinit z
  have hcomplete := S.val.complete 0 (hslab ⟨le_rfl, hT.le⟩)
  have hInj : ∀ p : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.StandardInitialVolumeLower.E3, ENNReal.ofReal c ≤
      DifferentialGeometry.Geometry.Metric.intrinsicInjectivityRadiusOf (S.val.toSolutionOn.metric 0) hcomplete p := by
    intro p
    simpa only [DifferentialGeometry.Geometry.Metric.intrinsicInjectivityRadiusOf_model_eq,
      PartialStandardSolution.toSolutionOn_metric, S.val.initial] using hinj p
  have h := initial_reducedVolume_lower_connected H K c hH hK hc S.val.toSolutionOn
    S.val.isSolutionOn T hT hTH hcomplete hslab hreg hb hi hInj x
  simpa only [finrank_euclideanSpace, Fintype.card_fin] using h

end DifferentialGeometry.RicciFlow

end
end

set_option autoImplicit false

noncomputable section

open Bundle Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Exponential
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3 := EuclideanSpace ℝ (Fin 3)

private local instance : MeasurableSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3 := borel DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3
private local instance : BorelSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3 := ⟨rfl⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem standard_uniform_early_ball_volume_lower :
    Nonempty StandardSolution ∧ ∃ delta kappa : ℝ, 0 < delta ∧ 0 < kappa ∧
      ENNReal.ofReal delta < uniformStandardLifetime ∧
      ∀ S : StandardSolution, ∀ t ∈ Icc (0 : ℝ) delta,
        t ∈ S.val.domain ∧ ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3, ∀ r : ℝ, 0 < r → r ≤ 1 →
          ENNReal.ofReal (kappa * r ^ 3) ≤
            riemannianVolumeMeasure (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3) (S.val.metric t)
              {y | riemannianEDistOf (S.val.metric t) x y < ENNReal.ofReal r} := by
  obtain ⟨alpha, halpha⟩ := exists_uniform_standard_lifetime
  let delta := alpha / 2
  have hdelta : 0 < delta := half_pos halpha.1
  have hdeltaLife : ENNReal.ofReal delta < uniformStandardLifetime :=
    ((ENNReal.ofReal_lt_ofReal_iff halpha.1).mpr (half_lt_self halpha.1)).trans_le
      (le_uniformStandardLifetime alpha halpha)
  obtain ⟨Lambda, hLambda, hmetric⟩ :=
    uniformStandardLifetime_metricComparison delta hdelta.le hdeltaLife
  obtain ⟨r0, hr0, hball⟩ := standard_initial_ball_volume_lower
  have hLambdaPos : 0 < Lambda := lt_of_lt_of_le (by norm_num) hLambda
  have hsqrt : 0 < Real.sqrt Lambda := Real.sqrt_pos.mpr hLambdaPos
  let beta := min (1 : ℝ) (min r0 (1 / Real.sqrt Lambda))
  let c0 := intrinsicBallVolumeCoeff 3
  let v := Real.sqrt (Lambda ^ 3)
  let kappa := c0 * beta ^ 3 / v
  have hbeta : 0 < beta :=
    lt_min (by norm_num) (lt_min hr0 (one_div_pos.mpr hsqrt))
  have hbetaR : beta ≤ r0 := (min_le_right _ _).trans (min_le_left _ _)
  have hbetaSqrt : beta ≤ 1 / Real.sqrt Lambda :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hbetaScale : Real.sqrt Lambda * beta ≤ 1 := by
    calc
      Real.sqrt Lambda * beta = beta * Real.sqrt Lambda := mul_comm _ _
      _ ≤ 1 := (le_div_iff₀ hsqrt).mp hbetaSqrt
  have hc0 : 0 < c0 := intrinsicBallVolumeCoeff_pos 3
  have hv : 0 < v := Real.sqrt_pos.mpr (pow_pos hLambdaPos 3)
  have hkappa : 0 < kappa := div_pos (mul_pos hc0 (pow_pos hbeta 3)) hv
  refine ⟨standard_solution_nonempty, delta, kappa, hdelta, hkappa, hdeltaLife, ?_⟩
  intro S t ht
  obtain ⟨hdom, hquadratic⟩ := hmetric S t ht
  refine ⟨hdom, ?_⟩
  intro x r hr hr1
  have hbetaRad : 0 < beta * r := mul_pos hbeta hr
  have hbetaRadR : beta * r ≤ r0 := by
    calc
      beta * r ≤ beta * 1 := mul_le_mul_of_nonneg_left hr1 hbeta.le
      _ = beta := mul_one _
      _ ≤ r0 := hbetaR
  have hpair (p : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3) (w : TangentSpace (𝓡 3) p) :
      Lambda⁻¹ * (S.val.metric 0).inner p w w ≤ (S.val.metric t).inner p w w ∧
        (S.val.metric t).inner p w w ≤ Lambda * (S.val.metric 0).inner p w w := by
    simpa only [S.val.initial] using hquadratic p w
  let U : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3 :=
    {y | riemannianEDistOf (S.val.metric 0) x y < ENNReal.ofReal (beta * r)}
  let V : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3 :=
    {y | riemannianEDistOf (S.val.metric t) x y < ENNReal.ofReal r}
  have hU : MeasurableSet U := by
    have hd : Continuous (fun y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3 ↦ riemannianEDistOf (S.val.metric 0) x y) := by
      simpa only [riemannianEDistOf] using DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (S.val.metric 0) x
    exact (isOpen_lt hd continuous_const).measurableSet
  have hUV : U ⊆ V := by
    intro y hy
    have hd := edistOf_le_of_quad (S.val.metric 0) (S.val.metric t) hLambdaPos
      (fun p w ↦ (hpair p w).2) x y
    change riemannianEDistOf (S.val.metric 0) x y < ENNReal.ofReal (beta * r) at hy
    change riemannianEDistOf (S.val.metric t) x y < ENNReal.ofReal r
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt Lambda) * riemannianEDistOf (S.val.metric 0) x y := hd
      _ < ENNReal.ofReal (Real.sqrt Lambda) * ENNReal.ofReal (beta * r) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hsqrt).ne' ENNReal.ofReal_ne_top hy
      _ = ENNReal.ofReal (Real.sqrt Lambda * (beta * r)) :=
        (ENNReal.ofReal_mul hsqrt.le).symm
      _ ≤ ENNReal.ofReal r := by
        apply ENNReal.ofReal_le_ofReal
        calc
          Real.sqrt Lambda * (beta * r) = (Real.sqrt Lambda * beta) * r := by ring
          _ ≤ 1 * r := mul_le_mul_of_nonneg_right hbetaScale hr.le
          _ = r := one_mul _
  have hreverse (p : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3) (w : TangentSpace (𝓡 3) p) :
      (S.val.metric 0).inner p w w ≤ Lambda * (S.val.metric t).inner p w w := by
    calc
      (S.val.metric 0).inner p w w =
          Lambda * (Lambda⁻¹ * (S.val.metric 0).inner p w w) := by
        rw [← mul_assoc, mul_inv_cancel₀ hLambdaPos.ne', one_mul]
      _ ≤ Lambda * (S.val.metric t).inner p w w :=
        mul_le_mul_of_nonneg_left (hpair p w).1 hLambdaPos.le
  have hmove : riemannianVolumeMeasure (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3) (S.val.metric 0) U ≤
      ENNReal.ofReal v * riemannianVolumeMeasure (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3) (S.val.metric t) U := by
    have h := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le
      (S.val.metric t) (S.val.metric 0) hLambdaPos hU (fun p _hp w ↦ hreverse p w)
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using h
  have hinit : ENNReal.ofReal (c0 * (beta * r) ^ 3) ≤
      riemannianVolumeMeasure (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3) (S.val.metric 0) U :=
    hball S.val x (beta * r) hbetaRad hbetaRadR
  have htotal : ENNReal.ofReal (c0 * (beta * r) ^ 3) ≤
      ENNReal.ofReal v * riemannianVolumeMeasure (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3) (S.val.metric t) V :=
    (hinit.trans hmove).trans (mul_le_mul' le_rfl (measure_mono hUV))
  apply (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr hv).ne' ENNReal.ofReal_ne_top).mp
  calc
    ENNReal.ofReal v * ENNReal.ofReal (kappa * r ^ 3) =
        ENNReal.ofReal (c0 * (beta * r) ^ 3) := by
      rw [← ENNReal.ofReal_mul hv.le]
      apply congrArg ENNReal.ofReal
      calc
        v * (kappa * r ^ 3) = (v * v⁻¹) * (c0 * beta ^ 3 * r ^ 3) := by
          dsimp only [kappa]
          ring
        _ = c0 * (beta * r) ^ 3 := by
          simp only [mul_inv_cancel₀ hv.ne', one_mul, mul_pow, mul_assoc]
    _ ≤ ENNReal.ofReal v * riemannianVolumeMeasure (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardEarlyVolume.E3) (S.val.metric t) V :=
      htotal

end DifferentialGeometry.RicciFlow

end
