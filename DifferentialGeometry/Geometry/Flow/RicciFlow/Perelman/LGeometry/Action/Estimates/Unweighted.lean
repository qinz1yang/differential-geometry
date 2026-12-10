module

public import Mathlib.MeasureTheory.Function.Jacobian
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Reparametrization
public import DifferentialGeometry.Geometry.Metric.VelocityComposition
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic

public section

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] {D : Analysis.TimeInterval.RealTimeInterval}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem lRegularizedLagrangian_eq_physical_density
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (alpha : ℝ → M)
    {r : ℝ} (hr : 0 < r) :
    lRegularizedLagrangian S T alpha r = 2 * r ^ 2 *
      (S.scalar (T - r ^ 2) (alpha r) +
        (S.metric (T - r ^ 2)).inner (alpha r)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun t => alpha (Real.sqrt (T - t))) (T - r ^ 2))
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun t => alpha (Real.sqrt (T - t))) (T - r ^ 2))) := by
  have hvel := Geometry.Metric.lVelocity_comp_affine_time (I := I)
    (squareRootReparametrization alpha) T (-1) (T - r ^ 2) (by norm_num)
  have hfun : (fun t : ℝ => squareRootReparametrization alpha (T + t / (-1))) =
      (fun t => alpha (Real.sqrt (T - t))) := by
    funext t
    simp [squareRootReparametrization, div_eq_mul_inv, sub_eq_add_neg]
  have hclock : T + (T - r ^ 2) / (-1) = r ^ 2 := by ring
  rw [hfun, hclock] at hvel
  norm_num only [inv_neg, inv_one, neg_smul, one_smul] at hvel
  have hsq := lVelocity_squareRootReparametrization_of_pos (I := I) alpha (sq_pos_of_pos hr)
  rw [Real.sqrt_sq hr.le] at hsq
  let v : TangentSpace I (alpha r) :=
    DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (squareRootReparametrization alpha) (r ^ 2)
  have hsq' : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r = (2 * r) • v := by
    with_unfolding_all exact hsq
  have hvel' : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun t => alpha (Real.sqrt (T - t))) (T - r ^ 2) =
      (-v : TangentSpace I (alpha r)) := by
    with_unfolding_all exact hvel
  unfold lRegularizedLagrangian
  rw [hsq', hvel']
  simp only [map_smul, smul_apply, smul_eq_mul, map_neg, neg_apply, neg_neg]
  ring

theorem sqrt_mul_unweighted_action_le_lRegularizedAction
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T b s : ℝ) (hbs : b ≤ s) (hsT : s ≤ T)
    (alpha : ℝ → M)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T alpha) volume
      (Real.sqrt (T - s)) (Real.sqrt (T - b)))
    (hscalar : ∀ t ∈ Ioo b s, 0 ≤ S.scalar t (alpha (Real.sqrt (T - t)))) :
    ENNReal.ofReal (Real.sqrt (T - s)) *
      (∫⁻ t in Ioc b s, ENNReal.ofReal
        (S.scalar t (alpha (Real.sqrt (T - t))) +
          (S.metric t).inner (alpha (Real.sqrt (T - t)))
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u => alpha (Real.sqrt (T - u))) t)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u => alpha (Real.sqrt (T - u))) t))) ≤
      ENNReal.ofReal (lRegularizedAction S T alpha
        (Real.sqrt (T - s)) (Real.sqrt (T - b))) := by
  let a := Real.sqrt (T - s)
  let c := Real.sqrt (T - b)
  let U := fun t : ℝ => S.scalar t (alpha (Real.sqrt (T - t))) +
    (S.metric t).inner (alpha (Real.sqrt (T - t)))
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u => alpha (Real.sqrt (T - u))) t)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun u => alpha (Real.sqrt (T - u))) t)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hac : a ≤ c := Real.sqrt_le_sqrt (sub_le_sub_left hbs T)
  have ha2 : a ^ 2 = T - s := Real.sq_sqrt (sub_nonneg.mpr hsT)
  have hc2 : c ^ 2 = T - b := Real.sq_sqrt (sub_nonneg.mpr (hbs.trans hsT))
  have htime {r : ℝ} (hr : r ∈ Ioo a c) : T - r ^ 2 ∈ Ioo b s := by
    have hr0 : 0 ≤ r := ha.trans hr.1.le
    have hleft := (sq_lt_sq₀ ha hr0).mpr hr.1
    have hright := (sq_lt_sq₀ hr0 hc).mpr hr.2
    constructor <;> nlinarith
  have hU {r : ℝ} (hr : r ∈ Ioo a c) : 0 ≤ U (T - r ^ 2) :=
    add_nonneg (hscalar _ (htime hr)) (metric_inner_self_nonneg _ _ _)
  have hdensity {r : ℝ} (hr : r ∈ Ioo a c) :
      lRegularizedLagrangian S T alpha r = 2 * r ^ 2 * U (T - r ^ 2) := by
    have hrpos : 0 < r := ha.trans_lt hr.1
    have heq : T - (T - r ^ 2) = r ^ 2 := by ring
    dsimp only [U]
    rw [heq, Real.sqrt_sq hrpos.le]
    exact lRegularizedLagrangian_eq_physical_density S T alpha hrpos
  have hLag : ∀ᵐ r ∂volume.restrict (Ioo a c), 0 ≤ lRegularizedLagrangian S T alpha r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [hdensity hr]
    exact mul_nonneg (by positivity) (hU hr)
  have hIntegral :
      (∫⁻ r in Ioo a c, ENNReal.ofReal (lRegularizedLagrangian S T alpha r)) =
        ENNReal.ofReal (lRegularizedAction S T alpha a c) := by
    have hrestrict : volume.restrict (Ioo a c) = volume.restrict (Ioc a c) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    have hi : Integrable (lRegularizedLagrangian S T alpha) (volume.restrict (Ioo a c)) := by
      rw [hrestrict]
      exact hint.1
    rw [← ofReal_integral_eq_lintegral_ofReal hi hLag,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hac]
    rfl
  have hb : T - c ^ 2 = b := by rw [hc2]; ring
  have hs : T - a ^ 2 = s := by rw [ha2]; ring
  have hquad := ENNReal.mul_lintegral_le_quadratic_lintegral
    (U := fun t : ℝ => ENNReal.ofReal (U t)) (T := T) (a := a) (c := c) ha hac
  have hLagLint :
      (∫⁻ r in Ioo a c,
        ENNReal.ofReal (2 * r ^ 2) * ENNReal.ofReal (U (T - r ^ 2))) =
        ∫⁻ r in Ioo a c, ENNReal.ofReal (lRegularizedLagrangian S T alpha r) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * r ^ 2),
      (hdensity hr).symm]
  calc
    ENNReal.ofReal a * (∫⁻ t in Ioc b s, ENNReal.ofReal (U t)) =
        ENNReal.ofReal a *
          (∫⁻ t in Ioc (T - c ^ 2) (T - a ^ 2), ENNReal.ofReal (U t)) := by
      rw [← hb, ← hs]
    _ ≤ ∫⁻ r in Ioo a c,
        ENNReal.ofReal (2 * r ^ 2) * ENNReal.ofReal (U (T - r ^ 2)) := hquad
    _ = ∫⁻ r in Ioo a c, ENNReal.ofReal (lRegularizedLagrangian S T alpha r) :=
      hLagLint
    _ = ENNReal.ofReal (lRegularizedAction S T alpha a c) := hIntegral

end DifferentialGeometry.RicciFlow.Perelman
