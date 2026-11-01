import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import DifferentialGeometry.Geometry.Comparison.Toponogov.LowerSupportConvexity
import DifferentialGeometry.Geometry.Comparison.CalabiDistanceSupport
import DifferentialGeometry.Geometry.Comparison.Toponogov.SquaredDistanceConvexity
import DifferentialGeometry.Geometry.Comparison.Toponogov.LowerCurvatureCoshSupport

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem convexOn_sq_sub_sq_of_sectional_nonnegative_on_minimizing_lenses
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p q : M) (u : TangentSpace I q) (hu : g.inner q u u = 1)
    {D : Set ℝ} (hD : Convex ℝ D)
    (hsec : ∀ t ∈ interior D, ∀ y : M,
      riemannianEDist I p y +
        riemannianEDist I y (intrinsicGeodesic (I := I) g hEnorm q u t) =
        riemannianEDist I p (intrinsicGeodesic (I := I) g hEnorm q u t) →
      metricRm04At (I := I) g y ∈ tensor04SectionalNonnegativeCone (I := I) (M := M)) :
    ConvexOn ℝ D (fun t => t ^ 2 -
      (riemannianEDist I p (intrinsicGeodesic (I := I) g hEnorm q u t)).toReal ^ 2) := by
  let gamma : ℝ → M := intrinsicGeodesic (I := I) g hEnorm q u
  have hgamma : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm q u
  have hgeo : Geometry.Riemannian.Geodesic.IsGeodesic (I := I) g gamma :=
    intrinsicGeodesic_isGeodesic (I := I) g hEnorm q u
  have hspeed (t : ℝ) : g.inner (gamma t)
      (curveVelocity (I := I) gamma t) (curveVelocity (I := I) gamma t) = 1 := by
    exact (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm q u t).trans hu
  have hdistCont : Continuous (fun t => (riemannianEDist I p (gamma t)).toReal) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (ENNReal.continuousAt_toReal (riemannianEDist_ne_top (I := I) p (gamma t))).comp
      (f := fun z : ℝ => riemannianEDist I p (gamma z))
    simpa only [Function.comp_def, riemannianEDist_comm] using
      ((continuous_riemannianEDist_to (I := I) p).comp hgamma.continuous).continuousAt
  apply convexOn_of_approx_lower_support
    (f := fun t => t ^ 2 - (riemannianEDist I p (gamma t)).toReal ^ 2) hD
    ((continuous_id.pow 2).sub (hdistCont.pow 2)).continuousOn
  intro x hxD epsilon hepsilon
  by_cases hpx : p = gamma x
  · refine ⟨fun t => 2 * x * t - x ^ 2, by fun_prop, ?_, ?_, ?_⟩
    · change 2 * x * x - x ^ 2 = x ^ 2 - (riemannianEDist I p (gamma x)).toReal ^ 2
      rw [hpx, riemannianEDist_self, ENNReal.toReal_zero]
      ring
    · apply Filter.Eventually.of_forall
      intro t
      have hle := intrinsicGeodesic_riemannianEDist_toReal_le_abs_sub_of_unit (I := I) g hEnorm q u hu x t
      change (riemannianEDist I (gamma x) (gamma t)).toReal ≤ |t - x| at hle
      change 2 * x * t - x ^ 2 ≤ t ^ 2 - (riemannianEDist I p (gamma t)).toReal ^ 2
      rw [hpx]
      have hsq := mul_self_le_mul_self ENNReal.toReal_nonneg hle
      nlinarith [sq_abs (t - x)]
    · have hd : deriv (fun t : ℝ => 2 * x * t - x ^ 2) = fun _ => 2 * x := by
        funext t
        simpa only [mul_one] using!
          (((hasDerivAt_id t).const_mul (2 * x)).sub_const (x ^ 2)).deriv
      rw [hd, deriv_const]
      linarith
  · let delta : ℝ := min epsilon 1
    have hdelta : 0 < delta := lt_min hepsilon zero_lt_one
    have hdelta_one : delta ≤ 1 := min_le_right _ _
    have hdelta_epsilon : delta ≤ epsilon := min_le_left _ _
    have hdelta_two : 0 < 2 + delta := by linarith
    let s : ℝ := delta / (2 + delta)
    have hs : 0 < s := div_pos hdelta hdelta_two
    have hs_half : s ≤ 1 / 2 := by
      apply (div_le_iff₀ hdelta_two).2
      linarith
    have hs_one : s < 1 := lt_of_le_of_lt hs_half (by norm_num)
    let r : ℝ := (riemannianEDist I p (gamma x)).toReal
    have hfin := riemannianEDist_ne_top (I := I) p (gamma x)
    have hdist_ne : riemannianEDist I p (gamma x) ≠ 0 := by
      intro hzero
      exact hpx (riemannianEDist_eq_zero_imp_eq (I := I) p (gamma x) hzero)
    have hr : 0 < r := ENNReal.toReal_pos hdist_ne hfin
    obtain ⟨rho, U, hU, hxU, hrho, hvalue, hupper, hhess⟩ :=
      calabiDist_sharp_hess_support_on_minimizing_lens (I := I) g hEnorm (hsec x hxD) hpx hfin s hs hs_half
    let w : ℝ → ℝ := fun t => rho (gamma t)
    have hw : ContDiffAt ℝ 2 w x := by
      have h := ((hrho (gamma x) hxU).contMDiffAt (hU.mem_nhds hxU)).comp
        x hgamma.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp h).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    change w x = r at hvalue
    refine ⟨fun t => t ^ 2 - w t ^ 2, contDiffAt_id.pow 2 |>.sub (hw.pow 2), ?_, ?_, ?_⟩
    · change x ^ 2 - w x ^ 2 = x ^ 2 - r ^ 2
      rw [hvalue]
    · filter_upwards [hgamma.continuous.continuousAt.eventually hupper] with t ht
      have hsq := mul_self_le_mul_self ENNReal.toReal_nonneg ht
      change t ^ 2 - w t ^ 2 ≤ t ^ 2 - (riemannianEDist I p (gamma t)).toReal ^ 2
      dsimp only [w]
      nlinarith
    · have hfirst : deriv w x =
          g.inner (gamma x) (gradientFun (I := I) g rho (gamma x))
            (curveVelocity (I := I) gamma x) := by
        rw [inner_gradientFun]
        have hd := DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along
          I rho gamma x
          (((hrho (gamma x) hxU).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))
          (hgamma.contMDiffAt.mdifferentiableAt (by simp))
        with_unfolding_all exact hd.deriv
      have hsecond : deriv (deriv w) x =
          hessFun (I := I) g rho (gamma x)
            (curveVelocity (I := I) gamma x) (curveVelocity (I := I) gamma x) := by
        exact deriv2_comp_geo_on (I := I) g hU hrho hgamma hgeo hxU
      have hbound := hhess (curveVelocity (I := I) gamma x)
      rw [hspeed x, ← hfirst, ← hsecond] at hbound
      change deriv (deriv w) x ≤ (1 - (deriv w x) ^ 2) / ((1 - s) * r) at hbound
      have hden_pos : 0 < (1 - s) * r := mul_pos (sub_pos.mpr hs_one) hr
      have hden : ((1 - s) * r) * (2 + delta) = 2 * r := by
        dsimp only [s]
        field_simp
        ring
      have hscaled : 2 * r * deriv (deriv w) x ≤
          (1 - (deriv w x) ^ 2) * (2 + delta) := by
        calc
          _ = (deriv (deriv w) x * ((1 - s) * r)) * (2 + delta) := by
            linear_combination -(deriv (deriv w) x) * hden
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((le_div_iff₀ hden_pos).1 hbound) hdelta_two.le
      rw [second_deriv_id_sq_sub_sq hw, hvalue]
      nlinarith [mul_nonneg hdelta.le (sq_nonneg (deriv w x))]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
