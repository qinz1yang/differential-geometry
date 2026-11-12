module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.Bounds.PullbackSectionalPinching
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphBalls
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.RawRestriction
public import DifferentialGeometry.Geometry.Metric.Pullback.MetricBounds
public import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Riemannian

open Curvature DifferentialGeometry.Geometry.Collapse DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection

universe uE uH uM uF uH' uN

theorem exists_pos_curvatureRadius_close_of_pullback_metricDerivNorm_le
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ δ > 0,
      ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] (H : Type uH) [TopologicalSpace H]
        (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [T2Space M]
        (F : Type uF) [NormedAddCommGroup F] [NormedSpace ℝ F]
        [FiniteDimensional ℝ F] (H' : Type uH') [TopologicalSpace H']
        (J : ModelWithCorners ℝ F H') [J.Boundaryless]
        (N : Type uN) [TopologicalSpace N] [ChartedSpace H' N]
        [IsManifold J ∞ N] [T2Space N]
        (Φ : PartialDiffeomorph I J M N ∞) (U : TopologicalSpace.Opens M)
        (hU : (U : Set M) ⊆ Φ.source)
        (G : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
        (K : Set U) (p : U),
        let hΦ := isLocalDiffeomorph_restrict_open (I := I) (J := J) U
          (fun y => Φ.isLocalDiffeomorphAt I J ∞ (hU y.property))
        2 ≤ Module.finrank ℝ E →
        riemannianBallOf h (Φ p) (1 / Real.sqrt κ) ⊆ (fun x : U => Φ x) '' K →
        (∀ x ∈ K, ∀ k : ℕ, k ≤ 2 →
          metricDerivNorm k (localPullMetric h (fun y : U => Φ y) hΦ)
            (G.restrictOpen U) (G.restrictOpen U) x ≤ δ) →
        (∀ x ∈ K, ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
          sectionalCurvature G (x : M) v w = -κ) →
        curvatureRadius h (Φ p) ≠ ⊤ ∧
          |(curvatureRadius h (Φ p)).toReal - 1 / Real.sqrt κ| < ε := by
  obtain ⟨η, hη, _, hρ⟩ := exists_sectional_tolerance_curvatureRadius_close hκ hε
  obtain ⟨δ, hδ, hpinch⟩ :=
    exists_pos_sectional_pinching_of_pullback_metricDerivNorm_le hκ hη
  refine ⟨δ, hδ, ?_⟩
  intro E _ _ _ H _ I _ M _ _ _ _ F _ _ _ H' _ J _ N _ _ _ _ Φ U hU G h K p
    hΦ hdim hcapture hsmall hsec
  have hall (y : N) (hy : y ∈ riemannianBallOf h (Φ p) (1 / Real.sqrt κ)) :
      SectionalBoundedBelowAt h y (-(κ + η)) ∧
        ∀ v w : TangentSpace J y, LinearIndependent ℝ ![v, w] →
          sectionalCurvature h y v w ≤ -(κ - η) := by
    obtain ⟨x, hx, rfl⟩ := hcapture hy
    exact hpinch E H I M F H' J N Φ U hU G h x (hsmall x hx) (hsec x hx)
  apply hρ F H' J N h (Φ p) (fun y hy => (hall y hy).1)
  have hp : Φ p ∈ riemannianBallOf h (Φ p) (1 / Real.sqrt κ) := by
    change riemannianEDistOf h (Φ p) (Φ p) < ENNReal.ofReal (1 / Real.sqrt κ)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (one_div_pos.mpr (Real.sqrt_pos.mpr hκ))
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank
    (show 2 ≤ Module.finrank ℝ (TangentSpace I p) from hdim)
  let D := hΦ.mfderivToContinuousLinearEquiv (by simp) p
  have hpair : LinearIndependent ℝ ![D (b 0), D (b 1)] := by
    have hm := hb.map' D.toLinearMap (LinearMap.ker_eq_bot.mpr D.injective)
    convert hm using 1
    ext i
    fin_cases i <;> rfl
  exact ⟨D (b 0), D (b 1), hpair, (hall (Φ p) hp).2 _ _ hpair⟩

end DifferentialGeometry.Geometry.Riemannian
