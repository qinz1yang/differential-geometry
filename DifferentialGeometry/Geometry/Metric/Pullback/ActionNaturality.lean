module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import DifferentialGeometry.Geometry.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open MeasureTheory Set
open DifferentialGeometry.RicciFlow.Perelman DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff _root_.Topology ENNReal

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [IsManifold J 1 N]
  [T2Space N] [I.Boundaryless] [J.Boundaryless]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [FiniteDimensional ℝ F] [CompleteSpace F]
  [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M]
  [IsManifold J ∞ N] [IsManifold J 1 N] [T2Space N]
  [I.Boundaryless] [J.Boundaryless] in
private theorem lVelocity_comp_of_isLocalDiffeomorph
    {p : M → N} (hp : IsLocalDiffeomorph I J ∞ p)
    {alpha : ℝ → M} {t : ℝ} (ht : MDifferentiableAt 𝓘(ℝ, ℝ) I alpha t) :
    lVelocity (I := J) (p ∘ alpha) t =
      mfderiv I J p (alpha t) (lVelocity (I := I) alpha t) := by
  unfold lVelocity
  rw [mfderiv_comp t ((hp (alpha t)).mdifferentiableAt (by simp)) ht]
  rfl

theorem metricScalarAt_smul_add_inner_smul_localPullMetric_eq
    (g : SmoothRiemannianMetric J N) (p : M → N)
    (hp : IsLocalDiffeomorph I J ∞ p) (alpha : ℝ → M) {t : ℝ}
    (ht : MDifferentiableAt 𝓘(ℝ, ℝ) I alpha t) (a b : ℝ) :
    a * metricScalarAt (localPullMetric g p hp) (alpha t) +
        b * (localPullMetric g p hp).inner (alpha t)
          (lVelocity (I := I) alpha t) (lVelocity (I := I) alpha t) =
      a * metricScalarAt g ((p ∘ alpha) t) +
        b * (g).inner ((p ∘ alpha) t)
          (lVelocity (I := J) (p ∘ alpha) t) (lVelocity (I := J) (p ∘ alpha) t) := by
  rw [metricScalarAt_localPull, localPullMetric_inner,
    lVelocity_comp_of_isLocalDiffeomorph hp ht]
  rfl

theorem curveEnergyDensity_localPullMetric_eq
    (g : SmoothRiemannianMetric J N) (p : M → N)
    (hp : IsLocalDiffeomorph I J ∞ p) (alpha : ℝ → M) {t : ℝ}
    (ht : MDifferentiableAt 𝓘(ℝ, ℝ) I alpha t) :
    metricScalarAt (localPullMetric g p hp) (alpha t) +
        (localPullMetric g p hp).inner (alpha t)
          (lVelocity (I := I) alpha t) (lVelocity (I := I) alpha t) =
      metricScalarAt g ((p ∘ alpha) t) +
        (g).inner ((p ∘ alpha) t)
          (lVelocity (I := J) (p ∘ alpha) t) (lVelocity (I := J) (p ∘ alpha) t) := by
  simpa only [one_mul] using
    metricScalarAt_smul_add_inner_smul_localPullMetric_eq g p hp alpha ht 1 1

theorem intervalIntegral_curveEnergy_localPullMetric_eq
    (g : ℝ → SmoothRiemannianMetric J N) (p : M → N)
    (hp : IsLocalDiffeomorph I J ∞ p) (alpha : ℝ → M) {b s : ℝ}
    (ha : ∀ᵐ t ∂volume.restrict (Ioc b s), MDifferentiableAt 𝓘(ℝ, ℝ) I alpha t) :
    (∫⁻ t in Ioc b s, ENNReal.ofReal
      (metricScalarAt (localPullMetric (g t) p hp) (alpha t) +
        (localPullMetric (g t) p hp).inner (alpha t)
          (lVelocity (I := I) alpha t) (lVelocity (I := I) alpha t))) =
      ∫⁻ t in Ioc b s, ENNReal.ofReal
        (metricScalarAt (g t) ((p ∘ alpha) t) +
          (g t).inner ((p ∘ alpha) t)
            (lVelocity (I := J) (p ∘ alpha) t) (lVelocity (I := J) (p ∘ alpha) t)) := by
  apply lintegral_congr_ae
  filter_upwards [ha] with t ht
  rw [curveEnergyDensity_localPullMetric_eq (g := g t) p hp alpha ht]

end DifferentialGeometry.Geometry.Metric
