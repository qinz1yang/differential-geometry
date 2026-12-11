module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.FiniteMetricLimit
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.ScalarRescaling
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalEndComparison
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Metric.ConeChart.Defs
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
import all Mathlib.Algebra.Algebra.Rat
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Rat
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.Rat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Nat.Find
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Order.Field
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Instances.Rat
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.NhdsWithin
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Manifold.Background

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_local_flow_at_cone_points
    (X : PointedRiemannianSeq.{u, 0, 0} ThreeModel) (f : ℕ → ℕ)
    (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (maps : Convergence.PointedRiemannianConvergenceMaps X L f) (conv : Convergence.MetricConvergenceData maps)
    (hcanonical : ∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i)
    (W : TopologicalSpace.Opens L.M) (x : ℕ → W) {R : ℝ} (hR : 0 < R)
    (hQ : ∀ n, 2 ≤ metricScalarAt L.metric (x n : L.M))
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf (L.metric.restrictOpen W) (x n)
      (4 * R / Real.sqrt (metricScalarAt L.metric (x n : L.M))))) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ q : ℕ → ℝ, ∃ hq : ∀ n, 0 < q n, (∀ n, 1 ≤ q n) ∧
      Tendsto (fun n => q n / metricScalarAt L.metric (x n : L.M)) atTop (𝓝 1) ∧
      ∃ B : ∀ n, PartialDiffeomorph ThreeModel ThreeModel W (X.obj (f (k n))).M ∞,
      let X₂ : PointedRiemannianSeq.{u, 0, 0} ThreeModel :=
        { obj := fun n =>
            { M := (X.obj (f (k n))).M
              basepoint := B n (x n)
              metric := scaleMetric (q n) (hq n) (X.obj (f (k n))).metric } }
      ∀ (f₂ : ℕ → ℕ), StrictMono f₂ →
      ∀ (P₂ : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
        (F₂ : Convergence.PointedRiemannianConvergenceMaps X₂ P₂ f₂) (C₂ : Convergence.MetricConvergenceData F₂),
        (∀ n, C₂.domain n = CanonicalMetricCompactness.canonicalSourceData F₂ n) →
      ∀ (V : TopologicalSpace.Opens P₂.M) (hp : P₂.basepoint ∈ V) [PathConnectedSpace V],
        (∀ n, (V : Set P₂.M) ⊆ (F₂.partialDiffeomorph n).source) →
      ∀ {D : Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := V)),
        (∀ n, IsSolutionOn (S n) D) →
      ∀ {a b : ℝ} (hab : a < b), Icc a b ⊆ D.carrier → Ico a b ⊆ D.regular →
        (∀ n (z : V) (v w : TangentSpace ThreeModel z),
          ((S n).metric b).inner z v w =
            (X₂.obj (f₂ n)).metric.inner (F₂.partialDiffeomorph n z)
              (mfderiv ThreeModel ThreeModel (F₂.partialDiffeomorph n) z v)
              (mfderiv ThreeModel ThreeModel (F₂.partialDiffeomorph n) z w)) →
        (∀ K : Set V, IsCompact K → ∀ m : ℕ,
          ∃ Bd : ℝ, 0 ≤ Bd ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ z ∈ K,
            CurvatureOperator.Derivatives.curvDerivNorm m ((S n).metric t) z ≤ Bd) →
      ∀ {Phi : ℝ → ℝ}, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      ∀ Qs : ℕ → ℝ, (∀ n, 0 < Qs n) → Tendsto Qs atTop atTop →
        (∀ t ∈ Icc a b, ∀ᶠ n in atTop, ∀ z : V,
          curvatureOperatorLowerBoundAt ((S n).metric t) z
            (metricAlgebraicCurvatureTensorAt ((S n).metric t) z)
            (DifferentialGeometry.Analysis.rescalePinchingFunction (Qs n) Phi (metricScalarAt ((S n).metric t) z))) →
      let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := ThreeModel) V
        ⟨⟨P₂.basepoint, hp⟩⟩
      let A := fun n => inc.trans (F₂.partialDiffeomorph n)
      let comparison := fun n => (A n).trans (B (f₂ n)).symm
      ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ g : ℝ → SmoothRiemannianMetric ThreeModel V,
        g b = P₂.metric.restrictOpen V ∧
        IsSolutionOn ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le) ∧
        (∀ t ∈ Icc a b, ∀ y : V, metricAlgebraicCurvatureTensorAt (g t) y ∈
          algebraicCurvatureOperatorNonnegativeCone (I := ThreeModel)) ∧
        (∀ K : Set V, IsCompact K → ∀ m : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
          ∃ n0 : ℕ, ∀ n ≥ n0, ∀ t ∈ Icc a b,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K m ((S (rho n)).metric t) (g t)
              (P₂.metric.restrictOpen V) < epsilon) ∧
        ∃ r : ℝ, 0 < r ∧ IsCompact (riemannianClosedBallOf (g b) ⟨P₂.basepoint, hp⟩ r) ∧
          (∀ n, comparison n ⟨P₂.basepoint, hp⟩ = x (f₂ n)) ∧
          (∀ᶠ n in atTop,
            riemannianClosedBallOf (g b) ⟨P₂.basepoint, hp⟩ r ⊆ (comparison n).source ∧
            riemannianClosedBallOf (scaleMetric (q (f₂ n)) (hq (f₂ n))
                (L.metric.restrictOpen W)) (x (f₂ n)) (r / 4) ⊆
              (comparison n) '' riemannianClosedBallOf (g b) ⟨P₂.basepoint, hp⟩ r) ∧
          ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
            ∀ y ∈ riemannianClosedBallOf (g b) ⟨P₂.basepoint, hp⟩ r,
              ∀ z ∈ riemannianClosedBallOf (g b) ⟨P₂.basepoint, hp⟩ r,
                |(riemannianEDistOf (scaleMetric (q (f₂ n)) (hq (f₂ n))
                    (L.metric.restrictOpen W)) (comparison n y) (comparison n z)).toReal -
                  (riemannianEDistOf (g b) y z).toReal| < eta := by
  obtain ⟨k, hk, q, hq, hq1, hratio, B, hsrc, hcap, hconv⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.exists_secondBlowup_comparison X f L maps conv hcanonical W x hR hQ hcompact
  refine ⟨k, hk, q, hq, hq1, hratio, B, ?_⟩
  intro X₂ f₂ hf₂ P₂ F₂ C₂ hcan₂ V hp _ hsource D S hS a b hab hslab hreg hterminal hcurv
    Phi hPhi Qs hQpos hQs hpinching
  exact exists_nonnegative_local_flow_with_end_comparison F₂ C₂ hcan₂ V hp hsource S hS hab
    hslab hreg hterminal hcurv hPhi Qs hQs hpinching
    (fun n => scaleMetric (q (f₂ n)) (hq (f₂ n)) (L.metric.restrictOpen W))
    (fun n => x (f₂ n)) (fun n => B (f₂ n)) hR (fun n => hsrc (f₂ n)) (fun _ => rfl)
    (fun n => hcap (f₂ n))
    (fun eta heta => hf₂.tendsto_atTop.eventually (hconv eta heta))

end DifferentialGeometry.RicciFlow.LongTime
