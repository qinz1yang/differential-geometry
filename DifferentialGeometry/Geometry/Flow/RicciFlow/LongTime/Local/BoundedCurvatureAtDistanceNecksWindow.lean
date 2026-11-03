module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.HistorySurvivorIncomingPinchingWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PointedPinchingLimit
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredSourceInputs
public import DifferentialGeometry.Topology.FiberBundle.Separation
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology NNReal

universe u

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open OrientedThreeStage.IncomingSlab

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

local instance BoundedCurvatureAtDistanceNecksWindow.instSigmaCompactSpaceSubtypeCarrierMemOpensTerminalRegularOpen {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

theorem metricRm04StandardAt_nonneg_of_normalized_terminal_pinching_window
    (P : ℕ → OrientedThreeStage.{u}) (a s : ℕ → ℝ) (A : ∀ i, (P i).ClosedSlab (a i) (s i))
    (c : ℕ → ℝ) (hc : ∀ i, c i < s i)
    (x : ∀ i, ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (A i).flow.scalar (s i) (x i).val)
    {Phi : ℝ → ℝ} (hPhi : Perelman.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ i, Perelman.PhiAlmostNonnegative
      ((A i).restrictIncoming le_rfl (A i).lt le_rfl).flow (Ico (a i) (s i) ∩ Ici (c i)) Phi)
    {f : ℕ → ℕ} (Pl : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (F : PointedRiemannianConvergenceMaps
      ({ obj := fun i =>
          { M := ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen
            basepoint := x i
            metric := scaleMetric ((A i).flow.scalar (s i) (x i).val)
              (zero_lt_one.trans_le (hQ i)) ((A i).endpointTerminalLimitMetric (P i)).metric } } :
        PointedRiemannianSeq.{u, 0, 0} ThreeModel) Pl f)
    (M : MetricConvergenceData F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hQlim : Tendsto (fun n => (A (f n)).flow.scalar (s (f n)) (x (f n)).val) atTop atTop) :
    ∀ (z : Pl.M) (v w : TangentSpace ThreeModel z),
      0 ≤ metricRm04StandardAt Pl.metric z v w w v := by
  have hQpos : ∀ i, 0 < (A i).flow.scalar (s i) (x i).val := fun i => zero_lt_one.trans_le (hQ i)
  apply sectional_nonnegative_of_pointed_admissible_pinching
    M hcanonical hPhi (fun i => (A i).flow.scalar (s i) (x i).val) hQpos hQlim
  intro i y
  have hp :=
    (TerminalLimitMetric.curvatureOperatorLowerBoundAt_of_phiAlmostNonnegative_window
      ((A i).endpointTerminalLimitMetric (P i)))
      hPhi.contDiff.continuous (hc i) (hpinch i) y
  change curvatureOperatorLowerBoundAt (scaleMetric ((A i).flow.scalar (s i) (x i).val) (hQpos i)
    ((A i).endpointTerminalLimitMetric (P i)).metric) y
    (metricAlgebraicCurvatureTensorAt (scaleMetric ((A i).flow.scalar (s i) (x i).val) (hQpos i)
      ((A i).endpointTerminalLimitMetric (P i)).metric) y)
    (Perelman.rescalePinchingFunction ((A i).flow.scalar (s i) (x i).val) Phi
      (metricScalarAt (scaleMetric ((A i).flow.scalar (s i) (x i).val) (hQpos i)
        ((A i).endpointTerminalLimitMetric (P i)).metric) y))
  rw [curvatureOperatorLowerBoundAt_scaleMetric_iff, metricScalarAt_scaleMetric,
    Perelman.rescalePinchingFunction]
  simpa only [← mul_assoc, mul_inv_cancel₀ (hQpos i).ne', one_mul] using hp

end DifferentialGeometry.RicciFlow.Surgery.Topology
