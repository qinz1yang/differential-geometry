module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.ClosedHalfLineSolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.ParabolicRescaling
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Analysis.Calculus.SecondDifference
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.Nat.Basic
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas

public section

section
set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck

universe u

attribute [local instance] Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted
  Foundations.PointedFlowData.smooth Foundations.PointedFlowData.t2 Foundations.PointedFlowData.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

end

end

section
set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Neck

universe u

attribute [local instance] Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted
  Foundations.PointedFlowData.smooth Foundations.PointedFlowData.t2 Foundations.PointedFlowData.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem parabolicRescale_extension_converges
    {X : Foundations.PointedFlowSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {phi : ℕ → ℕ} (Phi : Foundations.PointedCGHMaps X P phi)
    {R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M} {bf : BumpFamily Phi}
    {hsrc : SourceIsSigmaCompact Phi} (htgt : TargetIsSigmaCompact Phi)
    (co : HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcarrier : X.D.carrier = Iic 0) (hregular : Iio 0 ⊆ X.D.regular)
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) (hctop : Tendsto c atTop (𝓝 1))
    (T : ℝ) (hT : 0 < T) (K : Set P.M) (hK : IsCompact K) (order : ℕ) :
    ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop, ∀ s ∈ Icc (-T) 0,
      Convergence.metricDerivNormSupOn K order
        (scaleMetric (c i) (hc i) (gSeqExt Phi R bf hsrc (co.φ i) (s / c i)))
        (co.gInf s) R < eps := by
  let _ : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
    ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  let L : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M) := { metric := co.gInf }
  have hL : IsSolutionOn L ancientTimeInterval := by
    have hsol := co.isSolutionOn (htgt := htgt) Phi hcarrier hregular
    apply isSolutionOn_timeRestrict hsol
    · rw [hcarrier]; exact Subset.rfl
    · exact hregular
  have hhalf : ∀ᶠ i in atTop, (1 / 2 : ℝ) ≤ c i :=
    ((tendsto_order.1 hctop).1 (1 / 2) (by norm_num)).mono fun _ hi => hi.le
  have htwo : ∀ᶠ i in atTop, c i ≤ 2 :=
    ((tendsto_order.1 hctop).2 2 (by norm_num)).mono fun _ hi => hi.le
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * T)
  intro eps heps
  obtain ⟨N, hN⟩ := (co.convergenceOn n).convergence K hK order (eps / 8) (by positivity)
  filter_upwards [hhalf, htwo, eventually_ge_atTop N,
    parabolicRescale_metricDerivNormSupOn_tendsto_zero L hL c hc hctop R T hT K hK
      order (eps / 4) (by positivity)] with i hi hi2 hNi hreference
  intro s hs
  have ht : s / c i ∈ Icc (-(n : ℝ)) 0 := by
    refine ⟨(le_div_iff₀ (hc i)).mpr ?_, div_nonpos_of_nonpos_of_nonneg hs.2 (hc i).le⟩
    have hh : -2 * T * c i ≤ s := by nlinarith [hs.1]
    exact (mul_le_mul_of_nonneg_right (by linarith : -(n : ℝ) ≤ -2 * T) (hc i).le).trans hh
  have href := hreference s hs
  apply lt_of_le_of_lt (Convergence.Time.metricDerivNormSupOn_le_of_forall K order _ _ R
    (eps / 2) (by positivity) ?_) (by linarith)
  intro q hq x hx
  have hseq : Convergence.metricDerivNorm q (gSeqExt Phi R bf hsrc (co.φ i) (s / c i))
      (co.gInf (s / c i)) R x < eps / 8 :=
    (Convergence.CovariantDerivative.derivNorm_le_sup hK hq _ _ _ hx).trans_lt (hN i hNi _ ht)
  have hrefx : Convergence.metricDerivNorm q (scaleMetric (c i) (hc i) (co.gInf (s / c i)))
      (co.gInf s) R x < eps / 4 := (Convergence.CovariantDerivative.derivNorm_le_sup hK hq _ _ _ hx).trans_lt href
  have hh := Convergence.CovariantDerivative.metricDerivNorm_triangle q
    (scaleMetric (c i) (hc i) (gSeqExt Phi R bf hsrc (co.φ i) (s / c i)))
    (scaleMetric (c i) (hc i) (co.gInf (s / c i))) (co.gInf s) R x
  rw [metricDerivNorm_scaleMetric_both_left] at hh
  have hmul := mul_le_mul_of_nonneg_left hseq.le (hc i).le
  have hmul2 := mul_le_mul_of_nonneg_right hi2 (show 0 ≤ eps / 8 by positivity)
  linarith

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

end

end

section
set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck

universe u

attribute [local instance] Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted
  Foundations.PointedFlowData.smooth Foundations.PointedFlowData.t2 Foundations.PointedFlowData.sigmaCompact
  Foundations.PointedFlowData.t2TangentBundle
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

end

end
