module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.LocalWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedExtensionMetricBounds
public import DifferentialGeometry.Geometry.Metric.CompactChartControl
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Compactness.Fields

open Filter Set
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Neck
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_eventually_pointed_extension_metric_bounds_on_compact
    (X : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval) (hcomplete : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.FlowMetricComplete X)
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} [ConnectedSpace P.M]
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : Convergence.PointedRiemannianConvergenceMaps (X.atZero (I := I)) P phi)
    (C : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hPcomplete : MetricComplete P)
    (G : ℕ → ℝ → SmoothRiemannianMetric I P.M)
    (hG : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ F.source i ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G i t).inner x v w = ((X.term (phi i)).S.metric t).inner (F.map i x)
            (mfderiv I I (F.map i) x v) (mfderiv I I (F.map i) x w))
    (hlocal : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ Q : ℝ, 0 ≤ Q ∧
      ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) 0, ∀ x : (X.term i).M,
        riemannianEDistOf ((X.term i).S.metric 0) (X.term i).basepoint x ≤
          ENNReal.ofReal A → (X.term i).rmNormSq t x ≤ Q)
    (hlower : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) 0, ∀ x : (X.term i).M,
        ∀ v : TangentSpace I x,
          c * ((X.term i).S.metric 0).inner x v v ≤
            ((X.term i).S.metric t).inner x v v) :
    ∀ T : ℝ, 0 < T → ∀ p : ℕ, ∀ K : Set P.M, IsCompact K →
      ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ᶠ i in atTop,
        (∀ q ≤ p, ∀ t ∈ Icc (-T) 0, ∀ x ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q (G i t) P.metric x ≤ C) ∧
        (∀ q ≤ p, ∀ s ∈ Icc (-T) 0, ∀ t ∈ Icc (-T) 0, ∀ x ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (G i s) (G i t) P.metric x ≤ L * |s - t|) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro T hT p K hK
  have hP : RiemannianMetricComplete P.metric := ⟨MetricComplete.complete P hPcomplete⟩
  obtain ⟨V, hKV, _hVc, A, hA, hVA⟩ :=
    Geometry.Metric.exists_precompact_bounded_comparison_open P.metric hP P.basepoint hK
  have hKA := hKV.trans hVA
  have hcar : Icc (-T) 0 ⊆ X.D.carrier := by
    rw [hD, ancientTimeInterval_carrier]
    exact Icc_subset_Iic_self
  have hreg : Ico (-T) 0 ⊆ X.D.regular := by
    rw [hD, ancientTimeInterval_regular]
    exact Ico_subset_Iio_self
  have hjet := Bounds.Curvature.exists_eventually_curvDerivNorm_le_on_window_of_local_curvature_bound
    X hD hcomplete hlocal hlower
  obtain ⟨C₀, L, hC₀, hL, hbound⟩ := exists_eventually_pointed_extension_metric_bounds
    hphi F C hcanonical hPcomplete G hG (neg_neg_of_pos hT) hcar hreg p
    (fun R hR q _ => hjet R hR T hT q) hA.le
  refine ⟨C₀, L, hC₀, hL, hbound.mono fun i hi => ?_⟩
  exact ⟨fun q hq t ht x hx => hi.1 q hq t ht x (hKA hx),
    fun q hq s hs t ht x hx => hi.2 q hq s hs t ht x (hKA hx)⟩

end DifferentialGeometry.RicciFlow.Compactness.Fields
