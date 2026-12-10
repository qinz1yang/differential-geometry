module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.EventualTerminalBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedCurvatureBounds
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.MetricExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.LocalPullback
public import DifferentialGeometry.Geometry.Metric.Convergence.PointedExtensionJetControl
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Order.Real

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Compactness.Fields

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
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

theorem exists_eventually_pointed_extension_metric_bounds
    {X : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (hphi : Tendsto phi atTop atTop)
    (F : Convergence.PointedRiemannianConvergenceMaps (X.atZero (I := I)) P phi)
    (C : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P)
    (G : ℕ → ℝ → SmoothRiemannianMetric I P.M)
    (hG : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ F.source i ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G i t).inner x v w = ((X.term (phi i)).S.metric t).inner (F.map i x)
            (mfderiv I I (F.map i) x v) (mfderiv I I (F.map i) x w))
    {a : ℝ} (ha : a < 0) (hcarrier : Icc a 0 ⊆ X.D.carrier)
    (hregular : Ico a 0 ⊆ X.D.regular) (N : ℕ)
    (hlocal : ∀ A : ℝ, 0 < A → ∀ q ≤ N, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc a 0, ∀ x : (X.term i).M,
        riemannianEDistOf ((X.term i).S.metric 0) (X.term i).basepoint x ≤
          ENNReal.ofReal A → CurvatureOperator.Derivatives.curvDerivNorm q ((X.term i).S.metric t) x ≤ B)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ᶠ i in atTop,
      (∀ q ≤ N, ∀ t ∈ Icc a 0,
        ∀ x ∈ riemannianClosedBallOf P.metric P.basepoint A,
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q (G i t) P.metric x ≤ C) ∧
      (∀ q ≤ N, ∀ s ∈ Icc a 0, ∀ t ∈ Icc a 0,
        ∀ x ∈ riemannianClosedBallOf P.metric P.basepoint A,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (G i s) (G i t) P.metric x ≤ L * |s - t|) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hdist : Continuous (fun x => riemannianEDistOf P.metric P.basepoint x) :=
    DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist P.metric P.basepoint
  let U : TopologicalSpace.Opens P.M :=
    ⟨{x | riemannianEDistOf P.metric P.basepoint x < ENNReal.ofReal (A + 1)},
      isOpen_lt hdist continuous_const⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  let K := riemannianClosedBallOf P.metric P.basepoint (A + 1)
  have hmetricComplete : RiemannianMetricComplete P.metric :=
    ⟨MetricComplete.complete P hcomplete⟩
  have hK : IsCompact K := hmetricComplete.closedEBall_isCompact P.basepoint (A + 1)
  have hUK : (U : Set P.M) ⊆ K := by
    intro x hx
    change riemannianEDistOf P.metric P.basepoint x < ENNReal.ofReal (A + 1) at hx
    change riemannianEDistOf P.metric P.basepoint x ≤ ENNReal.ofReal (A + 1)
    exact hx.le
  have hAU : riemannianClosedBallOf P.metric P.basepoint A ⊆ U := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < A + 1)).mpr
      (by linarith))
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hcanonical i]
    exact canonicalSourceData_referenceMetric_eq_limitMetric F i
  have hsol : ∀ᶠ i in atTop, ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := U),
      IsSolutionOn S (X.D) ∧ ∀ t, S.metric t = (G i t).restrictOpen U := by
    filter_upwards [hG K hK] with i hi
    obtain ⟨V, _hV, hKV, hVF, hpair⟩ := hi
    exact Solutions.exists_local_solution_of_pullback (X.term (phi i)).S (X.term (phi i)).isSolution
      (F.partialDiffeomorph i) U (hUK.trans (hKV.trans hVF)) (G i)
      (fun t x hx => hpair t x (hKV (hUK hx)))
  have hcurv : ∀ q ≤ N, ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc a 0, ∀ x ∈ U, CurvatureOperator.Derivatives.curvDerivNorm q (G i t) x ≤ Q := by
    intro q hq
    obtain ⟨Q, hQ, hb⟩ := exists_eventually_pointed_extension_curvature_bound
      hphi F C href hcomplete G hG (Icc a 0) q
      (fun R hR => hlocal R hR q hq) (show 0 ≤ A + 1 by linarith)
    exact ⟨Q, hQ, hb.mono fun i hi t ht x hx => hi t ht x (hUK hx)⟩
  have hRm : ∀ R : ℝ, 0 < R → ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc a 0, ∀ x : (X.term i).M,
        riemannianEDistOf ((X.term i).S.metric 0) (X.term i).basepoint x ≤
          ENNReal.ofReal R → (X.term i).rmNormSq t x ≤ Q := by
    intro R hR
    obtain ⟨Q, _hQ, hb⟩ := hlocal R hR 0 (Nat.zero_le N)
    refine ⟨Q ^ 2, sq_nonneg _, hb.mono fun i hi t ht x hx => ?_⟩
    exact (Real.sqrt_le_iff.mp (hi t ht x hx)).2
  obtain ⟨B, hB, hb⟩ := exists_eventually_pointed_extension_uniform_equivalence
    hphi F C href hcomplete G hG ha hcarrier (Ioo_subset_Ico_self.trans hregular)
    ⟨ha.le, le_rfl⟩ hRm (show 0 ≤ A + 1 by linarith)
  have hequiv : ∀ᶠ i in atTop, ∀ t ∈ Icc a 0,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn U P.metric (G i t) B := by
    filter_upwards [hb] with i hi
    intro t ht
    exact ⟨hB, fun x hx => (hi t ht).2 x (hUK hx)⟩
  have hinit : ∀ᶠ i in atTop, ∀ q, 1 ≤ q → q ≤ N → ∀ x ∈ U,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q (G i 0) P.metric x ≤ (1 : ℝ) := by
    have hpair : ∀ᶠ i in atTop, ∃ V : TopologicalSpace.Opens P.M,
        K ⊆ V ∧ (V : Set P.M) ⊆ F.source i ∧
        ∀ x ∈ V, ∀ v w : TangentSpace I x,
          (G i 0).inner x v w = ((X.term (phi i)).S.metric 0).inner (F.map i x)
            (mfderiv I I (F.map i) x v) (mfderiv I I (F.map i) x w) := by
      filter_upwards [hG K hK] with i hi
      obtain ⟨V, hV, hKV, hVF, hpair⟩ := hi
      exact ⟨⟨V, hV⟩, hKV, hVF, hpair 0⟩
    filter_upwards [Geometry.Metric.Convergence.eventually_pointed_extension_positive_covariant_bound F C hcanonical
      (fun i => G i 0) K hK hpair N 1 zero_lt_one] with i hi
    exact fun q hq hqN x hx => hi q hq hqN x (hUK hx)
  obtain ⟨C₀, L, hC₀, hL, hbounds⟩ :=
    exists_eventually_metric_bounds_from_terminal_values_of_local_solutions
      G P.metric U X.D ha hcarrier hregular hsol hB hequiv N hcurv
      (fun _ => 1) (fun _ => zero_le_one) hinit
  refine ⟨C₀, L, hC₀, hL, hbounds.mono fun i hi => ?_⟩
  exact ⟨fun q hq t ht x hx => hi.1 q hq t ht x (hAU hx),
    fun q hq s hs t ht x hx => hi.2 q hq s hs t ht x (hAU hx)⟩

end DifferentialGeometry.RicciFlow.Compactness.Fields
