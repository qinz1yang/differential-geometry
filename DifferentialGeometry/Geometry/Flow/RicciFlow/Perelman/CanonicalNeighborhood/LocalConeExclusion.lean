module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ConeExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalEndComparison
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Order.Field
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.Compactness.Paracompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular

public section

noncomputable section

open DifferentialGeometry.Geometry.Curvature

open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

open Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open Perelman Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem pointed_local_flow_rescaled_cone_exclusion
    {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {f : ℕ → ℕ} (F : Convergence.PointedRiemannianConvergenceMaps X P f) (C : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (V : TopologicalSpace.Opens P.M) (hsource : ∀ n, (V : Set P.M) ⊆ (F.partialDiffeomorph n).source)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := V))
    (hS : ∀ n, IsSolutionOn (S n) D)
    {tau : ℝ} (htau : 0 < tau) (hslab : Icc (-tau) 0 ⊆ D.carrier)
    (hreg : Ico (-tau) 0 ⊆ D.regular)
    (hterminal : ∀ n (x : V) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      ((S n).metric 0).inner x v w = (X.obj (f n)).metric.inner (F.partialDiffeomorph n x)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph n) x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph n) x w))
    (hcurv : ∀ K : Set V, IsCompact K → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc (-tau) 0, ∀ x ∈ K,
        CurvatureOperator.Derivatives.curvDerivNorm m ((S n).metric t) x ≤ B)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ t ∈ Icc (-tau) 0, ∀ᶠ n in atTop, ∀ x : V,
      curvatureOperatorLowerBoundAt ((S n).metric t) x
        (metricAlgebraicCurvatureTensorAt ((S n).metric t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt ((S n).metric t) x)))
    (hV : PathConnectedSpace V) :
    let _ : PathConnectedSpace V := hV
    let _ : PseudoMetricSpace V := (P.metric.restrictOpen V).toPseudoMetricSpace
    let _ : MetricSpace V := MetricSpace.ofT0PseudoMetricSpace V
    ∀ (p : V), metricScalarAt (P.metric.restrictOpen V) p ≠ 0 →
      ∀ {W : Type*} [MetricSpace W] {q : UniformSpace.Completion W} {d : ℝ},
      DifferentialGeometry.Toponogov.PuncturedConeApproximation q d →
      ∀ (x : ℕ → W) (maps : ℕ → V → W) (rho : ℕ → ℝ),
      (∀ n, 0 < rho n) → Tendsto rho atTop (𝓝 0) →
      (∀ n, maps n p = x n) →
      ∀ {R lower B : ℝ}, 0 < R → 0 < lower →
    IsCompact (Metric.closedBall p R) →
    (∀ᶠ n in atTop, dist (x n : UniformSpace.Completion W) q / rho n ∈ Icc lower B) →
    (∀ᶠ n in atTop, Metric.closedBall (x n) (R / 4 * rho n) ⊆ maps n '' Metric.closedBall p R) →
    (∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop,
      ∀ z ∈ Metric.closedBall p R, ∀ y ∈ Metric.closedBall p R,
        |dist (maps n z) (maps n y) / rho n - dist z y| < eps) → False := by
  let _ : PathConnectedSpace V := hV
  dsimp only
  let _ : PseudoMetricSpace V := (P.metric.restrictOpen V).toPseudoMetricSpace
  let _ : MetricSpace V := MetricSpace.ofT0PseudoMetricSpace V
  intro p hscalar W instW q d cone x maps rho hrho hrho0 hbase R lower B hR hlower
    hcompact hcenter hcover hdist
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel V.isOpen)
  obtain ⟨_, _, g, hzero, hsol, hnonneg, _⟩ :=
    exists_nonnegative_solution_subsequence_of_pointed_terminal_pullback F C hcanonical V hsource
      S hS (neg_lt_zero.mpr htau) hslab hreg hterminal hcurv hPhi Q hQ hpinching
  let T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := V) := {metric := g}
  have hsec : ∀ t ∈ Icc (-tau) 0, SecLower (T.metric t) 0 univ := by
    intro t ht z _ v w
    have h := (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
      (g t) z (by simp [ThreeSpace])).mp (hnonneg t ht z) v w
    have hslots : (fun i => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
      funext i
      fin_cases i <;> rfl
    simpa only [T, zero_mul, metricRm04StandardAt_apply, hslots] using h
  have hmetric0 (z y : V) : edist z y = riemannianEDistOf (g 0) z y := by
    rw [hzero]
    rfl
  have hscalar0 : metricScalarAt (g 0) p ≠ 0 := by rw [hzero]; exact hscalar
  apply solution_not_rescaled_cone_limit (M := V) htau
    ({metric := g} : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := V))
    hsol hmetric0 hsec p hscalar0 cone x maps rho hrho hrho0 hbase hR hlower
    hcompact hcenter hcover hdist

theorem pointed_local_flow_on_rescaled_end_exclusion
    {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
    [SigmaCompactSpace W]
    (gW : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (hWmetric : ∀ a b : W, edist a b = riemannianEDistOf gW a b)
    (x : ℕ → W) (A : ℕ → ℝ) (hA : ∀ n, 0 < A n) :
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel :=
      { obj := fun n => { M := W, basepoint := x n, metric := scaleMetric (A n) (hA n) gW } }
    ∀ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (f : ℕ → ℕ)
      (F : Convergence.PointedRiemannianConvergenceMaps X P f) (C : Convergence.MetricConvergenceData F),
      (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) →
      ∀ (V : TopologicalSpace.Opens P.M) (hp : P.basepoint ∈ V),
      (∀ n, (V : Set P.M) ⊆ (F.partialDiffeomorph n).source) →
      ∀ (D : Analysis.TimeInterval.RealTimeInterval) (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := V)),
      (∀ n, IsSolutionOn (S n) D) → ∀ tau : ℝ, 0 < tau →
      Icc (-tau) 0 ⊆ D.carrier → Ico (-tau) 0 ⊆ D.regular →
      (∀ n (z : V) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
        ((S n).metric 0).inner z v w =
          (scaleMetric (A (f n)) (hA (f n)) gW).inner (F.partialDiffeomorph n z)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph n) z v)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph n) z w)) →
      (∀ K : Set V, IsCompact K → ∀ m : ℕ,
        ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc (-tau) 0, ∀ z ∈ K,
          CurvatureOperator.Derivatives.curvDerivNorm m ((S n).metric t) z ≤ B) →
      ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      ∀ Q : ℕ → ℝ, (∀ n, 0 < Q n) → Tendsto Q atTop atTop →
      (∀ t ∈ Icc (-tau) 0, ∀ᶠ n in atTop, ∀ z : V,
        curvatureOperatorLowerBoundAt ((S n).metric t) z
          (metricAlgebraicCurvatureTensorAt ((S n).metric t) z)
          (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt ((S n).metric t) z))) →
      ∀ hV : PathConnectedSpace V,
      let _ : PathConnectedSpace V := hV
      let _ : PseudoMetricSpace V := (P.metric.restrictOpen V).toPseudoMetricSpace
      let _ : MetricSpace V := MetricSpace.ofT0PseudoMetricSpace V
      let p : V := ⟨P.basepoint, hp⟩
      metricScalarAt (P.metric.restrictOpen V) p ≠ 0 →
      ∀ (q : UniformSpace.Completion W) (d : ℝ),
      DifferentialGeometry.Toponogov.PuncturedConeApproximation q d →
      Tendsto (fun n => A (f n)) atTop atTop →
      ∀ r lower B : ℝ, 0 < r → 0 < lower → IsCompact (Metric.closedBall p r) →
      (∀ᶠ n in atTop, dist (x (f n) : UniformSpace.Completion W) q *
        Real.sqrt (A (f n)) ∈ Icc lower B) →
      (∀ᶠ n in atTop,
        riemannianClosedBallOf (scaleMetric (A (f n)) (hA (f n)) gW) (x (f n)) (r / 4) ⊆
          (fun z : V => F.partialDiffeomorph n z) '' Metric.closedBall p r) →
      (∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
        ∀ z ∈ Metric.closedBall p r, ∀ y ∈ Metric.closedBall p r,
          |DifferentialGeometry.Geometry.Neck.metricDistance (scaleMetric (A (f n)) (hA (f n)) gW)
            (F.partialDiffeomorph n z) (F.partialDiffeomorph n y) - dist z y| < eta) → False := by
  dsimp only
  intro P f F C hcanonical V hp hsource D S hS tau htau hslab hreg hterminal hcurv
    Phi hPhi Q hQpos hQ hpinching hV
  let _ : PathConnectedSpace V := hV
  let _ : PseudoMetricSpace V := (P.metric.restrictOpen V).toPseudoMetricSpace
  let _ : MetricSpace V := MetricSpace.ofT0PseudoMetricSpace V
  let p : V := ⟨P.basepoint, hp⟩
  intro hscalar q d cone hAtop r lower B hr hlower hcompact hcenter hcapture hdist
  let rho := fun n => 1 / Real.sqrt (A (f n))
  have hrho (n : ℕ) : 0 < rho n := one_div_pos.mpr (Real.sqrt_pos.mpr (hA (f n)))
  have hrho0 : Tendsto rho atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hAtop)
  have hbase (n : ℕ) : F.partialDiffeomorph n p = x (f n) := F.basepoint_map n
  have hball (n : ℕ) :
      riemannianClosedBallOf (scaleMetric (A (f n)) (hA (f n)) gW) (x (f n)) (r / 4) =
        Metric.closedBall (x (f n)) (r / 4 * rho n) := by
    have hscale : r / 4 = Real.sqrt (A (f n)) * (r / 4 * rho n) := by
      have hne : Real.sqrt (A (f n)) ≠ 0 := (Real.sqrt_pos.mpr (hA (f n))).ne'
      dsimp only [rho]
      rw [one_div, ← mul_assoc, mul_comm (Real.sqrt (A (f n))) (r / 4), mul_assoc,
        mul_inv_cancel₀ hne, mul_one]
    conv_lhs => rw [hscale]
    rw [riemannianClosedBallOf_scaleMetric]
    ext y
    change riemannianEDistOf gW (x (f n)) y ≤ ENNReal.ofReal (r / 4 * rho n) ↔
      dist y (x (f n)) ≤ r / 4 * rho n
    rw [← hWmetric, edist_dist,
      ENNReal.ofReal_le_ofReal_iff (mul_pos (div_pos hr (by norm_num)) (hrho n)).le, dist_comm]
  have hdistScaled (n : ℕ) (z y : W) :
      DifferentialGeometry.Geometry.Neck.metricDistance (scaleMetric (A (f n)) (hA (f n)) gW) z y = dist z y / rho n := by
    rw [DifferentialGeometry.Geometry.Neck.metricDistance, edistOf_scale, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← hWmetric, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
    dsimp only [rho]
    rw [one_div, div_inv_eq_mul, mul_comm]
  apply pointed_local_flow_rescaled_cone_exclusion F C hcanonical V hsource S hS htau
    hslab hreg hterminal hcurv hPhi Q hQ hpinching hV p hscalar cone
    (fun n => x (f n)) (fun n z => F.partialDiffeomorph n z) rho hrho hrho0 hbase
    hr hlower hcompact
  · simpa only [rho, one_div, div_inv_eq_mul] using hcenter
  · filter_upwards [hcapture] with n hn
    rwa [hball n] at hn
  · intro eta heta
    filter_upwards [hdist eta heta] with n hn
    intro z hz y hy
    simpa only [hdistScaled] using hn z hz y hy

theorem pointed_source_flow_rescaled_cone_exclusion_of_local_comparison
    {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {f : ℕ → ℕ} (F : Convergence.PointedRiemannianConvergenceMaps X P f) (C : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (V : TopologicalSpace.Opens P.M) (hp : P.basepoint ∈ V) [PathConnectedSpace V]
    (hsource : ∀ n, (V : Set P.M) ⊆ (F.partialDiffeomorph n).source)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ∀ n, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.obj (f n)).M))
    (hS : ∀ n, IsSolutionOn (S n) D)
    {tau : ℝ} (htau : 0 < tau) (hslab : Icc (-tau) 0 ⊆ D.carrier)
    (hreg : Ico (-tau) 0 ⊆ D.regular)
    (hterminal : ∀ n, (S n).metric 0 = (X.obj (f n)).metric)
    (hbaseOne : ∀ n, metricScalarAt (X.obj (f n)).metric (X.obj (f n)).basepoint = 1)
    (hcurv : ∀ K : Set V, IsCompact K → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc (-tau) 0, ∀ x ∈ K,
        CurvatureOperator.Derivatives.curvDerivNorm m ((S n).metric t) (F.partialDiffeomorph n x) ≤ B)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ t ∈ Icc (-tau) 0, ∀ᶠ n in atTop, ∀ x : V,
      curvatureOperatorLowerBoundAt ((S n).metric t) (F.partialDiffeomorph n x)
        (metricAlgebraicCurvatureTensorAt ((S n).metric t) (F.partialDiffeomorph n x))
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi
          (metricScalarAt ((S n).metric t) (F.partialDiffeomorph n x))))
    {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
    (gW : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (hWmetric : ∀ a b : W, edist a b = riemannianEDistOf gW a b)
    {q : UniformSpace.Completion W} {d : ℝ}
    (cone : DifferentialGeometry.Toponogov.PuncturedConeApproximation q d)
    (x : ℕ → W) (scale : ℕ → ℝ) (hscale : ∀ n, 0 < scale n)
    (hscaleTop : Tendsto scale atTop atTop)
    (Bmap : ∀ n, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W (X.obj (f n)).M ∞)
    {R lower upper : ℝ} (hR : 0 < R) (hlower : 0 < lower)
    (hBsource : ∀ n, riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) R ⊆ (Bmap n).source)
    (hBbase : ∀ n, Bmap n (x n) = (X.obj (f n)).basepoint)
    (hcapture : ∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (R/4) ⊆
      (Bmap n) '' riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) R)
    (hBconv : ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
      ∀ y ∈ riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) R,
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        (1-eta)*(scaleMetric (scale n) (hscale n) gW).inner y v v ≤
          (X.obj (f n)).metric.inner (Bmap n y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Bmap n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Bmap n) y v) ∧
        (X.obj (f n)).metric.inner (Bmap n y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Bmap n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Bmap n) y v) ≤
          (1+eta)*(scaleMetric (scale n) (hscale n) gW).inner y v v)
    (hcenter : ∀ᶠ n in atTop, dist (x n : UniformSpace.Completion W) q /
      (1 / Real.sqrt (scale n)) ∈ Icc lower upper) : False := by
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel V.isOpen)
  choose L hL hmetric using fun n => Compactness.Solutions.exists_local_solution_of_partialDiffeomorph
    (S n) (hS n) (F.partialDiffeomorph n) V (hsource n)
  have hterm (n) (z : V) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z) :
      ((L n).metric 0).inner z v w = (X.obj (f n)).metric.inner (F.partialDiffeomorph n z)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph n) z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph n) z w) := by
    rw [hmetric,hterminal]
  have hjets : ∀ K : Set V, IsCompact K → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc (-tau) 0, ∀ z ∈ K,
        CurvatureOperator.Derivatives.curvDerivNorm m ((L n).metric t) z ≤ B := by
    intro K hK m
    obtain ⟨B,hB,hbound⟩ := hcurv K hK m
    refine ⟨B,hB,hbound.mono ?_⟩
    intro n hn t ht z hz
    rw [CurvatureOperator.Derivatives.curvDerivNorm_eq_of_partialDiffeomorph_restriction (F.partialDiffeomorph n) V
      (hsource n) ((L n).metric t) ((S n).metric t) (hmetric n t)]
    exact hn t ht z hz
  have hpin : ∀ t ∈ Icc (-tau) 0, ∀ᶠ n in atTop, ∀ z : V,
      curvatureOperatorLowerBoundAt ((L n).metric t) z
        (metricAlgebraicCurvatureTensorAt ((L n).metric t) z)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt ((L n).metric t) z)) := by
    intro t ht
    filter_upwards [hpinching t ht] with n hn
    intro z
    have hsc := Naturality.Pullback.metricScalarAt_eq_of_partialDiffeomorph_restriction
      (F.partialDiffeomorph n) V (hsource n)
      ((L n).metric t) ((S n).metric t) (hmetric n t) z
    rw [hsc]
    exact Naturality.Pullback.curvatureOperatorLowerBoundAt_of_partialDiffeomorph_restriction
      (F.partialDiffeomorph n) V (hsource n) ((L n).metric t)
      ((S n).metric t) (hmetric n t) z _ (hn z)
  let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) V ⟨⟨P.basepoint,hp⟩⟩
  let compare := fun n => (inc.trans (F.partialDiffeomorph n)).trans (Bmap n).symm
  obtain ⟨ψ,hψ,g,hg0,hg,hcone,_,r,hr,hKr,hbase,hcap,hdist⟩ :=
    exists_nonnegative_local_flow_with_end_comparison F C hcanonical V hp hsource L hL
      (neg_lt_zero.mpr htau) hslab hreg hterm hjets hPhi Q hQ hpin
      (fun n => scaleMetric (scale n) (hscale n) gW) x Bmap hR hBsource hBbase hcapture hBconv
  let _ : PseudoMetricSpace V := (P.metric.restrictOpen V).toPseudoMetricSpace
  let _ : MetricSpace V := MetricSpace.ofT0PseudoMetricSpace V
  let p : V := ⟨P.basepoint,hp⟩
  have hmetric0 (a b : V) : edist a b = riemannianEDistOf (g 0) a b := by rw [hg0]; rfl
  have hscalar : metricScalarAt (g 0) p = 1 := by
    rw [hg0,RicciRestriction.metricScalarAt_restrictOpen]
    exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_base_eq_of_metricCG_canonical_domains C hcanonical hbaseOne
  have hsec : ∀ t ∈ Icc (-tau) 0, SecLower (g t) 0 univ := by
    intro t ht z _ v w
    have hn := (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
      (g t) z (by simp [ThreeSpace])).mp (hcone t ht z) v w
    have hslots : (fun i => ![v,w,w,v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
      funext i
      fin_cases i <;> rfl
    simpa only [SecLower,zero_mul,metricRm04StandardAt_apply,hslots] using hn
  let rho := fun n => 1 / Real.sqrt (scale n)
  have hrho (n) : 0 < rho n := one_div_pos.mpr (Real.sqrt_pos.mpr (hscale n))
  have hrho0 : Tendsto rho atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hscaleTop)
  have hball : riemannianClosedBallOf (g 0) p r = Metric.closedBall p r := by
    ext z
    change riemannianEDistOf (g 0) p z ≤ ENNReal.ofReal r ↔ dist z p ≤ r
    rw [← hmetric0,edist_dist,ENNReal.ofReal_le_ofReal_iff hr.le,dist_comm]
  have hscaledBall (n) : riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) (r/4) =
      Metric.closedBall (x n) (r/4*rho n) := by
    have heq : r/4 = Real.sqrt (scale n) * (r/4*rho n) := by
      have hne : Real.sqrt (scale n) ≠ 0 := (Real.sqrt_pos.mpr (hscale n)).ne'
      dsimp only [rho]
      rw [one_div, ← mul_assoc, mul_comm (Real.sqrt (scale n)) (r/4), mul_assoc,
        mul_inv_cancel₀ hne, mul_one]
    conv_lhs => rw [heq]
    rw [riemannianClosedBallOf_scaleMetric]
    ext z
    change riemannianEDistOf gW (x n) z ≤ ENNReal.ofReal (r/4*rho n) ↔ dist z (x n) ≤ r/4*rho n
    rw [← hWmetric,edist_dist,
      ENNReal.ofReal_le_ofReal_iff (mul_pos (div_pos hr (by norm_num)) (hrho n)).le,dist_comm]
  have hdistScaled (n) (a b : W) : DifferentialGeometry.Geometry.Neck.metricDistance (scaleMetric (scale n) (hscale n) gW) a b =
      dist a b / rho n := by
    rw [DifferentialGeometry.Geometry.Neck.metricDistance,edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ← hWmetric,edist_dist,ENNReal.toReal_ofReal dist_nonneg]
    dsimp only [rho]
    rw [one_div,div_inv_eq_mul,mul_comm]
  have hdist0 (a b : V) : DifferentialGeometry.Geometry.Neck.metricDistance (g 0) a b = dist a b := by
    rw [DifferentialGeometry.Geometry.Neck.metricDistance,← hmetric0,edist_dist,ENNReal.toReal_ofReal dist_nonneg]
  apply solution_not_rescaled_cone_limit htau
    ({metric := g} : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := V))
    hg hmetric0 hsec p (by rw [hscalar]; exact one_ne_zero) cone x
    (fun n z => compare n z) rho hrho hrho0 hbase hr hlower (hball ▸ hKr) hcenter
  · filter_upwards [hcap] with n hn
    have hh := hn.2
    change riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) (r/4) ⊆
      (fun z => compare n z) '' riemannianClosedBallOf (g 0) p r at hh
    simpa only [hscaledBall,hball] using hh
  · intro eta heta
    filter_upwards [hdist eta heta] with n hn
    intro a ha b hb
    have hh := hn a (hball.symm ▸ ha) b (hball.symm ▸ hb)
    change |DifferentialGeometry.Geometry.Neck.metricDistance (scaleMetric (scale n) (hscale n) gW) (compare n a) (compare n b) -
      DifferentialGeometry.Geometry.Neck.metricDistance (g 0) a b| < eta at hh
    rwa [hdistScaled,hdist0] at hh

end DifferentialGeometry.RicciFlow
