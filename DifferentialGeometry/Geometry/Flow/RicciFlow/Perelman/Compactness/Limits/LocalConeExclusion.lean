module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Distance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalMetricExtraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.LocalConeExclusion
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Filter.AtTopBot.Archimedean
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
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
import all Mathlib.Topology.Algebra.Order.Field
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Analysis.Pinching.Admissible

open DifferentialGeometry.Topology.Homotopy.LoopModel

public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

open Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem pointed_source_flow_rescaled_cone_exclusion_of_curvature_bound
    {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {f : ℕ → ℕ} (F : Convergence.PointedRiemannianConvergenceMaps X P f) (C : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (V : TopologicalSpace.Opens P.M) (hp : P.basepoint ∈ V) [PathConnectedSpace V]
    (hsource : ∀ n, (V : Set P.M) ⊆ (F.partialDiffeomorph n).source)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ∀ n, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.obj (f n)).M))
    (hS : ∀ n, IsSolutionOn (S n) D)
    {tau : ℝ} (htau : 0 < tau) (hslab : Icc (-tau) 0 ⊆ D.carrier)
    (hreg : Ioo (-tau) 0 ⊆ D.regular)
    (hterminal : ∀ n, (S n).metric 0 = (X.obj (f n)).metric)
    (hbaseOne : ∀ n, metricScalarAt (X.obj (f n)).metric (X.obj (f n)).basepoint = 1)
    (K r : ℝ) (hK : 0 < K) (hr : 0 < r)
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf ((S n).metric 0) (X.obj (f n)).basepoint r))
    (hflowBound : ∀ n, ∀ t ∈ Icc (-tau) 0,
      ∀ x ∈ riemannianClosedBallOf ((S n).metric 0) (X.obj (f n)).basepoint r,
        CurvatureOperator.Derivatives.curvDerivNormSq 0 ((S n).metric t) x ≤ K ^ 2)
    (himage : ∀ n, ∀ z : V, riemannianEDistOf ((S n).metric 0)
      (X.obj (f n)).basepoint (F.partialDiffeomorph n z) ≤ ENNReal.ofReal (r/4))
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
  have hbound (n m : ℕ) (t : ℝ) (ht : t ∈ Icc (-(tau/2)) 0) (z : V) :
      CurvatureOperator.Derivatives.curvDerivNorm m ((S n).metric t) (F.partialDiffeomorph n z) ≤
        shiLocalUniformBound 3 m (K * (tau/4))
          ((r / (4 * Real.exp (9*K*tau))) * Real.sqrt K /
            (4 * Real.exp (9*K*(tau/4)))) * K / Real.sqrt (tau/4)^m := by
    have hh := shi_curvDerivNorm_on_terminal_ball (S n) (hS n)
      (neg_lt_zero.mpr htau) hK hr hslab hreg (X.obj (f n)).basepoint (hcompact n)
      (hflowBound n) m t (by simpa only [add_zero,neg_div] using ht)
      (F.partialDiffeomorph n z) (himage n z)
    simpa only [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace],
      Nat.cast_ofNat,show (3:ℝ)^2=9 by norm_num,zero_sub,neg_neg] using hh
  apply pointed_source_flow_rescaled_cone_exclusion_of_local_comparison F C hcanonical V hp hsource
    S hS (tau := tau/2) (half_pos htau) (Icc_subset_Icc (by linarith) le_rfl |>.trans hslab)
    (fun t ht => hreg ⟨by linarith [ht.1],ht.2⟩) hterminal hbaseOne _ hPhi Q hQ
    (fun t ht => hpinching t ⟨by linarith [ht.1],ht.2⟩) gW hWmetric cone x scale hscale hscaleTop
    Bmap hR hlower hBsource hBbase hcapture hBconv hcenter
  intro L hL m
  refine ⟨shiLocalUniformBound 3 m (K * (tau/4))
    ((r / (4 * Real.exp (9*K*tau))) * Real.sqrt K / (4 * Real.exp (9*K*(tau/4)))) *
      K / Real.sqrt (tau/4)^m, ?_,Eventually.of_forall ?_⟩
  · exact div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hK.le)
      (pow_nonneg (Real.sqrt_nonneg (tau/4)) m)
  intro n t ht z hz
  exact hbound n m t ht z

theorem pointed_local_pullback_flow_rescaled_cone_exclusion
    {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {f : ℕ → ℕ} (F : Convergence.PointedRiemannianConvergenceMaps X P f) (C : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (V : TopologicalSpace.Opens P.M) (hp : P.basepoint ∈ V) [PathConnectedSpace V]
    (hsource : ∀ n, (V : Set P.M) ⊆ (F.partialDiffeomorph n).source)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ∀ n, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.obj (f n)).M))
    (hS : ∀ n, IsSolutionOn (S n) D)
    {tau : ℝ} (htau : 0 < tau) (hslab : Icc (-tau) 0 ⊆ D.carrier)
    (hreg : Ioo (-tau) 0 ⊆ D.regular)
    (hterminal : ∀ n, (S n).metric 0 = (X.obj (f n)).metric)
    (hbaseOne : ∀ n, metricScalarAt (X.obj (f n)).metric (X.obj (f n)).basepoint = 1)
    (K r : ℝ) (hK : 0 < K)
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf ((S n).metric 0) (X.obj (f n)).basepoint r))
    (hflowBound : ∀ n, ∀ t ∈ Icc (-tau) 0,
      ∀ x ∈ riemannianClosedBallOf ((S n).metric 0) (X.obj (f n)).basepoint r,
        CurvatureOperator.Derivatives.curvDerivNormSq 0 ((S n).metric t) x ≤ K ^ 2)
    (himage : ∀ n, ∀ z : V, riemannianEDistOf ((S n).metric 0)
      (X.obj (f n)).basepoint (F.partialDiffeomorph n z) ≤ ENNReal.ofReal (r/4))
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
    (N : ℕ → Type u) [∀ n, TopologicalSpace (N n)]
    [∀ n, ChartedSpace ThreeSpace (N n)] [∀ n, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (N n)] [∀ n, T2Space (N n)]
    (gN : ∀ n, SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (N n))
    (pi : ∀ n, (X.obj (f n)).M → N n)
    (hpi : ∀ n, IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (pi n)) (hipi : ∀ n, Function.Injective (pi n))
    (hmetric : ∀ n, (X.obj (f n)).metric = localPullMetric (gN n) (pi n) (hpi n))
    (hball : ∀ n, (pi n) '' riemannianBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r/4) =
      riemannianBallOf (gN n) (pi n (X.obj (f n)).basepoint) (r/4))
    (A : ∀ n, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W (N n) ∞)
    {R lower upper : ℝ} (hR : 0 < R) (hRr : R ≤ r/4) (hlower : 0 < lower)
    (hAbase : ∀ n, A n (x n) = pi n (X.obj (f n)).basepoint)
    (hAcpt : ∀ n, IsCompact (riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) R))
    (hAsource : ∀ n, riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) R ⊆ (A n).source)
    (hAmetric : ∀ n,
      ∀ y ∈ riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) R,
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        (1-1/((n:ℝ)+2))*(scaleMetric (scale n) (hscale n) gW).inner y v v ≤
          (gN n).inner (A n y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (A n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (A n) y v) ∧
        (gN n).inner (A n y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (A n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (A n) y v) ≤
          (1+1/((n:ℝ)+2))*(scaleMetric (scale n) (hscale n) gW).inner y v v)
    (hcenter : ∀ᶠ n in atTop, dist (x n : UniformSpace.Completion W) q /
      (1 / Real.sqrt (scale n)) ∈ Icc lower upper) : False := by
  have hr : 0 < r := by linarith only [hR, hRr]
  have heps (n : ℕ) : 0 ≤ 1 / ((n:ℝ)+2) ∧ 1 / ((n:ℝ)+2) ≤ 1/2 := by
    refine ⟨by positivity,?_⟩
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hcoarse (n) : ∀ y ∈ riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) R,
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      (1/2:ℝ)*(scaleMetric (scale n) (hscale n) gW).inner y v v ≤
        (gN n).inner (A n y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (A n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (A n) y v) ∧
      (gN n).inner (A n y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (A n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (A n) y v) ≤
        2*(scaleMetric (scale n) (hscale n) gW).inner y v v := by
    intro y hy v
    have hn := metric_inner_self_nonneg (scaleMetric (scale n) (hscale n) gW) y v
    have hc := hAmetric n y hy v
    have hle : (1/2:ℝ) ≤ 1 - 1/((n:ℝ)+2) := by linarith only [(heps n).2]
    have hge : (1 + 1/((n:ℝ)+2)) ≤ 2 := by linarith only [(heps n).2]
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hle hn) hc.1,
      le_trans hc.2 (mul_le_mul_of_nonneg_right hge hn)⟩
  have hproduce (n : ℕ) := Geometry.Metric.exists_inverse_composition_of_localPullMetric
    (scaleMetric (scale n) (hscale n) gW) (gN n) (pi n) (hpi n) (hipi n)
    (X.obj (f n)).metric (hmetric n) (X.obj (f n)).basepoint (x n) hR hRr
    (hball n) (A n) (hAbase n) (hAcpt n) (hAsource n) (hcoarse n)
  choose B hBsource hBtarget hBpi hpiB hBsymm hDbase hDsource hDmetric hDcapture using hproduce
  let Dmap := fun n => (A n).trans (B n)
  have hDcmp : ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
      ∀ y ∈ riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) (R/4),
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        (1-eta)*(scaleMetric (scale n) (hscale n) gW).inner y v v ≤
          (X.obj (f n)).metric.inner (Dmap n y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Dmap n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Dmap n) y v) ∧
        (X.obj (f n)).metric.inner (Dmap n y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Dmap n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Dmap n) y v) ≤
          (1+eta)*(scaleMetric (scale n) (hscale n) gW).inner y v v := by
    intro eta heta
    have hlim : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 (0:ℝ)) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    filter_upwards [hlim.eventually (Iio_mem_nhds heta)] with n hn
    intro y hy v
    rw [hDmetric n y hy]
    have hc := hAmetric n y (riemannianClosedBallOf_mono _ _ (div_le_self hR.le (by norm_num)) hy) v
    have hpos := metric_inner_self_nonneg (scaleMetric (scale n) (hscale n) gW) y v
    have hlt : 1 - eta ≤ 1 - 1/((n:ℝ)+2) := by linarith only [hn]
    have hgt : 1 + 1/((n:ℝ)+2) ≤ 1 + eta := by linarith only [hn]
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hlt hpos) hc.1,
      le_trans hc.2 (mul_le_mul_of_nonneg_right hgt hpos)⟩
  exact pointed_source_flow_rescaled_cone_exclusion_of_curvature_bound F C hcanonical V hp hsource
    S hS htau hslab hreg hterminal hbaseOne K r hK hr hcompact hflowBound himage
    hPhi Q hQ hpinching gW hWmetric cone x scale hscale hscaleTop Dmap
    (div_pos hR (by norm_num)) hlower hDsource hDbase
    (by simpa only [show R/4/4 = R/16 by ring] using hDcapture) hDcmp hcenter

theorem pointed_source_flow_rescaled_cone_exclusion_of_local_curvature
    {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {f : ℕ → ℕ} (F : Convergence.PointedRiemannianConvergenceMaps X P f) (C : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ∀ n, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.obj (f n)).M))
    (hS : ∀ n, IsSolutionOn (S n) D)
    {tau : ℝ} (htau : 0 < tau) (hslab : Icc (-tau) 0 ⊆ D.carrier)
    (hreg : Ioo (-tau) 0 ⊆ D.regular)
    (hterminal : ∀ n, (S n).metric 0 = (X.obj (f n)).metric)
    (hbaseOne : ∀ n, metricScalarAt (X.obj (f n)).metric (X.obj (f n)).basepoint = 1)
    (K r : ℝ) (hK : 0 < K) (hr : 0 < r)
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf ((S n).metric 0) (X.obj (f n)).basepoint r))
    (hflowBound : ∀ n, ∀ t ∈ Icc (-tau) 0,
      ∀ x ∈ riemannianClosedBallOf ((S n).metric 0) (X.obj (f n)).basepoint r,
        CurvatureOperator.Derivatives.curvDerivNormSq 0 ((S n).metric t) x ≤ K ^ 2)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ t ∈ Icc (-tau) 0, ∀ᶠ n in atTop,
      ∀ z ∈ riemannianClosedBallOf ((S n).metric 0) (X.obj (f n)).basepoint r,
        curvatureOperatorLowerBoundAt ((S n).metric t) z
          (metricAlgebraicCurvatureTensorAt ((S n).metric t) z)
          (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt ((S n).metric t) z)))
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
  let _ : CompleteSpace ThreeSpace := FiniteDimensional.completeSpace ℝ ThreeSpace
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have href : ∀ n, (C.domain n).referenceMetric = (C.domain n).limitMetric := by
    intro n
    rw [hcanonical]
    rfl
  obtain ⟨V, hp, hV, _, hevent⟩ :=
    F.exists_precompact_neighborhood_with_image_in_ball C href (by positivity : 0 < r / 4)
  let _ : PathConnectedSpace V := hV
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  let shift : ℕ → ℕ := fun n => n + N
  have hshift : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h N
  let F' := F.compSubseq shift hshift
  let C' := C.compSubseq shift hshift
  have hcan : ∀ n, C'.domain n = CanonicalMetricCompactness.canonicalSourceData F' n := by
    intro n
    change Convergence.MetricSourceData.compSubseq shift hshift n (C.domain (shift n)) = _
    rw [hcanonical]
    rfl
  have hsrc : ∀ n, (V : Set P.M) ⊆ (F'.partialDiffeomorph n).source :=
    fun n => subset_closure.trans (hN (shift n) (Nat.le_add_left N n)).1
  have himage : ∀ n, ∀ z : V, riemannianEDistOf ((S (shift n)).metric 0)
      (X.obj (f (shift n))).basepoint (F'.partialDiffeomorph n z) ≤ ENNReal.ofReal (r / 4) := by
    intro n z
    rw [hterminal]
    exact (hN (shift n) (Nat.le_add_left N n)).2 z z.property |>.le
  apply pointed_source_flow_rescaled_cone_exclusion_of_curvature_bound F' C' hcan V hp hsrc
    (fun n => S (shift n)) (fun n => hS (shift n)) htau hslab hreg
    (fun n => hterminal (shift n)) (fun n => hbaseOne (shift n)) K r hK hr
    (fun n => hcompact (shift n)) (fun n => hflowBound (shift n)) himage
    hPhi (Q ∘ shift) (hQ.comp hshift.tendsto_atTop) _
    gW hWmetric cone (x ∘ shift) (scale ∘ shift) (fun n => hscale (shift n))
    (hscaleTop.comp hshift.tendsto_atTop) (fun n => Bmap (shift n)) hR hlower
    (fun n => hBsource (shift n)) (fun n => hBbase (shift n)) (fun n => hcapture (shift n))
    (fun eta heta => hshift.tendsto_atTop.eventually (hBconv eta heta))
    (hshift.tendsto_atTop.eventually hcenter)
  intro t ht
  filter_upwards [hshift.tendsto_atTop.eventually (hpinching t ht)] with n hn
  intro z
  exact hn (F'.partialDiffeomorph n z)
    ((himage n z).trans (ENNReal.ofReal_le_ofReal (div_le_self hr.le (by norm_num))))
theorem source_flow_rescaled_cone_exclusion_of_curvature_and_volume_lower_bounds
    (X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : ∀ n, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.obj n).M))
    (hS : ∀ n, IsSolutionOn (S n) D)
    {tau : ℝ} (htau : 0 < tau) (hslab : Icc (-tau) 0 ⊆ D.carrier)
    (hreg : Ioo (-tau) 0 ⊆ D.regular)
    (hterminal : ∀ n, (S n).metric 0 = (X.obj n).metric)
    (hbaseOne : ∀ n, metricScalarAt (X.obj n).metric (X.obj n).basepoint = 1)
    (K r : ℝ) (hK : 0 < K) (hr : 0 < r)
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf ((S n).metric 0) (X.obj n).basepoint r))
    (hflowBound : ∀ n, ∀ t ∈ Icc (-tau) 0,
      ∀ x ∈ riemannianClosedBallOf ((S n).metric 0) (X.obj n).basepoint r,
        CurvatureOperator.Derivatives.curvDerivNormSq 0 ((S n).metric t) x ≤ K ^ 2)
    {a₀ κ : ℝ} (ha₀ : 0 < a₀) (hκ : 0 < κ)
    (hvolume : ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ᶠ n in atTop,
      ∀ z ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint (r / 4),
        ENNReal.ofReal (κ * a ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric z a))
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ t ∈ Icc (-tau) 0, ∀ᶠ n in atTop,
      ∀ z ∈ riemannianClosedBallOf ((S n).metric 0) (X.obj n).basepoint r,
        curvatureOperatorLowerBoundAt ((S n).metric t) z
          (metricAlgebraicCurvatureTensorAt ((S n).metric t) z)
          (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt ((S n).metric t) z)))
    {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
    (gW : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (hWmetric : ∀ a b : W, edist a b = riemannianEDistOf gW a b)
    {q : UniformSpace.Completion W} {d : ℝ}
    (cone : DifferentialGeometry.Toponogov.PuncturedConeApproximation q d)
    (x : ℕ → W) (scale : ℕ → ℝ) (hscale : ∀ n, 0 < scale n)
    (hscaleTop : Tendsto scale atTop atTop)
    (Bmap : ∀ n, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W (X.obj n).M ∞)
    {R lower upper : ℝ} (hR : 0 < R) (hlower : 0 < lower)
    (hBsource : ∀ n, riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) R ⊆ (Bmap n).source)
    (hBbase : ∀ n, Bmap n (x n) = (X.obj n).basepoint)
    (hcapture : ∀ n, riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint (R/4) ⊆
      (Bmap n) '' riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) R)
    (hBconv : ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
      ∀ y ∈ riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) R,
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        (1-eta)*(scaleMetric (scale n) (hscale n) gW).inner y v v ≤
          (X.obj n).metric.inner (Bmap n y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Bmap n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Bmap n) y v) ∧
        (X.obj n).metric.inner (Bmap n y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Bmap n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Bmap n) y v) ≤
          (1+eta)*(scaleMetric (scale n) (hscale n) gW).inner y v v)
    (hcenter : ∀ᶠ n in atTop, dist (x n : UniformSpace.Completion W) q /
      (1 / Real.sqrt (scale n)) ∈ Icc lower upper) : False := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  obtain ⟨f, hf, r₀, _, _, P, F, C, hcanonical, _, _, _, _⟩ :=
    exists_pointed_terminal_metric_convergence_of_local_curvature_and_volume_lower_bound
      X S hS hr hK (neg_lt_zero.mpr htau) hslab hreg hterminal
      (Eventually.of_forall fun n => by simpa only [hterminal] using hcompact n)
      (Eventually.of_forall fun n t ht z hz => hflowBound n t ht z (by simpa only [hterminal] using hz))
      ha₀ hκ (by simpa only [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace]] using hvolume)
  let U := fun n => connectedComponentOpen (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.obj n).basepoint
  let hp := fun n => (mem_connectedComponent : (X.obj n).basepoint ∈ U n)
  let F' := F.liftTargetOpen U hp
  apply pointed_source_flow_rescaled_cone_exclusion_of_local_curvature F' C hcanonical
    (fun n => S (f n)) (fun n => hS (f n)) htau hslab hreg
    (fun n => hterminal (f n)) (fun n => hbaseOne (f n)) K r hK hr
    (fun n => hcompact (f n)) (fun n => hflowBound (f n)) hPhi (Q ∘ f)
    (hQ.comp hf.tendsto_atTop)
    (fun t ht => hf.tendsto_atTop.eventually (hpinching t ht)) gW hWmetric cone (x ∘ f)
    (scale ∘ f) (fun n => hscale (f n)) (hscaleTop.comp hf.tendsto_atTop)
    (fun n => Bmap (f n)) hR hlower (fun n => hBsource (f n)) (fun n => hBbase (f n))
    (fun n => hcapture (f n))
    (fun eta heta => hf.tendsto_atTop.eventually (hBconv eta heta))
    (hf.tendsto_atTop.eventually hcenter)
end DifferentialGeometry.RicciFlow
