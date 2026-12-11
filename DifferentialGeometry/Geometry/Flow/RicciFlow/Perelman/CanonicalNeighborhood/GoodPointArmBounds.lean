module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckDiameter
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Field.Basic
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
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Exhaustion
public import DifferentialGeometry.Geometry.Comparison.ScalarComparison
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngleStability
public import DifferentialGeometry.Geometry.Comparison.Toponogov.LowerSupportConvexity
public import DifferentialGeometry.Geometry.Comparison.Toponogov.MetricArmComparison
public import DifferentialGeometry.Geometry.Comparison.Toponogov.PairedRayLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientExtensionLimitInputs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalStrictBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CylinderArmSides
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckArmCrossing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckArmNoReturn
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingPath
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedArmCapture
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedModelConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedNeckLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedShiTerminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedSourceCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaFixedCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SeparatedRayCylinderBranch
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkingCylinderNecks
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalCurvatureBounds
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonDistanceConvergence
public import DifferentialGeometry.Geometry.Geodesic.MinimizingCurve
public import DifferentialGeometry.Topology.Manifold.OrientationLimit
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

@[expose] public section

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

theorem WindowedModelWitness.source_closedBall_compact_secLower
    {eps kappa R r K : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness eps kappa S D x t)
    (heps : eps ≤ 1 / 4) (hR : 0 < R) (hRfull : R + 1 ≤ modelRadius eps)
    (hr : r < Real.sqrt (1 - eps) * R) (hK : 0 ≤ K)
    (hrm : ∀ y ∈ riemannianClosedBallOf (W.model.S.metric 0)
      W.model.basepoint (R + 1), W.model.rmNormSq 0 y ≤ K ^ 2) :
    IsCompact (riemannianClosedBallOf
      (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x r) ∧
      SecLower (rescaledMetric S t (S.scalar t x) W.scalar_pos 0)
        (-(4 * eps * (360 + K))) (riemannianClosedBallOf
          (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x r) := by
  have ht : (0 : ℝ) ∈ Icc (-modelDepth eps) 0 :=
    ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩
  obtain ⟨hcompact, hcapture⟩ := W.source_closedBall_compact_subset hR
    (by linarith) hr ht
  let U : TopologicalSpace.Opens W.model.M :=
    ⟨riemannianBallOf (W.model.S.metric 0) W.model.basepoint (R + 1),
      isOpen_lt (continuous_riemannianEDist (W.model.S.metric 0) W.model.basepoint)
        continuous_const⟩
  have hUball : (U : Set W.model.M) ⊆ riemannianClosedBallOf (W.model.S.metric 0)
      W.model.basepoint (R + 1) := by
    intro y hy
    change riemannianEDistOf (W.model.S.metric 0) W.model.basepoint y <
      ENNReal.ofReal (R + 1) at hy
    exact hy.le
  have hUA : (U : Set W.model.M) ⊆ riemannianClosedBallOf (W.model.S.metric 0)
      W.model.basepoint (modelRadius eps) :=
    hUball.trans (riemannianClosedBallOf_mono _ _ hRfull)
  have hUsource : (U : Set W.model.M) ⊆ W.embedding.source :=
    hUA.trans ((riemannianClosedBallOf_mono _ _ (le_add_of_nonneg_right zero_le_one)).trans
      W.buffered_ball)
  have hnonnegative := secLower_of_pointedFlowNonnegativeCurvatureOperator W.model 0
    (W.model_ancient.nonnegativeCurvatureOperator 0
      (by change (0 : ℝ) ≤ 0; exact le_rfl))
  have hsec := W.comparison.secLower_image U hUsource hUA ht (by linarith)
    (show 2 ≤ modelOrder eps from (by have hh := five_le_modelOrder W.eps_pos heps; omega))
    (show (0 : ℝ) ≤ 0 from le_rfl) hK (fun y _ => hnonnegative y (mem_univ _))
    (fun y hy => hrm y (hUball hy))
  refine ⟨hcompact, ?_⟩
  intro z hz v w
  obtain ⟨y, hy, rfl⟩ := hcapture hz
  have hyU : y ∈ (U : Set W.model.M) := by
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < R + 1)).mpr
      (by linarith))
  have hh := hsec (W.embedding y) ⟨y, hyU, rfl⟩ v w
  simpa only [zero_add, zero_sub] using hh

theorem exists_source_closedBall_compact_secLower_tolerance
    {r eta K : ℝ} (hr : 0 ≤ r) (heta : 0 < eta) (hK : 0 ≤ K) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
        (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (eps kappa : ℝ) (x : M) (t : ℝ) (W : WindowedModelWitness eps kappa S D x t),
        eps ≤ delta →
        (∀ y ∈ riemannianClosedBallOf (W.model.S.metric 0)
          W.model.basepoint (2 * r + 2), W.model.rmNormSq 0 y ≤ K ^ 2) →
        IsCompact (riemannianClosedBallOf
          (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x r) ∧
          SecLower (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) (-eta)
            (riemannianClosedBallOf (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x r) := by
  let R := 2 * r + 2
  have hR : 0 < R := by dsimp only [R]; linarith
  let delta := min (1 / 4 : ℝ) (min (R⁻¹ ^ 2) (eta / (4 * (360 + K))))
  have hd : 0 < delta := lt_min (by norm_num)
    (lt_min (sq_pos_of_pos (inv_pos.mpr hR)) (div_pos heta (by positivity)))
  refine ⟨delta, hd, ?_⟩
  intro M _ _ _ _ D S eps kappa x t W heps hrm
  have heps4 : eps ≤ 1 / 4 := heps.trans (min_le_left _ _)
  have hepsR : eps ≤ R⁻¹ ^ 2 := heps.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hepsK : eps ≤ eta / (4 * (360 + K)) :=
    heps.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hRfull : R ≤ modelRadius eps := by
    have hh := modelRadius_anti W.eps_pos hepsR
    rwa [modelRadius, Real.sqrt_sq (inv_nonneg.mpr hR.le), inv_inv] at hh
  have hsqrt : (1 / 2 : ℝ) < Real.sqrt (1 - eps) := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    linarith
  have hmodel : ∀ y ∈ riemannianClosedBallOf (W.model.S.metric 0)
      W.model.basepoint ((2 * r + 1) + 1), W.model.rmNormSq 0 y ≤ K ^ 2 := by
    simpa only [add_assoc, one_add_one_eq_two] using hrm
  obtain ⟨hc, hs⟩ := W.source_closedBall_compact_secLower heps4
    (show 0 < 2 * r + 1 by linarith)
    (by simpa only [R, add_assoc, one_add_one_eq_two] using hRfull)
    (show r < Real.sqrt (1 - eps) * (2 * r + 1) by nlinarith) hK hmodel
  refine ⟨hc, hs.mono ?_⟩
  have hh := (le_div_iff₀ (by positivity : 0 < 4 * (360 + K))).mp hepsK
  nlinarith

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

end

section
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem exists_uniform_source_closedBall_compact_secLower_tolerance
    {r eta : ℝ} (hr : 0 ≤ r) (heta : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
        (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (eps kappa : ℝ) (x : M) (t : ℝ) (W : WindowedModelWitness eps kappa S D x t),
        eps ≤ delta →
        IsCompact (riemannianClosedBallOf
          (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x r) ∧
          SecLower (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) (-eta)
            (riemannianClosedBallOf (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x r) := by
  obtain ⟨C, hC, hbound⟩ := KappaSolutions.exists_universal_normalized_ancient_curvature_bounds.{u}
  let K := Real.sqrt (C (2 * r + 2))
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  obtain ⟨delta, hdelta, hsource⟩ := exists_source_closedBall_compact_secLower_tolerance hr heta hK
  refine ⟨delta, hdelta, ?_⟩
  intro M _ _ _ _ D S eps kappa x t W heps
  apply hsource M D S eps kappa x t W heps
  intro y hy
  have hh := hbound kappa W.model W.model_ancient W.model_scalar_base (2 * r + 2) y hy 0 le_rfl
  have heq : K ^ 2 = C (2 * r + 2) := Real.sq_sqrt (hC _).le
  rwa [heq]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

end

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem exists_uniform_windowed_tolerances_for_growing_source_balls :
    ∃ delta : ℕ → ℝ, (∀ i, 0 < delta i) ∧ Tendsto delta atTop (𝓝 0) ∧
      ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
        [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
        [∀ i, T2Space (M i)] (D : ℕ → Analysis.TimeInterval.RealTimeInterval)
        (S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)) (kappa : ℝ)
        (x : ∀ i, M i) (t eps : ℕ → ℝ)
        (W : ∀ i, WindowedModelWitness (eps i) kappa (S i) (D i) (x i) (t i)),
        (∀ i, eps i ≤ delta i) → Tendsto eps atTop (𝓝 0) ∧
          ∀ i, IsCompact (riemannianClosedBallOf
              (rescaledMetric (S i) (t i) ((S i).scalar (t i) (x i)) (W i).scalar_pos 0)
              (x i) (8 * ((i : ℝ) + 1))) ∧
            SecLower (rescaledMetric (S i) (t i) ((S i).scalar (t i) (x i)) (W i).scalar_pos 0)
              (-(((i : ℝ) + 1)⁻¹ ^ 4)) (riemannianClosedBallOf
                (rescaledMetric (S i) (t i) ((S i).scalar (t i) (x i)) (W i).scalar_pos 0)
                (x i) (8 * ((i : ℝ) + 1))) := by
  have hn (i : ℕ) : 0 < (i : ℝ) + 1 := by positivity
  have htol (i : ℕ) := exists_uniform_source_closedBall_compact_secLower_tolerance
    (r := 8 * ((i : ℝ) + 1)) (eta := ((i : ℝ) + 1)⁻¹ ^ 4)
    (by positivity) (pow_pos (inv_pos.mpr (hn i)) _)
  choose d hd hspec using htol
  let delta := fun i => min (d i) (((i : ℝ) + 1)⁻¹)
  have hdelta (i : ℕ) : 0 < delta i := lt_min (hd i) (inv_pos.mpr (hn i))
  have hinv : Tendsto (fun i : ℕ => ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)) atTop (𝓝 0))
  have hzero : Tendsto delta atTop (𝓝 0) := squeeze_zero (fun i => (hdelta i).le)
    (fun i => min_le_right _ _) hinv
  refine ⟨delta, hdelta, hzero, ?_⟩
  intro M _ _ _ _ D S kappa x t eps W heps
  refine ⟨squeeze_zero (fun i => (W i).eps_pos.le) heps hzero, ?_⟩
  intro i
  exact hspec i (M i) (D i) (S i) (eps i) kappa (x i) (t i) (W i)
    ((heps i).trans (min_le_left _ _))

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

end
end

@[expose] public section

section
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold CapCore.ThreeSpaceModel ∞ M]

noncomputable def MinimizingArm.scaleMetric
    {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M} {x : M} (a : MinimizingArm g x)
    (Q : ℝ) (hQ : 0 < Q) : MinimizingArm (DifferentialGeometry.scaleMetric Q hQ g) x where
  length := Real.sqrt Q * a.length
  length_pos := mul_pos (Real.sqrt_pos.mpr hQ) a.length_pos
  point := fun s => a.point (s / Real.sqrt Q)
  start := by rw [zero_div, a.start]
  minimizing := by
    intro s hs t ht
    have hq := Real.sqrt_pos.mpr hQ
    have hs' : s / Real.sqrt Q ∈ Icc 0 a.length :=
      ⟨div_nonneg hs.1 hq.le, (div_le_iff₀ hq).mpr (by simpa only [mul_comm] using hs.2)⟩
    have ht' : t / Real.sqrt Q ∈ Icc 0 a.length :=
      ⟨div_nonneg ht.1 hq.le, (div_le_iff₀ hq).mpr (by simpa only [mul_comm] using ht.2)⟩
    change (riemannianEDistOf (DifferentialGeometry.scaleMetric _ _ _) _ _).toReal = _
    rw [edistOf_scale, DifferentialGeometry.Topology.ThreeManifold.MinimizingArm.edistOf_eq a hs' ht', ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal (abs_nonneg _),
      ← sub_div, abs_div, abs_of_pos hq, mul_div_cancel₀ _ hq.ne']

theorem MinimizingArm.mem_closedBall_of_distance_add
    {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M} {x : M} (a b : MinimizingArm g x)
    {s t A : ℝ} (hs : s ∈ Icc 0 a.length) (ht : t ∈ Icc 0 b.length)
    (hsA : s ≤ A) (htA : t ≤ A) {y : M}
    (hlens : riemannianEDistOf g (a.point s) y + riemannianEDistOf g y (b.point t) =
      riemannianEDistOf g (a.point s) (b.point t)) :
    y ∈ riemannianClosedBallOf g x (3 * A) := by
  have hA : 0 ≤ A := hs.1.trans hsA
  have hpair : riemannianEDistOf g (a.point s) (b.point t) ≤ ENNReal.ofReal (s + t) := by
    have hh := riemannianEDistOf_triangle g (a.point s) x (b.point t)
    rw [riemannianEDistOf_comm g (a.point s) x, a.edistOf_start hs, b.edistOf_start ht,
      ← ENNReal.ofReal_add hs.1 ht.1] at hh
    exact hh
  have hleg : riemannianEDistOf g (a.point s) y ≤ ENNReal.ofReal (s + t) := by
    calc
      _ ≤ riemannianEDistOf g (a.point s) y + riemannianEDistOf g y (b.point t) := le_self_add
      _ = _ := hlens
      _ ≤ _ := hpair
  change riemannianEDistOf g x y ≤ ENNReal.ofReal (3 * A)
  calc
    _ ≤ riemannianEDistOf g x (a.point s) + riemannianEDistOf g (a.point s) y :=
      riemannianEDistOf_triangle g x (a.point s) y
    _ ≤ ENNReal.ofReal s + ENNReal.ofReal (s + t) := by
      rw [a.edistOf_start hs]
      exact add_le_add_right hleg _
    _ = ENNReal.ofReal (s + (s + t)) := (ENNReal.ofReal_add hs.1 (add_nonneg hs.1 ht.1)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

theorem _root_.DifferentialGeometry.Geometry.Curvature.SecLower.sectionalBoundedBelowAt_of_minimizingArm_distance_add
    {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M} {x : M} {c A : ℝ}
    (hsec : SecLower g c (riemannianClosedBallOf g x (3 * A)))
    (a b : MinimizingArm g x) {s t : ℝ}
    (hs : s ∈ Icc 0 a.length) (ht : t ∈ Icc 0 b.length) (hsA : s ≤ A) (htA : t ≤ A)
    {y : M} (hlens : riemannianEDistOf g (a.point s) y + riemannianEDistOf g y (b.point t) =
      riemannianEDistOf g (a.point s) (b.point t)) : SectionalBoundedBelowAt g y c := by
  have hball := a.mem_closedBall_of_distance_add b hs ht hsA htA hlens
  intro v w
  exact hsec y hball v w

end DifferentialGeometry.Topology.ThreeManifold
end

end

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private theorem tendsto_inverse_sq_mul_max_of_linear_length_bound
    (L : ℕ → Fin 2 → ℝ)
    (hL : ∀ (i : ℕ) (j : Fin 2), L i j ∈ Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1))) :
    (∀ j, Tendsto (fun i => L i j) atTop atTop) ∧
      Tendsto (fun i : ℕ => (((i : ℝ) + 1)⁻¹ ^ 2) * max (L i 0) (L i 1)) atTop (𝓝 0) := by
  have hn (i : ℕ) : 0 < (i : ℝ) + 1 := by positivity
  have hnat : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun i : ℕ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  refine ⟨fun j => tendsto_atTop_mono (fun i => (hL i j).1) hnat, ?_⟩
  have hinv : Tendsto (fun i : ℕ => ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)) atTop (𝓝 0))
  have hbound (i : ℕ) : ((i : ℝ) + 1)⁻¹ ^ 2 * max (L i 0) (L i 1) ≤
      2 * ((i : ℝ) + 1)⁻¹ := by
    calc
      _ ≤ ((i : ℝ) + 1)⁻¹ ^ 2 * (2 * ((i : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (max_le (hL i 0).2 (hL i 1).2) (sq_nonneg _)
      _ = _ := by field_simp [(hn i).ne']
  have hh := squeeze_zero (fun i => mul_nonneg (sq_nonneg _)
    ((hn i).le.trans ((hL i 0).1.trans (le_max_left _ _)))) hbound (by simpa only [mul_zero] using hinv.const_mul 2)
  simpa only [mul_zero] using hh

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood
end

end

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold

universe u

theorem exists_windowed_tolerances_for_original_arm_lenses :
    ∃ delta : ℕ → ℝ, (∀ i, 0 < delta i) ∧ Tendsto delta atTop (𝓝 0) ∧
      ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
        [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
        [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] (D : ℕ → Analysis.TimeInterval.RealTimeInterval)
        (S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)) (kappa : ℝ)
        (x : ∀ i, M i) (t eps : ℕ → ℝ)
        (W : ∀ i, WindowedModelWitness (eps i) kappa (S i) (D i) (x i) (t i)),
        (∀ i, eps i ≤ delta i) →
        ∀ (arms : ∀ i, Fin 2 → MinimizingArm ((S i).metric (t i)) (x i))
          (ell : ℕ → Fin 2 → ℝ),
          (∀ i j, ell i j ∈ Ioc 0 (arms i j).length) →
          (∀ (i : ℕ) j, Real.sqrt ((S i).scalar (t i) (x i)) * ell i j ∈
            Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1))) →
          let Q := fun i => (S i).scalar (t i) (x i)
          let g := fun i => scaleMetric (Q i) (W i).scalar_pos ((S i).metric (t i))
          let normalized := fun i j => (arms i j).scaleMetric (Q i) (W i).scalar_pos
          let L := fun i j => Real.sqrt (Q i) * ell i j
          Tendsto eps atTop (𝓝 0) ∧
            (∀ i, IsCompact {z : M i |
              riemannianEDistOf (g i) (x i) z ≤ ENNReal.ofReal (4 * max (L i 0) (L i 1))}) ∧
            (∀ i s, s ∈ Icc 0 (L i 0) → ∀ v, v ∈ Icc 0 (L i 1) → ∀ y : M i,
              riemannianEDistOf (g i) ((normalized i 0).point s) y +
                riemannianEDistOf (g i) y ((normalized i 1).point v) =
                riemannianEDistOf (g i) ((normalized i 0).point s) ((normalized i 1).point v) →
              SectionalBoundedBelowAt (g i) y (-(((i : ℝ) + 1)⁻¹ ^ 2) ^ 2)) ∧
            (∀ j, Tendsto (fun i => L i j) atTop atTop) ∧
            Tendsto (fun i : ℕ => ((i : ℝ) + 1)⁻¹ ^ 2 * max (L i 0) (L i 1)) atTop (𝓝 0) := by
  obtain ⟨delta, hdelta, hzero, hsource⟩ := exists_uniform_windowed_tolerances_for_growing_source_balls.{u}
  refine ⟨delta, hdelta, hzero, ?_⟩
  intro M _ _ _ _ _ D S kappa x t eps W heps arms ell hell hlength
  dsimp only
  obtain ⟨hepsZero, hballs⟩ := hsource M D S kappa x t eps W heps
  let Q := fun i => (S i).scalar (t i) (x i)
  let g := fun i => scaleMetric (Q i) (W i).scalar_pos ((S i).metric (t i))
  let normalized := fun i j => (arms i j).scaleMetric (Q i) (W i).scalar_pos
  let L := fun i j => Real.sqrt (Q i) * ell i j
  have hL : ∀ (i : ℕ) j, L i j ∈ Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1)) := hlength
  have hmax (i : ℕ) : max (L i 0) (L i 1) ≤ 2 * ((i : ℝ) + 1) :=
    max_le (hL i 0).2 (hL i 1).2
  have hball (i : ℕ) : IsCompact (riemannianClosedBallOf (g i) (x i) (8 * ((i : ℝ) + 1))) ∧
      SecLower (g i) (-(((i : ℝ) + 1)⁻¹ ^ 4))
        (riemannianClosedBallOf (g i) (x i) (8 * ((i : ℝ) + 1))) := by
    simpa only [g, Q, rescaledMetric_zero] using hballs i
  obtain ⟨hlong, hsmall⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.tendsto_inverse_sq_mul_max_of_linear_length_bound L hL
  refine ⟨hepsZero, ?_, ?_, hlong, hsmall⟩
  · intro i
    exact (hball i).1.of_isClosed_subset
      (isClosed_le (continuous_riemannianEDist (g i) (x i)) continuous_const)
      (riemannianClosedBallOf_mono _ _ (by linarith [hmax i]))
  · intro i s hs v hv y hlens
    have hLlength (j : Fin 2) : L i j ≤ (normalized i j).length :=
      mul_le_mul_of_nonneg_left (hell i j).2 (Real.sqrt_nonneg _)
    have hs' : s ∈ Icc 0 (normalized i 0).length := ⟨hs.1, hs.2.trans (hLlength 0)⟩
    have hv' : v ∈ Icc 0 (normalized i 1).length := ⟨hv.1, hv.2.trans (hLlength 1)⟩
    have hsec' : SecLower (g i) (-(((i : ℝ) + 1)⁻¹ ^ 2) ^ 2)
        (riemannianClosedBallOf (g i) (x i) (3 * max (L i 0) (L i 1))) := by
      have hp : (((i : ℝ) + 1)⁻¹ ^ 2) ^ 2 = ((i : ℝ) + 1)⁻¹ ^ 4 := by ring
      rw [hp]
      intro z hz
      exact (hball i).2 z (riemannianClosedBallOf_mono (g i) (x i)
        (show 3 * max (L i 0) (L i 1) ≤ 8 * ((i : ℝ) + 1) by
          nlinarith [hmax i, (show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i)]) hz)
    exact hsec'.sectionalBoundedBelowAt_of_minimizingArm_distance_add
      (normalized i 0) (normalized i 1) hs' hv'
      (hs.2.trans (le_max_left _ _)) (hv.2.trans (le_max_right _ _)) hlens

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

end

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Topology.ThreeManifold

universe u

theorem exists_windowed_tolerances_for_original_arm_comparisonAngles :
    ∃ delta : ℕ → ℝ, (∀ i, 0 < delta i) ∧ Tendsto delta atTop (𝓝 0) ∧
      ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
        [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
        [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] (D : ℕ → Analysis.TimeInterval.RealTimeInterval)
        (S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)) (kappa : ℝ)
        (x : ∀ i, M i) (t eps : ℕ → ℝ)
        (W : ∀ i, WindowedModelWitness (eps i) kappa (S i) (D i) (x i) (t i)),
        (∀ i, eps i ≤ delta i) →
        ∀ (arms : ∀ i, Fin 2 → MinimizingArm ((S i).metric (t i)) (x i))
          (ell : ℕ → Fin 2 → ℝ),
          (∀ i j, ell i j ∈ Ioc 0 (arms i j).length) →
          (∀ (i : ℕ) j, Real.sqrt ((S i).scalar (t i) (x i)) * ell i j ∈
            Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1))) →
          ∀ theta : ℝ, 0 < theta →
            (∀ᶠ i in atTop, theta ≤ comparisonAngle (ell i 0) (ell i 1)
              (DifferentialGeometry.Geometry.Neck.metricDistance ((S i).metric (t i))
                ((arms i 0).point (ell i 0)) ((arms i 1).point (ell i 1)))) →
            ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop,
              theta / 2 ≤ comparisonAngle r r
                (DifferentialGeometry.Geometry.Neck.metricDistance
                  (rescaledMetric (S i) (t i) ((S i).scalar (t i) (x i)) (W i).scalar_pos 0)
                  ((arms i 0).point (r / Real.sqrt ((S i).scalar (t i) (x i))))
                  ((arms i 1).point (r / Real.sqrt ((S i).scalar (t i) (x i))))) := by
  obtain ⟨delta, hdelta, hzero, hinput⟩ := exists_windowed_tolerances_for_original_arm_lenses.{u}
  refine ⟨delta, hdelta, hzero, ?_⟩
  intro M _ _ _ _ _ D S kappa x t eps W heps arms ell hell hlength theta htheta hangle
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let Q := fun i => (S i).scalar (t i) (x i)
  let g := fun i => scaleMetric (Q i) (W i).scalar_pos ((S i).metric (t i))
  let normalized := fun i j => (arms i j).scaleMetric (Q i) (W i).scalar_pos
  let L := fun i j => Real.sqrt (Q i) * ell i j
  obtain ⟨_hepsZero, hcompact, hsec, hlong, hsmall⟩ :=
    hinput M D S kappa x t eps W heps arms ell hell hlength
  have hLpos (i : ℕ) (j : Fin 2) : 0 < L i j :=
    mul_pos (Real.sqrt_pos.mpr (W i).scalar_pos) (hell i j).1
  have hLlength (i : ℕ) (j : Fin 2) : L i j ≤ (normalized i j).length :=
    mul_le_mul_of_nonneg_left (hell i j).2 (Real.sqrt_nonneg _)
  have hmetric (i : ℕ) (j : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 (L i j))
      (v : ℝ) (hv : v ∈ Icc 0 (L i j)) :
      riemannianEDistOf (g i) ((normalized i j).point s) ((normalized i j).point v) =
        ENNReal.ofReal |s - v| :=
    DifferentialGeometry.Topology.ThreeManifold.MinimizingArm.edistOf_eq (normalized i j) ⟨hs.1, hs.2.trans (hLlength i j)⟩
      ⟨hv.1, hv.2.trans (hLlength i j)⟩
  have hend (i : ℕ) (j : Fin 2) : (normalized i j).point (L i j) = (arms i j).point (ell i j) := by
    change (arms i j).point ((Real.sqrt (Q i) * ell i j) / Real.sqrt (Q i)) = _
    rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (W i).scalar_pos).ne']
  have hdist (i : ℕ) (y z : M i) : DifferentialGeometry.Geometry.Neck.metricDistance (g i) y z =
      Real.sqrt (Q i) * DifferentialGeometry.Geometry.Neck.metricDistance ((S i).metric (t i)) y z := by
    simp only [g, DifferentialGeometry.Geometry.Neck.metricDistance, edistOf_scale, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hangleNorm : ∀ᶠ i in atTop, theta ≤ comparisonAngle (L i 0) (L i 1)
      (riemannianEDistOf (g i) ((normalized i 0).point (L i 0))
        ((normalized i 1).point (L i 1))).toReal := by
    filter_upwards [hangle] with i hi
    change theta ≤ comparisonAngle (L i 0) (L i 1)
      (DifferentialGeometry.Geometry.Neck.metricDistance (g i) ((normalized i 0).point (L i 0)) ((normalized i 1).point (L i 1)))
    rw [hend, hend, hdist]
    dsimp only [L]
    rw [comparisonAngle_scale _ _ _ (Real.sqrt_pos.mpr (W i).scalar_pos)]
    exact hi
  have hh := eventually_comparisonAngle_ge_half_of_sectional_lower_bound_on_minimizing_lenses
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x (fun i j => (normalized i j).point) L
    (fun i : ℕ => ((i : ℝ) + 1)⁻¹ ^ 2) (fun i => by positivity) hLpos
    (fun i j => (normalized i j).start) hmetric hcompact hsec hlong hsmall htheta hangleNorm
  intro r hr
  simpa only [normalized, MinimizingArm.scaleMetric, g, Q, rescaledMetric_zero, DifferentialGeometry.Geometry.Neck.metricDistance] using hh r hr

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

end
end

@[expose] public section

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u v

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N] [PreconnectedSpace N]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem WindowedModelWitness.tendsto_composed_inverse_arm_distance_sub
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i s, s ∈ Ioo (-modelDepth (delta i)) 0 →
      parabolicTime (t i) ((S i).scalar (t i) (x i)) s ∈ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ B : ℝ, 0 < B → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-B) 0) order eta))
    (a b : ∀ i, Topology.ThreeManifold.MinimizingArm ((S (phi i)).metric (t (phi i))) (x (phi i)))
    (ha : Tendsto (fun i => Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) *
      (a i).length) atTop atTop)
    (hb : Tendsto (fun i => Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) *
      (b i).length) atTop atTop)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let Psi := fun i => Geometry.Metric.partialDiffeomorphTransMixed
      (F.partialDiffeomorph i) (W (phi i)).embedding
    let Q := fun i => (S (phi i)).scalar (t (phi i)) (x (phi i))
    Tendsto (fun i =>
      DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0)
        ((Psi i).symm ((a i).point (r / Real.sqrt (Q i))))
        ((Psi i).symm ((b i).point (s / Real.sqrt (Q i)))) -
      DifferentialGeometry.Geometry.Neck.metricDistance (rescaledMetric (S (phi i)) (t (phi i)) (Q i)
        (W (phi i)).scalar_pos 0)
        ((a i).point (r / Real.sqrt (Q i))) ((b i).point (s / Real.sqrt (Q i))))
      atTop (𝓝 0) := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let Psi := fun i => Geometry.Metric.partialDiffeomorphTransMixed
    (F.partialDiffeomorph i) (W (phi i)).embedding
  let Q := fun i => (S (phi i)).scalar (t (phi i)) (x (phi i))
  let A := max r s
  have hA : 0 ≤ A := hr.trans (le_max_left _ _)
  let g := fun i => rescaledMetric (S (phi i)) (t (phi i)) (Q i) (W (phi i)).scalar_pos
  let y := fun i => (Psi i).symm ((a i).point (r / Real.sqrt (Q i)))
  let z := fun i => (Psi i).symm ((b i).point (s / Real.sqrt (Q i)))
  let K := riemannianClosedBallOf (L.S.metric 0) L.basepoint (4 * (A + 1))
  obtain ⟨hK, hcapture⟩ := WindowedModelWitness.eventually_composed_minimizingArm_prefix_capture hS W hdelta
    hreg L hcomplete hphi F hcmp A hA
  have hcaptured : ∀ᶠ i in atTop,
      y i ∈ K ∧ z i ∈ K ∧
        Psi i (y i) = (a i).point (r / Real.sqrt (Q i)) ∧
        Psi i (z i) = (b i).point (s / Real.sqrt (Q i)) := by
    filter_upwards [hcapture, ha.eventually_ge_atTop r, hb.eventually_ge_atTop s] with i hi hai hbi
    have hq : 0 < Real.sqrt (Q i) := Real.sqrt_pos.mpr (W (phi i)).scalar_pos
    have har : r / Real.sqrt (Q i) ∈ Icc 0 (a i).length :=
      ⟨div_nonneg hr hq.le, (div_le_iff₀ hq).mpr (by simpa only [mul_comm] using hai)⟩
    have hbs : s / Real.sqrt (Q i) ∈ Icc 0 (b i).length :=
      ⟨div_nonneg hs hq.le, (div_le_iff₀ hq).mpr (by simpa only [mul_comm] using hbi)⟩
    have hcar := hi.2.2 (a i) _ har (by
      change Real.sqrt (Q i) * (r / Real.sqrt (Q i)) ≤ A
      rw [mul_div_cancel₀ _ hq.ne']
      exact le_max_left _ _)
    have hcbs := hi.2.2 (b i) _ hbs (by
      change Real.sqrt (Q i) * (s / Real.sqrt (Q i)) ≤ A
      rw [mul_div_cancel₀ _ hq.ne']
      exact le_max_right _ _)
    exact ⟨(hcar.2.2 _ ⟨har.1, le_rfl⟩).2.1,
      (hcbs.2.2 _ ⟨hbs.1, le_rfl⟩).2.1,
      (hcar.2.2 _ ⟨har.1, le_rfl⟩).2.2.2,
      (hcbs.2.2 _ ⟨hbs.1, le_rfl⟩).2.2.2⟩
  have he := DifferentialGeometry.Geometry.Metric.Convergence.tendsto_metricDistance_sub_of_comparisons L.S.metric g Psi
    (show (0 : ℝ) ∈ Icc (-1) 0 by norm_num)
    (⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete _ hcomplete⟩ : RiemannianMetricComplete (L.S.metric 0))
    (fun eps heps K' hK' => WindowedModelWitness.eventually_composed_comparison hS W hdelta hreg L hcomplete
      hphi F hcmp hK' zero_lt_one 0 heps) hK y z (hcaptured.mono fun _ hi => ⟨hi.1, hi.2.1⟩)
  have he' := he.neg
  simp only [neg_zero] at he'
  apply he'.congr'
  filter_upwards [hcaptured] with i hi
  change -(DifferentialGeometry.Geometry.Neck.metricDistance (g i 0) (Psi i (y i)) (Psi i (z i)) -
    DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) (y i) (z i)) = _
  rw [hi.2.2.1, hi.2.2.2, neg_sub]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

end

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem WindowedModelWitness.exists_composed_original_arm_rays
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i s, s ∈ Ioo (-modelDepth (delta i)) 0 →
      parabolicTime (t i) ((S i).scalar (t i) (x i)) s ∈ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ B : ℝ, 0 < B → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-B) 0) order eta))
    (arms : ∀ i, Fin 2 →
      Topology.ThreeManifold.MinimizingArm ((S (phi i)).metric (t (phi i))) (x (phi i)))
    (hlength : ∀ j, Tendsto (fun i => Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) *
      (arms i j).length) atTop atTop)
    {theta : ℝ} (htheta : 0 < theta)
    (hangle : ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop,
      theta ≤ comparisonAngle r r
        (DifferentialGeometry.Geometry.Neck.metricDistance (rescaledMetric (S (phi i)) (t (phi i))
          ((S (phi i)).scalar (t (phi i)) (x (phi i))) (W (phi i)).scalar_pos 0)
          ((arms i 0).point (r / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))
          ((arms i 1).point (r / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))))))) :
    let Psi : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M (M (phi i)) ∞ := fun i => Geometry.Metric.partialDiffeomorphTransMixed
      (F.partialDiffeomorph i) (W (phi i)).embedding
    let Q := fun i => (S (phi i)).scalar (t (phi i)) (x (phi i))
    ∃ rays : Fin 2 × ℝ≥0 → L.M,
      MapClusterPt rays atTop
        (fun i z => (Psi i).symm ((arms i z.1).point ((z.2 : ℝ) / Real.sqrt (Q i)))) ∧
      (∀ j, rays (j, 0) = L.basepoint) ∧
      (∀ j s t, DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) (rays (j, s)) (rays (j, t)) =
        |(s : ℝ) - t|) ∧
      ∀ r : ℝ≥0, 0 < r → theta / 2 ≤ comparisonAngle r r
        (DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) (rays (0, r)) (rays (1, r))) := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : Nonempty L.M := ⟨L.basepoint⟩
  let _ : ConnectedSpace L.M := ⟨inferInstance⟩
  let P := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.properMetricOn (L.atTime 0) hcomplete
    (inferInstanceAs (ConnectedSpace L.M))
  let m : MetricSpace L.M := P.ms.replaceTopology (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.ProperMetricOn.top_eq _ P).symm
  let _ : MetricSpace L.M := m
  have hm : m = P.ms := MetricSpace.replaceTopology_eq _ _
  let _ : ProperSpace L.M := by
    change @ProperSpace L.M m.toPseudoMetricSpace
    rw [hm]
    exact P.proper
  have hrealizes (y z : L.M) :
      riemannianEDistOf (L.S.metric 0) y z = ENNReal.ofReal (dist y z) := P.realizes y z
  have hdist (y z : L.M) : DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) y z = dist y z := by
    exact (congrArg ENNReal.toReal (hrealizes y z)).trans
      (ENNReal.toReal_ofReal dist_nonneg)
  let Psi : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M (M (phi i)) ∞ := fun i => Geometry.Metric.partialDiffeomorphTransMixed
    (F.partialDiffeomorph i) (W (phi i)).embedding
  let Q := fun i => (S (phi i)).scalar (t (phi i)) (x (phi i))
  let g := fun i => rescaledMetric (S (phi i)) (t (phi i)) (Q i) (W (phi i)).scalar_pos 0
  let f : ℕ → Fin 2 × ℝ≥0 → L.M := fun i z =>
    (Psi i).symm ((arms i z.1).point ((z.2 : ℝ) / Real.sqrt (Q i)))
  have hq (i : ℕ) : 0 < Real.sqrt (Q i) := Real.sqrt_pos.mpr (W (phi i)).scalar_pos
  have hzero : ∀ i j, f i (j, 0) = L.basepoint := by
    intro i j
    have hbase : Psi i L.basepoint = x (phi i) := by
      change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
      rw [show F.map i L.basepoint = (W (phi i)).model.basepoint from F.basepoint_map i]
      exact (W (phi i)).base_map
    have hp : L.basepoint ∈ (Psi i).source := by
      refine ⟨F.base_mem i, ?_⟩
      change F.map i L.basepoint ∈ (W (phi i)).embedding.source
      rw [show F.map i L.basepoint = (W (phi i)).model.basepoint from F.basepoint_map i]
      apply (W (phi i)).buffered_ball
      change riemannianEDistOf _ _ _ ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le
    change (Psi i).symm ((arms i j).point ((0 : ℝ) / Real.sqrt (Q i))) = L.basepoint
    rw [zero_div, (arms i j).start, ← hbase]
    exact (Psi i).left_inv' hp
  have hpair (j : Fin 2) (r s : ℝ≥0) : ∀ᶠ i in atTop,
      DifferentialGeometry.Geometry.Neck.metricDistance (g i)
        ((arms i j).point ((r : ℝ) / Real.sqrt (Q i)))
        ((arms i j).point ((s : ℝ) / Real.sqrt (Q i))) = |(r : ℝ) - s| := by
    filter_upwards [(hlength j).eventually_ge_atTop (r : ℝ),
      (hlength j).eventually_ge_atTop (s : ℝ)] with i hi hj
    have hr : (r : ℝ) / Real.sqrt (Q i) ∈ Icc 0 (arms i j).length :=
      ⟨div_nonneg r.coe_nonneg (hq i).le, (div_le_iff₀ (hq i)).mpr (by simpa only [mul_comm] using hi)⟩
    have hs : (s : ℝ) / Real.sqrt (Q i) ∈ Icc 0 (arms i j).length :=
      ⟨div_nonneg s.coe_nonneg (hq i).le, (div_le_iff₀ (hq i)).mpr (by simpa only [mul_comm] using hj)⟩
    change (riemannianEDistOf (rescaledMetric _ _ _ _ 0) _ _).toReal = _
    rw [edistOf_rescaledMetric_zero, Topology.ThreeManifold.MinimizingArm.edistOf_eq (arms i j) hr hs,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (hq i).le, ENNReal.toReal_ofReal (abs_nonneg _),
      ← sub_div, abs_div, abs_of_pos (hq i), mul_div_cancel₀ _ (hq i).ne']
  have hsub (j k : Fin 2) (r s : ℝ≥0) :
      Tendsto (fun i => DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) (f i (j, r)) (f i (k, s)) -
        DifferentialGeometry.Geometry.Neck.metricDistance (g i) ((arms i j).point ((r : ℝ) / Real.sqrt (Q i)))
          ((arms i k).point ((s : ℝ) / Real.sqrt (Q i)))) atTop (𝓝 0) :=
    WindowedModelWitness.tendsto_composed_inverse_arm_distance_sub
      hS W hdelta hreg L hcomplete hphi F hcmp (fun i => arms i j) (fun i => arms i k)
      (hlength j) (hlength k) r.coe_nonneg s.coe_nonneg
  have hpairs : ∀ j : Fin 2, ∀ r s : ℝ≥0,
      Tendsto (fun i => dist (f i (j, r)) (f i (j, s))) atTop (𝓝 (dist r s)) := by
    intro j r s
    have he := hsub j j r s
    have hs : Tendsto (fun i => DifferentialGeometry.Geometry.Neck.metricDistance (g i)
        ((arms i j).point ((r : ℝ) / Real.sqrt (Q i)))
        ((arms i j).point ((s : ℝ) / Real.sqrt (Q i)))) atTop (𝓝 (dist r s)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hpair j r s] with i hi
      simpa only [NNReal.dist_eq] using hi.symm
    have hh := (he.add hs).congr' (Eventually.of_forall fun i =>
      (sub_add_cancel _ _).trans (hdist (f i (j, r)) (f i (j, s))))
    simpa only [zero_add] using hh
  have hangle' : ∀ r : ℝ≥0, 0 < r → ∀ᶠ i in atTop,
      theta / 2 ≤ comparisonAngle r r (dist (f i (0, r)) (f i (1, r))) := by
    intro r hr
    have hb : ∀ᶠ i in atTop,
        0 ≤ DifferentialGeometry.Geometry.Neck.metricDistance (g i) ((arms i 0).point ((r : ℝ) / Real.sqrt (Q i)))
          ((arms i 1).point ((r : ℝ) / Real.sqrt (Q i))) ∧
        DifferentialGeometry.Geometry.Neck.metricDistance (g i) ((arms i 0).point ((r : ℝ) / Real.sqrt (Q i)))
          ((arms i 1).point ((r : ℝ) / Real.sqrt (Q i))) ≤ 2 * r := by
      filter_upwards [hpair 0 0 r, hpair 1 0 r] with i h0 h1
      simp only [NNReal.coe_zero, zero_div, (arms i 0).start, (arms i 1).start,
        zero_sub, abs_neg, abs_of_nonneg r.coe_nonneg] at h0 h1
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      have htri := riemannianEDistOf_triangle (g i)
        ((arms i 0).point ((r : ℝ) / Real.sqrt (Q i))) (x (phi i))
        ((arms i 1).point ((r : ℝ) / Real.sqrt (Q i)))
      rw [riemannianEDistOf_comm (g i)
        ((arms i 0).point ((r : ℝ) / Real.sqrt (Q i))) (x (phi i))] at htri
      have hfinite {d : ℝ≥0∞} (hd : d.toReal = (r : ℝ)) : d ≠ ⊤ := by
        intro htop
        exact (ne_of_gt (show (0 : ℝ) < r from hr))
          (hd.symm.trans ((congrArg ENNReal.toReal htop).trans ENNReal.toReal_top))
      have hfin0 := hfinite h0
      have hfin1 := hfinite h1
      have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin0, hfin1⟩) htri
      rw [ENNReal.toReal_add hfin0 hfin1] at ht
      change _ ≤ DifferentialGeometry.Geometry.Neck.metricDistance (g i) _ _ + DifferentialGeometry.Geometry.Neck.metricDistance (g i) _ _ at ht
      rw [h0, h1] at ht
      simpa only [two_mul, DifferentialGeometry.Geometry.Neck.metricDistance] using ht
    have he := hsub 0 1 r r
    have ht := eventually_comparisonAngle_half_lt_of_sub_tendsto_zero hr htheta hb
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) he (hangle r hr)
    filter_upwards [ht] with i hi
    have hi' : theta / 2 ≤ comparisonAngle r r
        (DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) (f i (0, r)) (f i (1, r))) := hi.le
    simpa only [hdist] using hi'
  obtain ⟨rays, hcluster, hiso, hbase, hang⟩ :=
    exists_isometric_rays_of_approximate_rays_comparisonAngle_lower f L.basepoint (theta / 2)
      hzero hpairs hangle'
  refine ⟨rays, hcluster, hbase, ?_, ?_⟩
  · intro j r s
    exact (hdist _ _).trans (((hiso j).dist_eq r s).trans (NNReal.dist_eq r s))
  · simpa only [hdist] using hang

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

end
end

@[expose] public section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem WindowedModelWitness.orientable_limit_of_orientable_sources
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i s, s ∈ Ioo (-modelDepth (delta i)) 0 →
      parabolicTime (t i) ((S i).scalar (t i) (x i)) s ∈ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hL : IsAncientKappaSolution kappa L)
    (o : ∀ i, DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (M i))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ B : ℝ, 0 < B → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-B) 0) order eta)) :
    Nonempty (DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection L.M) := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : ConnectedSpace L.M := hL.connected
  have hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime 0) :=
    hL.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl)
  let Psi : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M (M (phi i)) ∞ := fun i =>
    Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  let X : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel := ⟨fun i => {
    M := M i
    basepoint := x i
    metric := rescaledMetric (S i) (t i) ((S i).scalar (t i) (x i)) (W i).scalar_pos 0 }⟩
  have hbasePsi (i : ℕ) : Psi i L.basepoint = x (phi i) := by
    change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
    rw [show F.map i L.basepoint = (W (phi i)).model.basepoint from F.basepoint_map i]
    exact (W (phi i)).base_map
  have hsource : ∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop, K ⊆ (Psi i).source := by
    intro K hK
    exact (WindowedModelWitness.eventually_composed_comparison hS W hdelta hreg L hcomplete
      hphi F hcmp hK zero_lt_one 0 zero_lt_one).mono fun _ hi => hi.1
  let _ : PreconnectedSpace (L.atTime 0).M := inferInstanceAs (PreconnectedSpace L.M)
  obtain ⟨sigma, hsigma, G, _, _, hconn⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps.exists_subsequence_of_eventually_contains_compacts
      (X := X) (P := L.atTime 0) (f := phi) Psi hbasePsi hsource
  obtain ⟨_, _, O, _⟩ := DifferentialGeometry.Topology.Manifold.exists_subsequence_preserves_tangentOrientation G
    (fun i => (hconn i).isPreconnected) o
  exact ⟨O⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

@[expose] public section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_windowed_tolerances_for_original_arm_cylinder_limit :
    ∃ delta : ℕ → ℝ, (∀ i, 0 < delta i) ∧ Tendsto delta atTop (𝓝 0) ∧
      ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
        [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
        [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
        (D : ℕ → Analysis.TimeInterval.RealTimeInterval) (S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)),
        (∀ i, IsSolutionOn (S i) (D i)) →
        (∀ i, DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (M i)) → ∀ (kappa : ℝ)
          (x : ∀ i, M i) (t eps : ℕ → ℝ)
          (W : ∀ i, WindowedModelWitness (eps i) kappa (S i) (D i) (x i) (t i)),
          (∀ i, eps i ≤ delta i) →
          (∀ i, Ioo (t i - (eps i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular) →
          ∀ (arms : ∀ i, Fin 2 → Topology.ThreeManifold.MinimizingArm ((S i).metric (t i)) (x i))
            (ell : ℕ → Fin 2 → ℝ),
            (∀ i j, ell i j ∈ Ioc 0 (arms i j).length) →
            (∀ (i : ℕ) j, Real.sqrt ((S i).scalar (t i) (x i)) * ell i j ∈
              Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1))) →
            ∀ theta : ℝ, 0 < theta →
              (∀ᶠ i in atTop, theta ≤ comparisonAngle (ell i 0) (ell i 1)
                (DifferentialGeometry.Geometry.Neck.metricDistance ((S i).metric (t i))
                  ((arms i 0).point (ell i 0)) ((arms i 1).point (ell i 1)))) →
              ∃ (L : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (phi : ℕ → ℕ),
                StrictMono phi ∧ IsAncientKappaSolution kappa L ∧ PointedFlowScalarAtBase L 1 ∧
                ∃ F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩ (L.atTime 0) phi,
                  (∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
                    ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
                      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
                        (F.map i) K (Icc (-A) 0) order eta)) ∧
                  ∃ (p : Sphere 2) (e : Diffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder L.M ∞),
                    e (p, 0) = L.basepoint ∧
                    (∀ s : ℝ, s ≤ 0 → DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (L.S.metric s) e =
                      Geometry.Neck.cylinderReferenceMetric s) ∧
                    (∀ beta : ℝ, 0 < beta → beta < 1 / 11 →
                      ∃ nk : StrongNeck L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval beta L.basepoint 0,
                        nk.map = e.toPartialDiffeomorph ∧ nk.center = p) ∧
                    ∃ rays : Fin 2 × ℝ≥0 → L.M,
                      MapClusterPt rays atTop (fun i z =>
                        (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding).symm
                          ((arms (phi i) z.1).point
                            ((z.2 : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))) ∧
                      (∀ j, rays (j, 0) = L.basepoint) ∧
                      (∀ j s v, DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) (rays (j, s)) (rays (j, v)) =
                        |(s : ℝ) - v|) ∧
                      ∀ r : ℝ≥0, 0 < r → theta / 4 ≤ comparisonAngle r r
                        (DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) (rays (0, r)) (rays (1, r))) := by
  obtain ⟨delta, hdelta, hzero, hangleSource⟩ := exists_windowed_tolerances_for_original_arm_comparisonAngles.{u}
  refine ⟨delta, hdelta, hzero, ?_⟩
  intro M _ _ _ _ _ D S hS o kappa x t eps W heps hregular arms ell hell hlength theta htheta hangle
  have hepsZero : Tendsto eps atTop (𝓝 0) := squeeze_zero (fun i => (W i).eps_pos.le) heps hzero
  have hsourceAngles := hangleSource M D S kappa x t eps W heps arms ell hell hlength theta htheta hangle
  let models := fun i => (W i).model
  obtain ⟨L, phi, hphi, Phi, hL, hbase, _hK, _hconv, hcmp⟩ :=
    KappaSolutions.exists_ancientKappa_fixed_kappa_compactness models
      (fun i => (W i).model_ancient) (fun i => (W i).model_scalar_base)
  let _ : ConnectedSpace L.M := hL.connected
  have hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime 0) := hL.complete 0 (by simp)
  let F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩ (L.atTime 0) phi :=
    Phi.atTime (X := KappaSolutions.ancientPointedFlowSeq models) (L := L) 0
  have hcmp' : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta) :=
    fun K hK A hA order eta heta => hcmp (-A) 0 (by linarith) le_rfl K hK order eta heta
  have hreg : ∀ i s, s ∈ Ioo (-modelDepth (eps i)) 0 →
      parabolicTime (t i) ((S i).scalar (t i) (x i)) s ∈ (D i).regular :=
    fun i s hs => ((W i).normalized_window (hregular i)).2 hs
  have hlong : ∀ j, Tendsto (fun i => Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) *
      (arms (phi i) j).length) atTop atTop := by
    intro j
    have hnat : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have hl : ∀ i : ℕ, (i : ℝ) + 1 ≤ Real.sqrt ((S i).scalar (t i) (x i)) * (arms i j).length :=
      fun i => (hlength i j).1.trans (mul_le_mul_of_nonneg_left (hell i j).2 (Real.sqrt_nonneg _))
    exact (tendsto_atTop_mono hl hnat).comp hphi.tendsto_atTop
  obtain ⟨rays, hcluster, hraybase, hraymetric, hrayangle⟩ :=
    WindowedModelWitness.exists_composed_original_arm_rays hS W hepsZero hreg L hcomplete
      hphi.tendsto_atTop F hcmp' (fun i => arms (phi i)) hlong (half_pos htheta)
      (fun r hr => hphi.tendsto_atTop.eventually (hsourceAngles r hr))
  obtain ⟨O⟩ := WindowedModelWitness.orientable_limit_of_orientable_sources
    hS W hepsZero hreg L hL o hphi.tendsto_atTop F hcmp'
  have hangleEventually : ∀ᶠ r : ℝ≥0 in atTop, (theta / 2) / 2 ≤ comparisonAngle r r
      (DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) (rays (0, r)) (rays (1, r))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with r hr
    exact hrayangle r hr
  obtain ⟨C, htrivial⟩ := KappaSolutions.exists_trivial_shrinkingCylinderCover_of_rays_comparisonAngle_lower
    L hL hbase O (fun r => rays (0, r)) (fun r => rays (1, r))
    (fun s v => hraymetric 0 s v) (fun s v => hraymetric 1 s v)
    (hraybase 0) (hraybase 1) (half_pos (half_pos htheta)) hangleEventually
  obtain ⟨p, e, hmark, hmetric, hnecks⟩ :=
    KappaSolutions.exists_strongNeck_of_shrinkingCylinderCover_trivialModel L C htrivial hbase
  refine ⟨L, phi, hphi, hL, hbase, F, hcmp', p, e, hmark, hmetric, hnecks,
    rays, hcluster, hraybase, hraymetric, ?_⟩
  intro r hr
  simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hrayangle r hr

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

@[expose] public section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem exists_frequently_original_arm_opposite_neck_coordinates
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩ (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    (arms : ∀ i, Fin 2 → Topology.ThreeManifold.MinimizingArm ((S (phi i)).metric (t (phi i))) (x (phi i)))
    (hlength : ∀ j, Tendsto (fun i => Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) *
      (arms i j).length) atTop atTop)
    (e : Diffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder L.M ∞) (p : Sphere 2) (hmark : e (p, 0) = L.basepoint)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (L.S.metric 0) e = Geometry.Neck.cylinderReferenceMetric 0)
    (hnecks : ∀ beta : ℝ, 0 < beta → beta < 1 / 11 →
      ∃ nk : StrongNeck L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval beta L.basepoint 0, nk.map = e.toPartialDiffeomorph ∧ nk.center = p)
    (rays : Fin 2 × ℝ≥0 → L.M)
    (hradial : ∀ j r, DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) L.basepoint (rays (j, r)) = r)
    (hcluster : MapClusterPt rays atTop (fun i z =>
      (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding).symm
        ((arms i z.1).point ((z.2 : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))))
    {theta : ℝ} (htheta : 0 < theta)
    (hangle : ∀ r : ℝ≥0, 0 < r → theta ≤ comparisonAngle r r
      (DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) (rays (0, r)) (rays (1, r))))
    {alpha : ℝ} (halpha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11) (H : ℝ) :
    ∃ r : ℝ≥0, 0 < r ∧ ∃ᶠ i in atTop,
      ∃ nk : StrongNeck (S (phi i)) (D (phi i)) (2 * alpha) (x (phi i)) (t (phi i)),
        nk.map = Geometry.Metric.partialDiffeomorphTransMixed e.toPartialDiffeomorph
          (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ∧
        (∀ j : Fin 2, (r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) ∈
          Ioo 0 (arms i j).length) ∧
        (∀ j : Fin 2, ∀ s ∈ Icc 0 ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))),
          (arms i j).point s ∈ nk.map.target) ∧
        (((nk.map.symm ((arms i 0).point ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2 < -H ∧
          H < (nk.map.symm ((arms i 1).point ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2) ∨
        ((nk.map.symm ((arms i 1).point ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2 < -H ∧
          H < (nk.map.symm ((arms i 0).point ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2)) := by
  let Psi := fun i => Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  let Q := fun i => (S (phi i)).scalar (t (phi i)) (x (phi i))
  have hQ (i : ℕ) : 0 < Q i := (W (phi i)).scalar_pos
  obtain ⟨r, hr, hsides⟩ := exists_strict_original_inverse_arm_endpoint_sides L
    (fun i => (S (phi i)).metric (t (phi i))) (fun i => x (phi i)) Psi Q hQ
    arms hlength e p hmark hmetric rays hradial hcluster htheta hangle H
  have heps : 0 < Geometry.Neck.neckModelTolerance alpha / 2 := half_pos (Geometry.Neck.neckModelTolerance_pos halpha)
  have hepslt : Geometry.Neck.neckModelTolerance alpha / 2 < Geometry.Neck.neckModelTolerance alpha :=
    half_lt_self (Geometry.Neck.neckModelTolerance_pos halpha)
  have hepssmall : Geometry.Neck.neckModelTolerance alpha / 2 < 1 / 11 := by
    have halphalt : alpha < 1 / 11 := calc
      alpha < alpha + alpha := lt_add_of_pos_right alpha halpha
      _ = 2 * alpha := (two_mul alpha).symm
      _ < 1 / 11 := hsmall
    exact hepslt.trans ((Geometry.Neck.neckModelTolerance_le alpha).trans_lt halphalt)
  obtain ⟨modelNeck, hmodelMap, _hmodelCenter⟩ := hnecks _ heps hepssmall
  have htransport := modelNeck.eventually_transport_of_windowed_models hS W hdelta hreg L hcomplete
    hphi F hcmp halpha hsmall hepslt
  have hsourceNecks : ∀ᶠ i in atTop,
      ∃ nk : StrongNeck (S (phi i)) (D (phi i)) (2 * alpha) (x (phi i)) (t (phi i)),
        nk.map = Geometry.Metric.partialDiffeomorphTransMixed e.toPartialDiffeomorph (Psi i) := by
    filter_upwards [htransport] with i hi
    have hbase : (W (phi i)).embedding (F.map i L.basepoint) = x (phi i) := by
      rw [show F.map i L.basepoint = (W (phi i)).model.basepoint from F.basepoint_map i]
      exact (W (phi i)).base_map
    rw [hbase] at hi
    obtain ⟨nk, hn⟩ := hi
    refine ⟨nk, ?_⟩
    rw [hn, hmodelMap]
    rfl
  have hcapture := (WindowedModelWitness.eventually_composed_minimizingArm_prefix_capture
    hS W hdelta (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete
    hphi F hcmp (r : ℝ) r.coe_nonneg).2
  have hfreq : ∃ᶠ i in atTop,
      ((r : ℝ) / Real.sqrt (Q i) ∈ Ioo 0 (arms i 0).length ∧
        (r : ℝ) / Real.sqrt (Q i) ∈ Ioo 0 (arms i 1).length) ∧
      (((e.symm ((Psi i).symm ((arms i 0).point ((r : ℝ) / Real.sqrt (Q i))))).2 < -H ∧
          H < (e.symm ((Psi i).symm ((arms i 1).point ((r : ℝ) / Real.sqrt (Q i))))).2) ∨
        ((e.symm ((Psi i).symm ((arms i 1).point ((r : ℝ) / Real.sqrt (Q i))))).2 < -H ∧
          H < (e.symm ((Psi i).symm ((arms i 0).point ((r : ℝ) / Real.sqrt (Q i))))).2)) := by
    rcases hsides with hsides | hsides
    · exact hsides.mono fun _ hi => ⟨⟨hi.1, hi.2.1⟩, Or.inl hi.2.2⟩
    · exact hsides.mono fun _ hi => ⟨⟨hi.1, hi.2.1⟩, Or.inr hi.2.2⟩
  refine ⟨r, hr, ((hfreq.and_eventually hsourceNecks).and_eventually hcapture).mono ?_⟩
  intro i hi
  obtain ⟨nk, hmap⟩ := hi.1.2
  have hmem (j : Fin 2) : (r : ℝ) / Real.sqrt (Q i) ∈ Ioo 0 (arms i j).length :=
    Fin.cases hi.1.1.1.1 (fun j => Fin.cases hi.1.1.1.2 (fun k => Fin.elim0 k) j) j
  have htarget (j : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 ((r : ℝ) / Real.sqrt (Q i))) :
      (arms i j).point s ∈ nk.map.target := by
    have hc := hi.2.2.2 (arms i j) ((r : ℝ) / Real.sqrt (Q i))
      ⟨(hmem j).1.le, (hmem j).2.le⟩
      (by rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hQ i)).ne'])
    have hy := (hc.2.2 s hs).1
    rw [hmap]
    exact ⟨hy, mem_univ _⟩
  refine ⟨nk, hmap, hmem, htarget, ?_⟩
  rw [hmap]
  exact hi.1.1.2

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

@[expose] public section

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedArm_partialDiffeomorph_trans_assoc
    {A B C : Type u}
    [TopologicalSpace A] [ChartedSpace ThreeSpace A]
    [TopologicalSpace B] [ChartedSpace ThreeSpace B]
    [TopologicalSpace C] [ChartedSpace ThreeSpace C]
    (f : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder A ∞)
    (g : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel A B ∞)
    (h : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel B C ∞) :
    Geometry.Metric.partialDiffeomorphTransMixed f (Geometry.Metric.partialDiffeomorphTransMixed g h) =
      Geometry.Metric.partialDiffeomorphTransMixed (Geometry.Metric.partialDiffeomorphTransMixed f g) h := by
  apply (show Function.Injective (fun k : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder C ∞ =>
      k.toPartialEquiv) from by
    intro k l hkl
    cases k
    cases l
    cases hkl
    rfl)
  exact (PartialEquiv.trans_assoc f.toPartialEquiv g.toPartialEquiv h.toPartialEquiv).symm

theorem exists_windowed_tolerances_for_original_arm_neck_positions :
    ∃ delta : ℕ → ℝ, (∀ i, 0 < delta i) ∧ Tendsto delta atTop (𝓝 0) ∧
      ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
        [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
        [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
        (D : ℕ → Analysis.TimeInterval.RealTimeInterval) (S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)),
        (∀ i, IsSolutionOn (S i) (D i)) →
        (∀ i, DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (M i)) → ∀ (kappa : ℝ)
          (x : ∀ i, M i) (t eps : ℕ → ℝ)
          (W : ∀ i, WindowedModelWitness (eps i) kappa (S i) (D i) (x i) (t i)),
          (∀ i, eps i ≤ delta i) →
          (∀ i, Ioo (t i - (eps i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular) →
          ∀ (arms : ∀ i, Fin 2 → Topology.ThreeManifold.MinimizingArm ((S i).metric (t i)) (x i))
            (ell : ℕ → Fin 2 → ℝ),
            (∀ i j, ell i j ∈ Ioc 0 (arms i j).length) →
            (∀ (i : ℕ) j, Real.sqrt ((S i).scalar (t i) (x i)) * ell i j ∈
              Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1))) →
            ∀ theta : ℝ, 0 < theta →
              (∀ᶠ i in atTop, theta ≤ comparisonAngle (ell i 0) (ell i 1)
                (DifferentialGeometry.Geometry.Neck.metricDistance ((S i).metric (t i))
                  ((arms i 0).point (ell i 0)) ((arms i 1).point (ell i 1)))) →
              ∀ alpha : ℝ, 0 < alpha → 2 * alpha < 1 / 11 → ∀ H : ℝ,
                ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∃ r : ℝ≥0, 0 < r ∧ ∃ᶠ i in atTop,
                  ∃ (modelMap : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder (W (phi i)).model.M ∞)
                    (nk : StrongNeck (S (phi i)) (D (phi i)) (2 * alpha) (x (phi i)) (t (phi i))),
                    nk.map = Geometry.Metric.partialDiffeomorphTransMixed modelMap (W (phi i)).embedding ∧
                    (∀ j : Fin 2, (r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) ∈
                      Ioo 0 (arms (phi i) j).length) ∧
                    (∀ j : Fin 2, ∀ s ∈ Icc 0 ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))),
                      (arms (phi i) j).point s ∈ nk.map.target) ∧
                    (((nk.map.symm ((arms (phi i) 0).point
                        ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2 < -H ∧
                      H < (nk.map.symm ((arms (phi i) 1).point
                        ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2) ∨
                    ((nk.map.symm ((arms (phi i) 1).point
                        ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2 < -H ∧
                      H < (nk.map.symm ((arms (phi i) 0).point
                        ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2)) := by
  obtain ⟨delta, hdelta, hzero, hlimit⟩ := exists_windowed_tolerances_for_original_arm_cylinder_limit.{u}
  refine ⟨delta, hdelta, hzero, ?_⟩
  intro M _ _ _ _ _ D S hS o kappa x t eps W heps hregular arms ell hell hlength theta htheta hangle alpha halpha hsmall H
  obtain ⟨L, phi, hphi, hL, _hbase, F, hcmp, p, e, hmark, hmetric, hnecks,
      rays, hcluster, hraybase, hraymetric, hrayangle⟩ :=
    hlimit M D S hS o kappa x t eps W heps hregular arms ell hell hlength theta htheta hangle
  let _ : ConnectedSpace L.M := hL.connected
  have hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime 0) := hL.complete 0 (by simp)
  have hepsZero : Tendsto eps atTop (𝓝 0) := squeeze_zero (fun i => (W i).eps_pos.le) heps hzero
  have hlong : ∀ j, Tendsto (fun i => Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) *
      (arms (phi i) j).length) atTop atTop := by
    intro j
    have hnat : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have hl : ∀ i : ℕ, (i : ℝ) + 1 ≤ Real.sqrt ((S i).scalar (t i) (x i)) * (arms i j).length :=
      fun i => (hlength i j).1.trans (mul_le_mul_of_nonneg_left (hell i j).2 (Real.sqrt_nonneg _))
    exact (tendsto_atTop_mono hl hnat).comp hphi.tendsto_atTop
  have hradial (j : Fin 2) (r : ℝ≥0) :
      DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) L.basepoint (rays (j, r)) = r := by
    rw [← hraybase j]
    simpa only [NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg r.coe_nonneg] using hraymetric j 0 r
  obtain ⟨r, hr, hpositions⟩ := exists_frequently_original_arm_opposite_neck_coordinates
    hS W hepsZero hregular L hcomplete hphi.tendsto_atTop F hcmp (fun i => arms (phi i))
    hlong e p hmark (hmetric 0 le_rfl) hnecks rays hradial hcluster
    (div_pos htheta (by norm_num : (0 : ℝ) < 4)) hrayangle halpha hsmall H
  refine ⟨phi, hphi, r, hr, hpositions.mono ?_⟩
  intro i hi
  obtain ⟨nk, hmap, hmem, htarget, hsides⟩ := hi
  refine ⟨Geometry.Metric.partialDiffeomorphTransMixed e.toPartialDiffeomorph (F.partialDiffeomorph i),
    nk, ?_, hmem, htarget, hsides⟩
  exact hmap.trans (_root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedArm_partialDiffeomorph_trans_assoc e.toPartialDiffeomorph
    (F.partialDiffeomorph i) (W (phi i)).embedding)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

end

section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_windowed_tolerances_for_original_arm_opposite_slices :
    ∃ delta : ℕ → ℝ, (∀ i, 0 < delta i) ∧ Tendsto delta atTop (𝓝 0) ∧
      ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
        [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
        [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
        (D : ℕ → Analysis.TimeInterval.RealTimeInterval) (S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)),
        (∀ i, IsSolutionOn (S i) (D i)) →
        (∀ i, DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (M i)) → ∀ (kappa : ℝ)
          (x : ∀ i, M i) (t eps : ℕ → ℝ)
          (W : ∀ i, WindowedModelWitness (eps i) kappa (S i) (D i) (x i) (t i)),
          (∀ i, eps i ≤ delta i) →
          (∀ i, Ioo (t i - (eps i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular) →
          ∀ (arms : ∀ i, Fin 2 → Topology.ThreeManifold.MinimizingArm ((S i).metric (t i)) (x i))
            (ell : ℕ → Fin 2 → ℝ),
            (∀ i j, ell i j ∈ Ioc 0 (arms i j).length) →
            (∀ (i : ℕ) j, Real.sqrt ((S i).scalar (t i) (x i)) * ell i j ∈
              Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1))) →
            ∀ theta : ℝ, 0 < theta →
              (∀ᶠ i in atTop, theta ≤ comparisonAngle (ell i 0) (ell i 1)
                (DifferentialGeometry.Geometry.Neck.metricDistance ((S i).metric (t i))
                  ((arms i 0).point (ell i 0)) ((arms i 1).point (ell i 1)))) →
              ∀ alpha : ℝ, 0 < alpha → 2 * alpha < 1 / 11 → ∀ H : ℝ, 0 < H →
                ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∃ r : ℝ≥0, 0 < r ∧ ∃ᶠ i in atTop,
                  ∃ (modelMap : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder (W (phi i)).model.M ∞)
                    (nk : StrongNeck (S (phi i)) (D (phi i)) (2 * alpha) (x (phi i)) (t (phi i))),
                    nk.map = Geometry.Metric.partialDiffeomorphTransMixed modelMap (W (phi i)).embedding ∧
                    (∀ j : Fin 2, (r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) ∈
                      Ioo 0 (arms (phi i) j).length) ∧
                    (∀ j : Fin 2, ∀ s ∈ Icc 0 ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))),
                      (arms (phi i) j).point s ∈ nk.map.target) ∧
                    ∃ sa sb : ℝ, sa ∈ Ioc 0 ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))) ∧
                      sb ∈ Ioc 0 ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))) ∧
                      ∃ pa pb : Sphere 2,
                        (((arms (phi i) 0).point sa = nk.map (pa, -H) ∧
                          (arms (phi i) 1).point sb = nk.map (pb, H)) ∨
                        ((arms (phi i) 0).point sa = nk.map (pa, H) ∧
                          (arms (phi i) 1).point sb = nk.map (pb, -H))) := by
  obtain ⟨delta, hdelta, hzero, hpositions⟩ := exists_windowed_tolerances_for_original_arm_neck_positions.{u}
  refine ⟨delta, hdelta, hzero, ?_⟩
  intro M _ _ _ _ _ D S hS o kappa x t eps W heps hregular arms ell hell hlength theta htheta hangle alpha halpha hsmall H hH
  obtain ⟨phi, hphi, r, hr, hfreq⟩ := hpositions M D S hS o kappa x t eps W heps hregular
    arms ell hell hlength theta htheta hangle alpha halpha hsmall H
  refine ⟨phi, hphi, r, hr, hfreq.mono ?_⟩
  intro i hi
  obtain ⟨modelMap, nk, hmap, hmem, htarget, hsides⟩ := hi
  have hcross (j : Fin 2) (h : ℝ) (hh : h ≠ 0)
      (hbetween : h ∈ uIcc 0
        (nk.map.symm ((arms (phi i) j).point
          ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))))).2) :
      ∃ s' ∈ Ioc 0 ((r : ℝ) / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i)))),
        ∃ p : Sphere 2, (arms (phi i) j).point s' = nk.map (p, h) :=
    nk.exists_arm_slice_crossing (arms (phi i) j) ⟨(hmem j).1, (hmem j).2.le⟩
      hh (htarget j) hbetween
  refine ⟨modelMap, nk, hmap, hmem, htarget, ?_⟩
  rcases hsides with hsides | hsides
  · obtain ⟨sa, hsa, pa, hpa⟩ := hcross 0 (-H) (neg_ne_zero.mpr hH.ne') (by
      rw [uIcc_of_ge (by linarith [hsides.1])]
      exact ⟨hsides.1.le, by linarith⟩)
    obtain ⟨sb, hsb, pb, hpb⟩ := hcross 1 H hH.ne' (by
      rw [uIcc_of_le (by linarith [hsides.2])]
      exact ⟨hH.le, hsides.2.le⟩)
    exact ⟨sa, sb, hsa, hsb, pa, pb, Or.inl ⟨hpa, hpb⟩⟩
  · obtain ⟨sa, hsa, pa, hpa⟩ := hcross 0 H hH.ne' (by
      rw [uIcc_of_le (by linarith [hsides.2])]
      exact ⟨hH.le, hsides.2.le⟩)
    obtain ⟨sb, hsb, pb, hpb⟩ := hcross 1 (-H) (neg_ne_zero.mpr hH.ne') (by
      rw [uIcc_of_ge (by linarith [hsides.1])]
      exact ⟨hsides.1.le, by linarith⟩)
    exact ⟨sa, sb, hsa, hsb, pa, pb, Or.inr ⟨hpa, hpb⟩⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

end
end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_good_point_neck_arm_bounds
    (kappa : ℝ) {alpha theta : ℝ} (halpha : 0 < alpha) (hsmall : alpha < 1 / 44)
    (htheta : 0 < theta) :
    ∃ Lmin Lmax epsStar C : ℝ,
      0 < Lmin ∧ Lmin < Lmax ∧ 0 < epsStar ∧ epsStar < alpha ∧ 1 ≤ C ∧
      ∀ (D : Analysis.TimeInterval.RealTimeInterval) (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D),
        DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection P.M → ∀ (eps : ℝ) (x : P.M) (t : ℝ),
          WindowedModelWitness eps kappa P.S D x t → eps ≤ epsStar →
          Ioo (t - (eps * P.S.scalar t x)⁻¹) t ⊆ D.regular →
          ∀ (a b : Topology.ThreeManifold.MinimizingArm (P.S.metric t) x) (s v : ℝ),
            s ∈ Ioc 0 a.length → v ∈ Ioc 0 b.length →
            Real.sqrt (P.S.scalar t x) * s ∈ Icc Lmin Lmax →
            Real.sqrt (P.S.scalar t x) * v ∈ Icc Lmin Lmax →
            theta ≤ comparisonAngle s v (DifferentialGeometry.Geometry.Neck.metricDistance (P.S.metric t) (a.point s) (b.point v)) →
            ∃ (neck : StrongNeck P.S D (2 * alpha) x t)
              (path : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath (a.point a.length) (b.point b.length)
                (neck.map '' (univ ×ˢ ({0} : Set ℝ)))),
              (path.intersection = 1 ∨ path.intersection = -1) ∧
              (∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
              (∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
              ∀ y ∈ neck.map '' (univ ×ˢ Icc (-10 : ℝ) 10),
                ∀ z ∈ neck.map '' (univ ×ˢ Icc (-10 : ℝ) 10),
                  DifferentialGeometry.Geometry.Neck.metricDistance (P.S.metric t) y z ≤ C / Real.sqrt (P.S.scalar t x) := by
  classical
  obtain ⟨C, hC, hdiam⟩ := metricDistance_core_le_of_neckCoreDiameterBound neckCoreDiameterBound_holds.{u}
  let C' := max 1 C
  have hC' : 1 ≤ C' := le_max_left _ _
  suffices hresult : ∃ Lmin Lmax epsStar : ℝ,
      0 < Lmin ∧ Lmin < Lmax ∧ 0 < epsStar ∧ epsStar < alpha ∧
      ∀ (D : Analysis.TimeInterval.RealTimeInterval) (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D),
        DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection P.M → ∀ (eps : ℝ) (x : P.M) (t : ℝ),
          WindowedModelWitness eps kappa P.S D x t → eps ≤ epsStar →
          Ioo (t - (eps * P.S.scalar t x)⁻¹) t ⊆ D.regular →
          ∀ (a b : Topology.ThreeManifold.MinimizingArm (P.S.metric t) x) (s v : ℝ),
            s ∈ Ioc 0 a.length → v ∈ Ioc 0 b.length →
            Real.sqrt (P.S.scalar t x) * s ∈ Icc Lmin Lmax →
            Real.sqrt (P.S.scalar t x) * v ∈ Icc Lmin Lmax →
            theta ≤ comparisonAngle s v (DifferentialGeometry.Geometry.Neck.metricDistance (P.S.metric t) (a.point s) (b.point v)) →
            ∃ (neck : StrongNeck P.S D (2 * alpha) x t)
              (path : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath (a.point a.length) (b.point b.length)
                (neck.map '' (univ ×ˢ ({0} : Set ℝ)))),
              (path.intersection = 1 ∨ path.intersection = -1) ∧
              (∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
              (∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) by
    obtain ⟨Lmin, Lmax, epsStar, hLmin, hLmax, heps, hepsAlpha, hbody⟩ := hresult
    refine ⟨Lmin, Lmax, epsStar, C', hLmin, hLmax, heps, hepsAlpha, hC', ?_⟩
    intro D P o eps x t W heps' hreg a b s v hs hv hsa hvb hang
    obtain ⟨nk, path, hinter, hano, hbno⟩ := hbody D P o eps x t W heps' hreg a b s v hs hv hsa hvb hang
    refine ⟨nk, path, hinter, hano, hbno, ?_⟩
    intro y hy z hz
    exact (hdiam P.M D P.S (2 * alpha) x t nk y hy z hz).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  obtain ⟨delta, hdelta, _hdeltaZero, hcrossings⟩ := exists_windowed_tolerances_for_original_arm_opposite_slices.{u}
  by_contra! h
  have hbad (n : ℕ) := h ((n : ℝ) + 1) (2 * ((n : ℝ) + 1))
    (min (delta n) (alpha / 2)) (by positivity) (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
    (lt_min (hdelta n) (half_pos halpha)) ((min_le_right _ _).trans_lt (half_lt_self halpha))
  choose D P o eps x t W heps hreg a b s v hs hv hsa hvb hangle hnone using hbad
  let arms := fun i => ![a i, b i]
  let ell := fun i => ![s i, v i]
  have hell (i : ℕ) (j : Fin 2) : ell i j ∈ Ioc 0 (arms i j).length := by
    fin_cases j
    · exact hs i
    · exact hv i
  have hlength (i : ℕ) (j : Fin 2) : Real.sqrt ((P i).S.scalar (t i) (x i)) * ell i j ∈
      Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1)) := by
    fin_cases j
    · exact hsa i
    · exact hvb i
  obtain ⟨phi, hphi, r, _hr, hfreq⟩ := hcrossings (fun i => (P i).M) D (fun i => (P i).S)
    (fun i => (P i).isSolution) o kappa x t eps W
    (fun i => (heps i).trans (min_le_left _ _)) hreg arms ell hell hlength
    theta htheta (Eventually.of_forall hangle) alpha halpha (by linarith) 20 (by norm_num)
  have hafter : ∀ᶠ i in atTop, ∀ j : Fin 2,
      (r : ℝ) / Real.sqrt ((P (phi i)).S.scalar (t (phi i)) (x (phi i))) ≤ ell (phi i) j := by
    have hnat : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    filter_upwards [(hnat.comp hphi.tendsto_atTop).eventually_ge_atTop (r : ℝ)] with i hi
    intro j
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (W (phi i)).scalar_pos)).mpr
    simpa only [mul_comm] using hi.trans (hlength (phi i) j).1
  obtain ⟨i, hcross, hafteri⟩ := (hfreq.and_eventually hafter).exists
  obtain ⟨_modelMap, nk, _hmap, hmem, _htarget, sa, sb, hsa', hsb', pa, pb, hsides⟩ := hcross
  have hasa : sa ∈ Icc 0 (a (phi i)).length := ⟨hsa'.1.le, hsa'.2.trans (hmem 0).2.le⟩
  have hbsb : sb ∈ Icc 0 (b (phi i)).length := ⟨hsb'.1.le, hsb'.2.trans (hmem 1).2.le⟩
  have hreserve : 17 ≤ Real.sqrt (1 - 2 * alpha) * 19 := by
    have hh : (18 : ℝ) / 19 < Real.sqrt (1 - 2 * alpha) := by
      apply (Real.lt_sqrt (by norm_num)).mpr
      nlinarith
    nlinarith
  have hins : (20 : ℝ) < (2 * alpha)⁻¹ :=
    (lt_inv_comm₀ (by norm_num) (by positivity)).mpr (by linarith)
  obtain ⟨hano, hbno, path, hinter⟩ := exists_transversePath_of_opposite_slices_of_radial_reserve
    nk (R := 19) (H := 20) (by norm_num) (by norm_num) hreserve hins
    (a (phi i)) (b (phi i)) hasa hbsb hsides
  obtain ⟨w, hw, hwin⟩ := hnone (phi i) nk path hinter
    (fun w hw => hano w ⟨hsa'.2.trans ((hafteri 0).trans hw.1), hw.2⟩)
  exact hbno w ⟨hsb'.2.trans ((hafteri 1).trans hw.1), hw.2⟩ hwin

theorem good_point_neck_arm_bounds
    (kappa : ℝ) {alpha theta : ℝ} (halpha : 0 < alpha) (hsmall : alpha < 1 / 44)
    (htheta : 0 < theta) :
    ∃ Lmin Lmax epsStar C : ℝ,
      0 < Lmin ∧ Lmin < Lmax ∧ 0 < epsStar ∧ epsStar < alpha ∧ 1 ≤ C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
        IsSolutionOn S D → ∀ (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (t : ℝ),
          Ioo (t - (epsStar * S.scalar t x)⁻¹) t ⊆ D.regular →
          OrientedWitness S D o epsStar kappa x t →
          ∀ (a b : Topology.ThreeManifold.MinimizingArm (S.metric t) x) (s v : ℝ),
            s ∈ Ioc 0 a.length → v ∈ Ioc 0 b.length →
            Real.sqrt (S.scalar t x) * s ∈ Icc Lmin Lmax →
            Real.sqrt (S.scalar t x) * v ∈ Icc Lmin Lmax →
            theta ≤ comparisonAngle s v (DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) (a.point s) (b.point v)) →
            ∃ (neck : StrongNeck S D (2 * alpha) x t)
              (path : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransversePath (a.point a.length) (b.point b.length)
                (neck.map '' (univ ×ˢ ({0} : Set ℝ)))),
              (path.intersection = 1 ∨ path.intersection = -1) ∧
              (∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
              (∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
              ∀ y ∈ neck.map '' (univ ×ˢ Icc (-10 : ℝ) 10),
                ∀ z ∈ neck.map '' (univ ×ˢ Icc (-10 : ℝ) 10),
                  DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) y z ≤ C / Real.sqrt (S.scalar t x) := by
  obtain ⟨Lmin, Lmax, epsStar, C, hLmin, hLmax, heps, hepsAlpha, hC, hbody⟩ :=
    exists_good_point_neck_arm_bounds kappa halpha hsmall htheta
  refine ⟨Lmin, Lmax, epsStar, C, hLmin, hLmax, heps, hepsAlpha, hC, ?_⟩
  intro M _ _ _ _ _ D S hS o x t hreg hW
  let P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D := { M := M, basepoint := x, S := S, isSolution := hS }
  exact hbody D P o epsStar x t hW.choose le_rfl hreg

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
