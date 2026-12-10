module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckArmNoReturn
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingPath
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedModelConvergence
public import DifferentialGeometry.Geometry.Geodesic.MinimizingCurve
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real

public section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace ThreeSpace (M i)] [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem WindowedModelWitness.eventually_composed_minimizingArm_prefix_capture
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i s, s ∈ Ioo (-modelDepth (delta i)) 0 →
      parabolicTime (t i) ((S i).scalar (t i) (x i)) s ∈ (D i).regular)
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ B : ℝ, 0 < B → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-B) 0) order eta))
    (A : ℝ) (hA : 0 ≤ A) :
    IsCompact (riemannianClosedBallOf (L.S.metric 0) L.basepoint (4 * (A + 1))) ∧
      ∀ᶠ i in atTop,
        let Psi : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M (M (phi i)) ∞ :=
    Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
        riemannianClosedBallOf (L.S.metric 0) L.basepoint (4 * (A + 1)) ⊆ Psi.source ∧
        Psi L.basepoint = x (phi i) ∧
        ∀ (a : Topology.ThreeManifold.MinimizingArm ((S (phi i)).metric (t (phi i))) (x (phi i)))
          (s : ℝ), s ∈ Icc 0 a.length →
          Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) * s ≤ A →
          ContinuousOn (fun v => Psi.symm (a.point v)) (Icc 0 s) ∧
          Psi.symm (a.point 0) = L.basepoint ∧
          ∀ v ∈ Icc 0 s,
            a.point v ∈ Psi.target ∧
            Psi.symm (a.point v) ∈
              riemannianClosedBallOf (L.S.metric 0) L.basepoint (4 * (A + 1)) ∧
            Psi.symm (a.point v) ∈ Psi.source ∧
            Psi (Psi.symm (a.point v)) = a.point v := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let R : ℝ := 4 * (A + 1)
  have hR : 0 < R := by dsimp only [R]; linarith only [hA]
  have hscale (p q : ℝ) (hpq : (1 - (1 / 2 : ℝ)) * p ≤ q)
      (hq : 0 ≤ q) : p ≤ (2 : ℝ) ^ 2 * q := by
    linarith only [hpq, hq]
  have hmetricComplete : RiemannianMetricComplete (L.S.metric 0) :=
    ⟨MetricComplete.complete (L.atTime 0) hcomplete⟩
  have hK := RiemannianMetricComplete.closedEBall_isCompact hmetricComplete L.basepoint R
  refine ⟨hK, ?_⟩
  have hcomparisons := WindowedModelWitness.eventually_composed_comparison hS W hdelta hreg
    L hcomplete hphi F hcmp hK (show (0 : ℝ) < 1 by norm_num) 0
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hcomparisons] with i hi
  let Psi : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M (M (phi i)) ∞ :=
    Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  let g := rescaledMetric (S (phi i)) (t (phi i))
    ((S (phi i)).scalar (t (phi i)) (x (phi i))) (W (phi i)).scalar_pos 0
  obtain ⟨hsource, cmp⟩ := hi
  obtain ⟨cmp⟩ := cmp
  have hbase : Psi L.basepoint = x (phi i) := by
    change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
    have hb : F.map i L.basepoint = (W (phi i)).model.basepoint := F.basepoint_map i
    rw [hb]
    exact (W (phi i)).base_map
  have hlower := fun y hy v => by
    have hh := (cmp.equivalence 0 (by norm_num) y hy v).1
    rw [cmp.pullback_eq 0 y hy (fun _ => v)] at hh
    change (1 - (1 / 2 : ℝ)) * (L.S.metric 0).inner y v v ≤
      g.inner (Psi y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Psi y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Psi y v) at hh
    have hnonneg := Bounds.HasCurvDerivBound.inner_self_nonneg g (Psi y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Psi y v)
    exact hscale _ _ hh hnonneg
  have hcapture := by
    have hh := DifferentialGeometry.Geometry.Comparison.PartialDiffeomorph.closedBall_subset_image_closedBall_of_metric_lower (L.S.metric 0) g
      Psi L.basepoint hR (show (0 : ℝ) < 2 by norm_num)
      (show A < R / 2 by dsimp only [R]; linarith only [hA]) hK hsource hlower
    simpa only [hbase] using hh
  refine ⟨hsource, hbase, ?_⟩
  intro a s hs hAs
  have hcaptured : ∀ v ∈ Icc 0 s,
      a.point v ∈ Psi.target ∧
      Psi.symm (a.point v) ∈ riemannianClosedBallOf (L.S.metric 0) L.basepoint R ∧
      Psi.symm (a.point v) ∈ Psi.source ∧
      Psi (Psi.symm (a.point v)) = a.point v := by
    intro v hv
    have hvlen : v ∈ Icc 0 a.length := ⟨hv.1, hv.2.trans hs.2⟩
    have hball : a.point v ∈ riemannianClosedBallOf g (x (phi i)) A := by
      change riemannianEDistOf g (x (phi i)) (a.point v) ≤ ENNReal.ofReal A
      dsimp only [g]
      rw [edistOf_rescaledMetric_zero, a.edistOf_start hvlen,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left hv.2 (Real.sqrt_nonneg _)).trans hAs)
    obtain ⟨y, hy, hya⟩ := hcapture hball
    have htarget : a.point v ∈ Psi.target := hya ▸ Psi.map_source' (hsource hy)
    have hinverse : Psi.symm (a.point v) = y := by
      rw [← hya]
      exact Psi.left_inv' (hsource hy)
    exact ⟨htarget, hinverse.symm ▸ hy, Psi.map_target' htarget, Psi.right_inv' htarget⟩
  have hcont :=
    Psi.symm.contMDiffOn_toFun.continuousOn.comp
      ((Topology.ThreeManifold.MinimizingArm.continuousOn_point a).mono (Icc_subset_Icc le_rfl hs.2))
      (fun v hv => (hcaptured v hv).1)
  have hp : L.basepoint ∈ Psi.source := hsource (by
    change riemannianEDistOf (L.S.metric 0) L.basepoint L.basepoint ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le)
  have hzero : Psi.symm (a.point 0) = L.basepoint :=
    (congrArg Psi.symm (a.start.trans hbase.symm)).trans (Psi.left_inv' hp)
  exact ⟨hcont, hzero, hcaptured⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
