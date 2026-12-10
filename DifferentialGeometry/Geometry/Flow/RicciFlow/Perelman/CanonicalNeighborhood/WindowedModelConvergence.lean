module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackgroundJetTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComparisonTimeRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessTimeRegularity
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonComposition
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Order.Field
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.Compactness.Paracompact
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular

public section

section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u v uE uH

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]

theorem WindowedModelWitness.exists_composed_comparison
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
    (hS : IsSolutionOn S D) {delta kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (hreg : ∀ s ∈ Ioo (-modelDepth delta) 0,
      parabolicTime t (S.scalar t x) s ∈ D.regular)
    (L : PointedFlowData.{v, uE, uH} J DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (Phi : PartialDiffeomorph J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M W.model.M ∞)
    (U : TopologicalSpace.Opens L.M) (hU : (U : Set L.M) ⊆ Phi.source)
    (himage : MapsTo Phi U (riemannianClosedBallOf (W.model.S.metric 0)
      W.model.basepoint (modelRadius delta)))
    {A alpha : ℝ} (hA : 0 < A) (hdepth : A < modelDepth delta)
    {order : ℕ} (horder : order ≤ modelOrder delta)
    (halpha : 0 < alpha) (hsmall : alpha ≤ Geometry.Metric.backgroundJetSmallness E order)
    (C : DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric W.model.S.metric Phi U
      (Icc (-A) 0) order alpha)
    {K : Set L.M} (hK : IsCompact K) (hKU : K ⊆ U) :
    Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric
      (rescaledMetric S t (S.scalar t x) W.scalar_pos)
      (fun y => W.embedding (Phi y)) K (Icc (-A) 0) order
      (alpha + Geometry.Metric.backgroundJetConstant E order * ((order : ℝ) + 1) * delta)) := by
  have htimes : Icc (-A) 0 ⊆ Icc (-modelDepth delta) 0 :=
    Icc_subset_Icc (neg_le_neg hdepth.le) le_rfl
  have hderiv (b : ℕ) {s : ℝ} (hs : s ∈ Icc (-A) 0) (y : W.model.M)
      (hy : y ∈ riemannianClosedBallOf (W.model.S.metric 0)
        W.model.basepoint (modelRadius delta)) (v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
      HasDerivWithinAt (fun r => W.comparison.jet b r y v)
        (W.comparison.jet (b + 1) s y v) (Icc (-A) 0) s :=
    (W.hasDerivWithinAt_comparison_jet hS hreg b
      ⟨lt_of_lt_of_le (neg_lt_neg hdepth) hs.1, hs.2⟩ y hy v).mono htimes
  let c : DifferentialGeometry.Geometry.Neck.MetricComparisonOn W.model.S.metric
      (rescaledMetric S t (S.scalar t x) W.scalar_pos) W.embedding
      (riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint (modelRadius delta))
      (Icc (-A) 0) (modelOrder delta) delta := {
    pullback := W.comparison.pullback
    pullback_eq := W.comparison.pullback_eq
    jet := W.comparison.jet
    jet_zero := W.comparison.jet_zero
    jet_succ := fun b s hs y hy v =>
      ((hderiv b hs y hy v).derivWithin (uniqueDiffOn_Icc (neg_neg_of_pos hA) s hs)).symm
    equivalence := fun s hs => W.comparison.equivalence s (htimes hs)
    close := fun a b hab s hs => W.comparison.close a b hab s (htimes hs) }
  have hball : riemannianClosedBallOf (W.model.S.metric 0)
      W.model.basepoint (modelRadius delta) ⊆ W.embedding.source :=
    (riemannianClosedBallOf_mono _ _ (le_add_of_nonneg_right zero_le_one)).trans W.buffered_ball
  exact DifferentialGeometry.Geometry.Neck.MetricComparisonOn.exists_trans_on_compact Phi W.embedding U hU hball himage
    C c horder W.eps_pos.le halpha hsmall (by
      intro b s hs _hu y hy v
      exact (C.jet_contDiffOn_of_solutions L.S L.isSolution W.model.S W.model.isSolution
        (show -A - 1 < -A by linarith) (show -A - 1 < -A by linarith)
        (neg_neg_of_pos hA) (fun _ hr => hr.2) (fun _ hr => hr.2)
        (fun _ hr => hr.2) (fun _ hr => hr.2) b y hy v s hs).differentiableWithinAt
          (by simp)) (by
      intro b s hs z hz v
      obtain ⟨y, hy, rfl⟩ := hz
      exact (hderiv b hs (Phi y) (himage hy) v).differentiableWithinAt) hK hKU

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem WindowedModelWitness.eventually_composed_comparison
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
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ alpha : ℝ, 0 < alpha → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order alpha))
    {K : Set L.M} (hK : IsCompact K) {A : ℝ} (hA : 0 < A)
    (order : ℕ) {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ i in atTop,
      K ⊆ (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i)
        (W (phi i)).embedding).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric
        (rescaledMetric (S (phi i)) (t (phi i)) ((S (phi i)).scalar (t (phi i)) (x (phi i)))
          (W (phi i)).scalar_pos)
        (fun y => (W (phi i)).embedding (F.map i y)) K (Icc (-A) 0) order eta) := by
  let _ : PreconnectedSpace (L.atTime 0).M := ‹PreconnectedSpace L.M›
  let _ : LocallyCompactSpace L.M := ChartedSpace.locallyCompactSpace ThreeSpace L.M
  let _ : RegularSpace L.M := inferInstance
  obtain ⟨U, hUopen, hKU, _hUuniv, hUcompact⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K)
  let U' : TopologicalSpace.Opens L.M := ⟨U, hUopen⟩
  have hupper : ∀ K' : Set L.M, IsCompact K' → ∀ᶠ i in atTop,
      ∀ z ∈ K', ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
        ((W (phi i)).model.S.metric 0).inner (F.map i z)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.map i) z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.map i) z v) ≤
          (2 : ℝ) ^ 2 * (L.S.metric 0).inner z v v := by
    intro K' hK'
    filter_upwards [hcmp K' hK' 1 zero_lt_one 0 1 zero_lt_one] with i hi
    obtain ⟨C⟩ := hi
    intro z hz v
    have hh := (C.equivalence 0 (by norm_num) z hz v).2
    rw [C.pullback_eq 0 z hz (fun _ => v)] at hh
    have hn := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (L.S.metric 0) z v
    exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num) hn)
  obtain ⟨R, hR, himage⟩ := F.exists_eventually_image_compact_subset_ball_of_metric_upper
    hcomplete (by norm_num : (0 : ℝ) < 2) hupper hUcompact
  let alpha := min (eta / 2) (Geometry.Metric.backgroundJetSmallness ThreeSpace order)
  have halpha : 0 < alpha := lt_min (by positivity) (Geometry.Metric.backgroundJetSmallness_pos _ _)
  have halphaeta : alpha ≤ eta / 2 := min_le_left _ _
  have halphasmall : alpha ≤ Geometry.Metric.backgroundJetSmallness ThreeSpace order := min_le_right _ _
  have hd : Tendsto (fun i => delta (phi i)) atTop (𝓝 0) := hdelta.comp hphi
  have hdpos : ∀ᶠ i in atTop, 0 < delta (phi i) := .of_forall fun i => (W (phi i)).eps_pos
  have hdinv : Tendsto (fun i => (delta (phi i))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hd, hdpos⟩)
  have hdrad : Tendsto (fun i => (Real.sqrt (delta (phi i)))⁻¹) atTop atTop := by
    apply tendsto_inv_nhdsGT_zero.comp
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using hd.sqrt, hdpos.mono fun i hi => Real.sqrt_pos.mpr hi⟩
  have herr : ∀ᶠ i in atTop,
      Geometry.Metric.backgroundJetConstant ThreeSpace order * ((order : ℝ) + 1) * delta (phi i) < eta / 2 := by
    have hh := hd.const_mul (Geometry.Metric.backgroundJetConstant ThreeSpace order * ((order : ℝ) + 1))
    have hh' : Tendsto (fun i => Geometry.Metric.backgroundJetConstant ThreeSpace order *
        ((order : ℝ) + 1) * delta (phi i)) atTop (𝓝 0) := by simpa only [mul_zero] using hh
    exact hh'.eventually_lt_const (by positivity : (0 : ℝ) < eta / 2)
  filter_upwards [himage, hdrad.eventually_ge_atTop R, hdinv.eventually_gt_atTop A,
    hdinv.eventually_ge_atTop (order : ℝ), herr,
    hcmp (closure U) hUcompact A hA order alpha halpha] with i hi hrad hdepth horder he hiCmp
  let Phi : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M (W (phi i)).model.M ∞ := F.partialDiffeomorph i
  have hsource : (U' : Set L.M) ⊆ Phi.source :=
    subset_closure.trans hi.1
  have him : MapsTo Phi (U' : Set L.M)
      (riemannianClosedBallOf ((W (phi i)).model.S.metric 0)
        (W (phi i)).model.basepoint (modelRadius (delta (phi i)))) := by
    intro y hy
    exact (riemannianClosedBallOf_mono _ _ hrad) (hi.2 ⟨y, subset_closure hy, rfl⟩)
  have hceil : order ≤ ⌈(delta (phi i))⁻¹⌉₊ := by
    exact_mod_cast horder.trans (Nat.le_ceil ((delta (phi i))⁻¹))
  have horder' : order ≤ modelOrder (delta (phi i)) := hceil.trans (Nat.le_succ _)
  obtain ⟨C⟩ := hiCmp
  obtain ⟨C'⟩ := (W (phi i)).exists_composed_comparison (hS (phi i)) (hreg (phi i)) L
    Phi U' hsource him hA hdepth horder' halpha halphasmall
    (C.mono subset_closure le_rfl le_rfl) hK hKU
  refine ⟨?_, ⟨C'.mono subset_rfl le_rfl (by linarith)⟩⟩
  intro y hy
  refine ⟨hsource (hKU hy), ?_⟩
  exact (W (phi i)).buffered_ball
    ((riemannianClosedBallOf_mono _ _ (le_add_of_nonneg_right zero_le_one)) (him (hKU hy)))

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
