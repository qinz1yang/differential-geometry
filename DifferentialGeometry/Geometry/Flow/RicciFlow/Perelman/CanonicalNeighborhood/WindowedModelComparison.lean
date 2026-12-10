module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientCanonicalNeighborhood
public import DifferentialGeometry.Analysis.Calculus.Derivative.IntervalInteriorDeriv
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold CapCore.ThreeSpaceModel ∞ N] [IsManifold CapCore.ThreeSpaceModel 1 N] [T2Space N] [SigmaCompactSpace N]

structure _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.SourcePastExtension {eps : ℝ}
    {h : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel N} {ghat : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel M}
    {F : PartialDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel N M ∞}
    {U : Set N} {times : Set ℝ} {order : ℕ}
    (C : MetricComparisonOn h ghat (F : N → M) U times order eps) : Prop where
  pullback_eq_source : ∀ s, ∀ y ∈ F.source, ∀ v : Fin 2 → TangentSpace CapCore.ThreeSpaceModel y,
    C.pullback s y v = (ghat s).inner (F y)
      (mfderiv CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel (F : N → M) y (v 0)) (mfderiv CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel (F : N → M) y (v 1))
  jet_succ_past : ∀ b s, s ≤ 0 → ∀ y : N, ∀ v : Fin 2 → TangentSpace CapCore.ThreeSpaceModel y,
    C.jet (b + 1) s y v = derivWithin (fun a => C.jet b a y v) (Set.Iic 0) s
  jet_succ_future : ∀ b s, 0 < s → ∀ y : N, ∀ v : Fin 2 → TangentSpace CapCore.ThreeSpaceModel y,
    C.jet (b + 1) s y v = derivWithin (fun a => C.jet b a y v) (Set.Iic 0) s

def pastDifferentiableOnWindow {eps : ℝ}
    {h : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel N} {ghat : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel M}
    {p : N} {x : M} {F : PartialDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel N M ∞}
    (C : ModelComparison (I := CapCore.ThreeSpaceModel) eps h ghat p x F) : Prop :=
  ∀ (b : ℕ) (y : N),
    y ∈ riemannianClosedBallOf (I := CapCore.ThreeSpaceModel) (h 0) p (modelRadius eps) →
      ∀ v : Fin 2 → TangentSpace CapCore.ThreeSpaceModel y,
      DifferentiableWithinAt ℝ (fun a => C.jet b a y v) (Set.Iic 0) (-(modelDepth eps))

def toMetricComparisonOn {eps : ℝ}
    {h : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel N} {ghat : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel M}
    {p : N} {x : M} {F : PartialDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel N M ∞}
    (C : ModelComparison (I := CapCore.ThreeSpaceModel) eps h ghat p x F) (heps : 0 < eps)
    (hext : CanonicalNeighborhood.pastDifferentiableOnWindow C) :
    MetricComparisonOn h ghat (F : N → M)
      (riemannianClosedBallOf (I := CapCore.ThreeSpaceModel) (h 0) p (modelRadius eps))
      (Set.Icc (-(modelDepth eps)) 0) (modelOrder eps) eps where
  pullback := C.pullback
  pullback_eq := fun s y hy v =>
    C.pullback_apply s y
      (C.buffered_ball_subset
        (riemannianClosedBallOf_mono (I := CapCore.ThreeSpaceModel) (h 0) p (by linarith) hy)) v
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ := fun b s hs y hy v =>
    (C.jet_succ b s y v).trans
      (Analysis.derivWithin_Icc_eq_derivWithin_Iic (inv_pos_of_pos heps)
        (fun a => C.jet b a y v) hs (fun hsd => hsd.symm ▸ hext b y hy v)).symm
  equivalence := C.metric_equivalence
  close := C.cm_close

def _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.toModelComparison {eps : ℝ}
    {h : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel N} {ghat : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel M}
    {p : N} {x : M} {F : PartialDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel N M ∞}
    (C : MetricComparisonOn h ghat (F : N → M)
      (riemannianClosedBallOf (I := CapCore.ThreeSpaceModel) (h 0) p (modelRadius eps))
      (Set.Icc (-(modelDepth eps)) 0) (modelOrder eps) eps)
    (hext : MetricComparisonOn.SourcePastExtension C)
    (hball : riemannianClosedBallOf (I := CapCore.ThreeSpaceModel) (h 0) p (modelRadius eps + 1) ⊆ F.source)
    (hbase : F p = x)
    (hcap : riemannianBallOf (I := CapCore.ThreeSpaceModel) (ghat 0) x (modelRadius eps - 1) ⊆ F '' F.source) :
    ModelComparison (I := CapCore.ThreeSpaceModel) eps h ghat p x F :=
  { buffered_ball_subset := hball
    base_map := hbase
    pullback := C.pullback
    pullback_apply := hext.pullback_eq_source
    jet := C.jet
    jet_zero := C.jet_zero
    jet_succ := fun b s y v => by
      by_cases hs : s ≤ 0
      · exact hext.jet_succ_past b s hs y v
      · exact hext.jet_succ_future b s (not_le.mp hs) y v
    metric_equivalence := C.equivalence
    cm_close := C.close
    source_capture := hcap }

omit [T2Space M] [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.toModelComparison_pullback {eps : ℝ}
    {h : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel N} {ghat : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel M}
    {p : N} {x : M} {F : PartialDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel N M ∞}
    (C : MetricComparisonOn h ghat (F : N → M)
      (riemannianClosedBallOf (I := CapCore.ThreeSpaceModel) (h 0) p (modelRadius eps))
      (Set.Icc (-(modelDepth eps)) 0) (modelOrder eps) eps)
    (hext : MetricComparisonOn.SourcePastExtension C)
    (hball : riemannianClosedBallOf (I := CapCore.ThreeSpaceModel) (h 0) p (modelRadius eps + 1) ⊆ F.source)
    (hbase : F p = x)
    (hcap : riemannianBallOf (I := CapCore.ThreeSpaceModel) (ghat 0) x (modelRadius eps - 1) ⊆ F '' F.source) :
    (MetricComparisonOn.toModelComparison C hext hball hbase hcap).pullback = C.pullback :=
  rfl

omit [T2Space M] [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.toModelComparison_jet {eps : ℝ}
    {h : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel N} {ghat : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel M}
    {p : N} {x : M} {F : PartialDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel N M ∞}
    (C : MetricComparisonOn h ghat (F : N → M)
      (riemannianClosedBallOf (I := CapCore.ThreeSpaceModel) (h 0) p (modelRadius eps))
      (Set.Icc (-(modelDepth eps)) 0) (modelOrder eps) eps)
    (hext : MetricComparisonOn.SourcePastExtension C)
    (hball : riemannianClosedBallOf (I := CapCore.ThreeSpaceModel) (h 0) p (modelRadius eps + 1) ⊆ F.source)
    (hbase : F p = x)
    (hcap : riemannianBallOf (I := CapCore.ThreeSpaceModel) (ghat 0) x (modelRadius eps - 1) ⊆ F '' F.source) :
    (MetricComparisonOn.toModelComparison C hext hball hbase hcap).jet = C.jet :=
  rfl

def modelComparisonRefl (g : ℝ → SmoothRiemannianMetric CapCore.ThreeSpaceModel M) (p : M) {eps : ℝ}
    (heps : 0 < eps) [IsManifold CapCore.ThreeSpaceModel 1 M] :
    ModelComparison (I := CapCore.ThreeSpaceModel) eps g g p p (PartialDiffeomorph.refl (I := CapCore.ThreeSpaceModel) M) := by
  have hfun : (↑(PartialDiffeomorph.refl (I := CapCore.ThreeSpaceModel) M) : M → M) = id := by funext w; rfl
  let C : MetricComparisonOn g g (↑(PartialDiffeomorph.refl (I := CapCore.ThreeSpaceModel) M) : M → M)
      (riemannianClosedBallOf (I := CapCore.ThreeSpaceModel) (g 0) p (modelRadius eps))
      (Set.Icc (-(modelDepth eps)) 0) (modelOrder eps) eps :=
    { pullback := fun s => metricTensorField (I := CapCore.ThreeSpaceModel) (g s)
      pullback_eq := by
        intro s y hy v
        rw [metricTensorField_apply, hfun, mfderiv_id]
        rfl
      jet := fun _ _ => 0
      jet_zero := by intro s y v; simp [metricTensorField_apply, sub_self]
      jet_succ := by intro b s hs y hy v; simp
      equivalence := by
        intro s hs y hy v
        have hnn := Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (g s) y v
        simp only [metricTensorField_apply]
        constructor <;> nlinarith
      close := by
        intro a b hab s hs y hy
        exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02CovDerivNormWith_nonneg heps.le (g s) a y }
  exact MetricComparisonOn.toModelComparison (C := C)
    (hext := { pullback_eq_source := by
                 intro s y hy v
                 rw [metricTensorField_apply, hfun, mfderiv_id]
                 rfl
               jet_succ_past := by intro b s hs y v; simp [C]
               jet_succ_future := by intro b s hs y v; simp [C] })
    (fun y _ => Set.mem_univ y) rfl (fun y _ => ⟨y, Set.mem_univ y, rfl⟩)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood
