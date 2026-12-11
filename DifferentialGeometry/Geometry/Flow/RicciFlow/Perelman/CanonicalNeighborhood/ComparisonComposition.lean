module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Norm
public import DifferentialGeometry.Geometry.Metric.Convergence.MetricComparisonTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessNormalizedTimeJets
public import DifferentialGeometry.Geometry.Neck.Spatial
public import DifferentialGeometry.Geometry.Neck.SpatialTransport
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonComposition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u

section TensorAlgebra

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

end TensorAlgebra

section Composition

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance comparisonCompositionMidC1 : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 P :=
  IsManifold.of_le (n := ∞) (by decide)

def _root_.DifferentialGeometry.Geometry.Metric.MetricTransportedErrorTower.ofPullbackCross {k : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {F : P → M} {V : Set P} {times : Set ℝ}
    {order' : ℕ} {eps : ℝ} (c : MetricComparisonOn k g F V times order' eps)
    (h : ℝ → SmoothRiemannianMetric J N) (Phi : N ≃ₘ⟮J, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P)
    {U : Set N} {order : ℕ} {K : ℝ}
    (hV : ∀ y ∈ U, Phi y ∈ V) (hK : 0 ≤ K) (horder : order ≤ order')
    (hdiff : ∀ b s, s ∈ times → UniqueDiffWithinAt ℝ times s → ∀ y ∈ U,
      ∀ v : Fin 2 → TangentSpace J y,
        DifferentiableWithinAt ℝ
          (fun a => c.jet b a (Phi y) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi y (v q))) times s)
    (hback : ∀ a b, a + 2 * b ≤ order → ∀ s ∈ times, ∀ y ∈ U,
      tensor02CovDerivNormWith a (Geometry.Metric.Convergence.pullbackTensor02FieldCross Phi (c.jet b s))
          (h s) (h s) y ≤
        K * tensor02CovDerivNormWith a (Geometry.Metric.Convergence.pullbackTensor02FieldCross Phi (c.jet b s))
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi) y) :
    DifferentialGeometry.Geometry.Metric.MetricTransportedErrorTower c h Phi U times order K where
  tower b s := Geometry.Metric.Convergence.pullbackTensor02FieldCross Phi (c.jet b s)
  zero_eq s y _ v := Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply Phi (c.jet 0 s) y v
  succ_eq := by
    intro b s hs y hy v
    have hfun : (fun a => Geometry.Metric.Convergence.pullbackTensor02FieldCross Phi (c.jet b a) y v)
        = fun a => c.jet b a (Phi y) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi y (v q)) := by
      funext a
      exact Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply Phi (c.jet b a) y v
    rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply Phi (c.jet (b + 1) s) y v, hfun]
    exact c.jet_succ b s hs (Phi y) (hV y hy) _
  differentiableWithinAt := by
    intro b s hs hu y hy v
    have hfun : (fun a => Geometry.Metric.Convergence.pullbackTensor02FieldCross Phi (c.jet b a) y v)
        = fun a => c.jet b a (Phi y) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi y (v q)) := by
      funext a
      exact Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply Phi (c.jet b a) y v
    rw [hfun]
    exact hdiff b s hs hu y hy v
  close := by
    intro a b hab s hs y hy
    refine le_trans (hback a b hab s hs y hy) ?_
    rw [Geometry.Metric.Convergence.tensor02CovDerivNormWith_pullbackTensor02FieldCross (k s) (k s) Phi (c.jet b s) a y]
    exact mul_le_mul_of_nonneg_left
      (c.close a b (hab.trans horder) s hs (Phi y) (hV y hy)) hK

end Composition

section NeckTransport

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]

def StrongNeck.transport {Dm : Analysis.TimeInterval.RealTimeInterval} {Sm : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)}
    {p : P} {D : Analysis.TimeInterval.RealTimeInterval} {S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {x : M} {t : ℝ}
    {alpha eps K : ℝ} {V : Set P} {times' : Set ℝ} {order' : ℕ}
    (nk : StrongNeck Sm Dm alpha p 0) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (cmp : MetricComparisonOn (rescaledMetric Sm 0 (Sm.scalar 0 p) nk.Q_pos)
      (rescaledMetric S t (S.scalar t x) hQ) Fmap V times' order' eps)
    (T : DifferentialGeometry.Geometry.Metric.MetricTransportedErrorTower cmp nk.cylinder.metric nk.map
      (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹) (Set.Icc (-1) 0)
      ⌈(2 * alpha)⁻¹⌉₊ K)
    (hsmall : 2 * alpha < 1 / 11) (hKeps : K * eps ≤ alpha)
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source)
    (htime : Set.Icc (t - (S.scalar t x)⁻¹) t ⊆ D.carrier)
    (hjet : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ (fun a => nk.comparison.jet b a y v)
            (Set.Icc (-1 : ℝ) 0) s) :
    StrongNeck S D (2 * alpha) x t where
  eps_pos := by have := nk.eps_pos; linarith
  eps_small := hsmall
  Q_pos := hQ
  cylinder := nk.cylinder
  map := partialDiffeomorphTransMixed nk.map Fmap
  center := nk.center
  center_eq := by
    change Fmap (nk.map (nk.center, 0)) = x
    rw [nk.center_eq, hbase]
  domain := by
    intro y hy
    refine Set.mem_inter (nk.domain (neck_window_subset_of_le (alpha := alpha) (beta := alpha) nk.eps_pos le_rfl hy)) ?_
    exact hVsource (hcore y hy)
  time_domain := htime
  comparison := by
    have ha : (0 : ℝ) < alpha := nk.eps_pos
    have hsub := neck_window_subset_of_le (alpha := alpha) (beta := alpha) ha le_rfl
    have horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ ⌈alpha⁻¹⌉₊ :=
      Nat.ceil_mono (inv_anti₀ ha (by linarith))
    have hmapdiff : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        MDifferentiableAt Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (nk.map : Cylinder → P) y := fun y hy =>
      nk.map.mdifferentiableAt (by simp) (nk.domain (hsub hy))
    exact MetricComparisonOn.mono
      (MetricComparisonOn.trans
        (MetricComparisonOn.mono nk.comparison hsub horder le_rfl)
        cmp T hcore hmapdiff
        (fun y hy => Fmap.mdifferentiableAt (by simp) (hVsource (hcore y hy))) hjet)
      (subset_refl _) le_rfl (by linarith)

def _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.transport {gm : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P} {p : P}
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x : M} {alpha eps K : ℝ} {V : Set P}
    {times' : Set ℝ} {order' : ℕ}
    (nk : SpatialNeck gm alpha p) (hQ : 0 < metricScalarAt g x)
    (Fmap : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (cmp : MetricComparisonOn
      (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt gm p) nk.Q_pos gm)
      (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt g x) hQ g)
      Fmap V times' order' eps)
    (T : DifferentialGeometry.Geometry.Metric.MetricTransportedErrorTower cmp (fun _ => nk.cylinder.metric 0) nk.map
      (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹) {0} ⌈(2 * alpha)⁻¹⌉₊ K)
    (hsmall : 2 * alpha < 1 / 11) (hKeps : K * eps ≤ alpha)
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source) :
    SpatialNeck g (2 * alpha) x where
  eps_pos := by have := nk.eps_pos; linarith
  eps_small := hsmall
  Q_pos := hQ
  cylinder := nk.cylinder
  map := partialDiffeomorphTransMixed nk.map Fmap
  center := nk.center
  center_eq := by
    change Fmap (nk.map (nk.center, 0)) = x
    rw [nk.center_eq, hbase]
  domain := by
    intro y hy
    refine Set.mem_inter (nk.domain (neck_window_subset_of_le (alpha := alpha) (beta := alpha) nk.eps_pos le_rfl hy)) ?_
    exact hVsource (hcore y hy)
  comparison := by
    have ha : (0 : ℝ) < alpha := nk.eps_pos
    have hsub := neck_window_subset_of_le (alpha := alpha) (beta := alpha) ha le_rfl
    have horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ ⌈alpha⁻¹⌉₊ :=
      Nat.ceil_mono (inv_anti₀ ha (by linarith))
    have hmapdiff : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        MDifferentiableAt Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (nk.map : Cylinder → P) y := fun y hy =>
      nk.map.mdifferentiableAt (by simp) (nk.domain (hsub hy))
    exact MetricComparisonOn.mono
      (MetricComparisonOn.trans
        (MetricComparisonOn.mono nk.comparison hsub horder le_rfl)
        cmp T hcore hmapdiff
        (fun y hy => Fmap.mdifferentiableAt (by simp) (hVsource (hcore y hy)))
        (fun _ _ _ _ _ _ _ => DifferentiableWithinAt.singleton))
      (subset_refl _) le_rfl (by linarith)

end NeckTransport

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
