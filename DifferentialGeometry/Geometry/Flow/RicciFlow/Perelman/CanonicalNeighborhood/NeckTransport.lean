module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackgroundJetTransfer
public import DifferentialGeometry.Geometry.Neck.SpatialTransport
public import DifferentialGeometry.Geometry.Metric.Convergence.MetricComparisonTower
public import DifferentialGeometry.Geometry.Metric.Convergence.MetricComparisonTowerNonempty
public import DifferentialGeometry.Geometry.Metric.Convergence.PartialPullbackComparison
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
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
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

section NeckTransportDecoupled


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

def StrongNeck.mono {D : Analysis.TimeInterval.RealTimeInterval} {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps eps' : ℝ} {x : M} {t : ℝ}
    (neck : StrongNeck S D eps x t) (heps : eps ≤ eps') (hsmall : eps' < 1 / 11) :
    StrongNeck S D eps' x t where
  eps_pos := lt_of_lt_of_le neck.eps_pos heps
  eps_small := hsmall
  Q_pos := neck.Q_pos
  cylinder := neck.cylinder
  map := neck.map
  center := neck.center
  center_eq := neck.center_eq
  domain := by
    have hle : eps'⁻¹ ≤ eps⁻¹ := inv_anti₀ neck.eps_pos heps
    exact fun y hy => neck.domain (Set.prod_mono (subset_refl _)
      (Set.Ioo_subset_Ioo (neg_le_neg hle) hle) hy)
  time_domain := neck.time_domain
  comparison := by
    have hle : eps'⁻¹ ≤ eps⁻¹ := inv_anti₀ neck.eps_pos heps
    exact (neck.comparison).mono (Set.prod_mono (subset_refl _)
      (Set.Ioo_subset_Ioo (neg_le_neg hle) hle)) (Nat.ceil_mono hle) heps

section NeckTransport

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]

def StrongNeck.transport' {Dm : Analysis.TimeInterval.RealTimeInterval} {Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)}
    {p : P} {t₀ : ℝ} {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {x : M}
    {t : ℝ} {alpha beta eps K : ℝ} {V : Set P} {times' : Set ℝ} {order' : ℕ}
    (nk : StrongNeck Sm Dm beta p t₀) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (cmp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (rescaledMetric Sm t₀ (Sm.scalar t₀ p) nk.Q_pos)
      (rescaledMetric S t (S.scalar t x) hQ) Fmap V times' order' eps)
    (T : Geometry.Metric.MetricTransportedErrorTower cmp nk.cylinder.metric nk.map
      (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹) (Set.Icc (-1) 0)
      ⌈(2 * alpha)⁻¹⌉₊ K)
    (hsmall : 2 * alpha < 1 / 11) (hbeta_le : beta ≤ alpha) (hKeps : K * eps ≤ alpha)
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
  map := Geometry.Metric.partialDiffeomorphTransMixed nk.map Fmap
  center := nk.center
  center_eq := by
    change Fmap (nk.map (nk.center, 0)) = x
    rw [nk.center_eq, hbase]
  domain := by
    intro y hy
    refine Set.mem_inter (nk.domain (neck_window_subset_of_le nk.eps_pos hbeta_le hy)) ?_
    exact hVsource (hcore y hy)
  time_domain := htime
  comparison := by
    have hb : (0 : ℝ) < beta := nk.eps_pos
    have hsub := neck_window_subset_of_le (alpha := alpha) hb hbeta_le
    have horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ ⌈beta⁻¹⌉₊ :=
      Nat.ceil_mono (inv_anti₀ hb (by linarith))
    have hmapdiff : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        MDifferentiableAt Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (nk.map : Cylinder → P) y := fun y hy =>
      nk.map.mdifferentiableAt (by simp) (nk.domain (hsub hy))
    exact (((nk.comparison).mono hsub horder le_rfl).trans cmp T hcore
      hmapdiff (fun y hy => Fmap.mdifferentiableAt (by simp) (hVsource (hcore y hy)))
      hjet).mono (subset_refl _) le_rfl (by linarith)

def StrongNeck.transportOfComparisons' {Dm : Analysis.TimeInterval.RealTimeInterval}
    {Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)} {p : P} {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {x : M} {t : ℝ} {alpha beta eps : ℝ} {V : Set P}
    {order' : ℕ}
    (nk : StrongNeck Sm Dm beta p 0) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (cmp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (rescaledMetric Sm 0 (Sm.scalar 0 p) nk.Q_pos)
      (rescaledMetric S t (S.scalar t x) hQ) Fmap V (Set.Icc (-1) 0) order' eps)
    (Phi : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P) (hPhi : ∀ y, Phi y = nk.map y)
    (hsmall : 2 * alpha < 1 / 11) (heps : 0 ≤ eps)
    (hbeta_pos : 0 < beta) (hbeta_le : beta ≤ alpha)
    (hbeta_small : beta ≤
      Geometry.Metric.backgroundJetSmallness (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊)
    (hKeps : Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
      ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) * eps ≤ alpha)
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ order')
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source)
    (htime : Set.Icc (t - (S.scalar t x)⁻¹) t ⊆ D.carrier)
    (hdiff : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ
            (fun a => cmp.jet b a (Phi y) (fun q => mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi y (v q)))
            (Set.Icc (-1 : ℝ) 0) s)
    (hjet : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ (fun a => nk.comparison.jet b a y v)
            (Set.Icc (-1 : ℝ) 0) s) :
    StrongNeck S D (2 * alpha) x t := by
  have hsub := neck_window_subset_of_le (alpha := alpha) hbeta_pos hbeta_le
  have horder2 : ⌈(2 * alpha)⁻¹⌉₊ ≤ ⌈beta⁻¹⌉₊ :=
    Nat.ceil_mono (inv_anti₀ hbeta_pos (by linarith))
  have hUopen : IsOpen (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹ : Set Cylinder) :=
    isOpen_univ.prod isOpen_Ioo
  have hV : ∀ y ∈ (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹ : Set Cylinder),
      Phi y ∈ V := by
    intro y hy
    rw [hPhi y]
    exact hcore y hy
  exact StrongNeck.transport' nk hQ Fmap cmp
    (Geometry.Metric.MetricTransportedErrorTower.ofPullbackCrossOfClose cmp nk.cylinder.metric Phi
      (nk.map : Cylinder → P) (fun y => (hPhi y).symm)
      ((nk.comparison).mono hsub horder2 le_rfl) hUopen hV
      horder heps hbeta_pos hbeta_small hdiff)
    hsmall hbeta_le hKeps hbase hcore hVsource htime hjet

def _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.transportOfComparisons' {gm : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P} {p : P}
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x : M} {alpha beta eps : ℝ} {V : Set P} {order' : ℕ}
    (nk : SpatialNeck gm beta p) (hQ : 0 < metricScalarAt g x)
    (Fmap : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (cmp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt gm p) nk.Q_pos gm)
      (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt g x) hQ g) Fmap V {0} order' eps)
    (Phi : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P) (hPhi : ∀ y, Phi y = nk.map y)
    (hsmall : 2 * alpha < 1 / 11) (heps : 0 ≤ eps)
    (hbeta_pos : 0 < beta) (hbeta_le : beta ≤ alpha)
    (hbeta_small : beta ≤
      Geometry.Metric.backgroundJetSmallness (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊)
    (hKeps : Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
      ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) * eps ≤ alpha)
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ order')
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source) :
    SpatialNeck g (2 * alpha) x := by
  have hsub := neck_window_subset_of_le (alpha := alpha) hbeta_pos hbeta_le
  have horder2 : ⌈(2 * alpha)⁻¹⌉₊ ≤ ⌈beta⁻¹⌉₊ :=
    Nat.ceil_mono (inv_anti₀ hbeta_pos (by linarith))
  have hUopen : IsOpen (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹ : Set Cylinder) :=
    isOpen_univ.prod isOpen_Ioo
  have hV : ∀ y ∈ (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹ : Set Cylinder),
      Phi y ∈ V := by
    intro y hy
    rw [hPhi y]
    exact hcore y hy
  exact SpatialNeck.transport' nk hQ Fmap cmp
    (Geometry.Metric.MetricTransportedErrorTower.ofPullbackCrossOfClose cmp (fun _ => nk.cylinder.metric 0) Phi
      (nk.map : Cylinder → P) (fun y => (hPhi y).symm)
      ((nk.comparison).mono hsub horder2 le_rfl) hUopen hV
      horder heps hbeta_pos hbeta_small
      (fun _ _ _ _ _ _ _ => DifferentiableWithinAt.singleton))
    hsmall hbeta_le hKeps hbase hcore hVsource

def StrongNeck.transportOfComparisonsOfTolerances {Dm : Analysis.TimeInterval.RealTimeInterval}
    {Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)} {p : P} {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {x : M} {t : ℝ} {alpha eps : ℝ} {V : Set P}
    {order' : ℕ}
    (nk : StrongNeck Sm Dm (neckModelTolerance alpha) p 0) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (cmp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (rescaledMetric Sm 0 (Sm.scalar 0 p) nk.Q_pos)
      (rescaledMetric S t (S.scalar t x) hQ) Fmap V (Set.Icc (-1) 0) order' eps)
    (Phi : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P) (hPhi : ∀ y, Phi y = nk.map y)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : 0 ≤ eps) (heps' : eps ≤ neckSourceTolerance alpha)
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ order')
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source)
    (htime : Set.Icc (t - (S.scalar t x)⁻¹) t ⊆ D.carrier)
    (hdiff : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ
            (fun a => cmp.jet b a (Phi y) (fun q => mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi y (v q)))
            (Set.Icc (-1 : ℝ) 0) s)
    (hjet : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ (fun a => nk.comparison.jet b a y v)
            (Set.Icc (-1 : ℝ) 0) s) :
    StrongNeck S D (2 * alpha) x t :=
  StrongNeck.transportOfComparisons' nk hQ Fmap cmp Phi hPhi hsmall heps
    (neckModelTolerance_pos ha) (neckModelTolerance_le alpha)
    (neckModelTolerance_le_smallness alpha)
    (backgroundJetConstant_mul_le_of_le_neckSourceTolerance ha heps') horder hbase hcore hVsource
    htime hdiff hjet

def _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.transportOfComparisonsOfTolerances {gm : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P} {p : P}
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x : M} {alpha eps : ℝ} {V : Set P} {order' : ℕ}
    (nk : SpatialNeck gm (neckModelTolerance alpha) p) (hQ : 0 < metricScalarAt g x)
    (Fmap : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (cmp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt gm p) nk.Q_pos gm)
      (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt g x) hQ g) Fmap V {0} order' eps)
    (Phi : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P) (hPhi : ∀ y, Phi y = nk.map y)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : 0 ≤ eps) (heps' : eps ≤ neckSourceTolerance alpha)
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ order')
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source) :
    SpatialNeck g (2 * alpha) x :=
  SpatialNeck.transportOfComparisons' nk hQ Fmap cmp Phi hPhi hsmall heps
    (neckModelTolerance_pos ha) (neckModelTolerance_le alpha)
    (neckModelTolerance_le_smallness alpha)
    (backgroundJetConstant_mul_le_of_le_neckSourceTolerance ha heps') horder hbase hcore hVsource

end NeckTransport

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end NeckTransportDecoupled

section LocalNeckTransport


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u



variable {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private def StrongNeck.ofComparison
    {Dm : Analysis.TimeInterval.RealTimeInterval} {Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)}
    {p : P} {t₀ : ℝ} {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
    {x : M} {t alpha beta : ℝ} {V : Set P}
    (nk : StrongNeck Sm Dm beta p t₀) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (comp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn nk.cylinder.metric
      (rescaledMetric S t (S.scalar t x) hQ)
      (fun y => Fmap (nk.map y))
      (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹)
      (Set.Icc (-1) 0) ⌈(2 * alpha)⁻¹⌉₊ (2 * alpha))
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11) (hbeta_le : beta ≤ alpha)
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source)
    (htime : Set.Icc (t - (S.scalar t x)⁻¹) t ⊆ D.carrier) :
    StrongNeck S D (2 * alpha) x t where
  eps_pos := by positivity
  eps_small := hsmall
  Q_pos := hQ
  cylinder := nk.cylinder
  map := Geometry.Metric.partialDiffeomorphTransMixed nk.map Fmap
  center := nk.center
  center_eq := by
    change Fmap (nk.map (nk.center, 0)) = x
    rw [nk.center_eq, hbase]
  domain := by
    intro y hy
    exact ⟨nk.domain (neck_window_subset_of_le nk.eps_pos hbeta_le hy),
      hVsource (hcore y hy)⟩
  time_domain := htime
  comparison := comp

omit [T2Space M] [SigmaCompactSpace M] [SigmaCompactSpace P] in
theorem StrongNeck.exists_transport_of_local_comparisons
    {Dm : Analysis.TimeInterval.RealTimeInterval} {Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)}
    {p : P} {t₀ : ℝ} {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
    {x : M} {t alpha eps : ℝ} {V : Set P} {order' : ℕ}
    (nk : StrongNeck Sm Dm (neckModelTolerance alpha) p t₀) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (cmp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (rescaledMetric Sm t₀ (Sm.scalar t₀ p) nk.Q_pos)
      (rescaledMetric S t (S.scalar t x) hQ) Fmap V (Set.Icc (-1) 0) order' eps)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : 0 ≤ eps) (heps' : eps ≤ neckSourceTolerance alpha)
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ order')
    (hbase : Fmap p = x)
    (houter : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-alpha⁻¹) alpha⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source)
    (htime : Set.Icc (t - (S.scalar t x)⁻¹) t ⊆ D.carrier)
    (hdiff : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 →
      ∀ z ∈ nk.map '' (Set.univ ×ˢ Set.Ioo (-alpha⁻¹) alpha⁻¹),
      ∀ v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
        DifferentiableWithinAt ℝ (fun a => cmp.jet b a z v) (Set.Icc (-1 : ℝ) 0) s)
    (hjet : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ (fun a => nk.comparison.jet b a y v)
            (Set.Icc (-1 : ℝ) 0) s) :
    ∃ nk' : StrongNeck S D (2 * alpha) x t,
      nk'.map = Geometry.Metric.partialDiffeomorphTransMixed nk.map Fmap := by
  let U : TopologicalSpace.Opens Cylinder :=
    ⟨Set.univ ×ˢ Set.Ioo (-alpha⁻¹) alpha⁻¹, isOpen_univ.prod isOpen_Ioo⟩
  let W : TopologicalSpace.Opens Cylinder :=
    ⟨Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, isOpen_univ.prod isOpen_Ioo⟩
  let K : Set Cylinder := Set.univ ×ˢ Set.Icc (-(2 * alpha)⁻¹) (2 * alpha)⁻¹
  have hrad : (2 * alpha)⁻¹ < alpha⁻¹ := inv_strictAnti₀ ha (by linarith)
  have hne : -(2 * alpha)⁻¹ ≠ (2 * alpha)⁻¹ := by
    have hpos2 : (0 : ℝ) < (2 * alpha)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hWK : IsCompact (closure (W : Set Cylinder)) := by
    have hclosure : closure (W : Set Cylinder) = K := by
      change closure (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹) =
        Set.univ ×ˢ Set.Icc (-(2 * alpha)⁻¹) (2 * alpha)⁻¹
      rw [closure_prod_eq, closure_univ, closure_Ioo hne]
    rw [hclosure]
    exact isCompact_univ.prod isCompact_Icc
  have hWKU : closure (W : Set Cylinder) ⊆ U := by
    have hclosure : closure (W : Set Cylinder) = K := by
      change closure (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹) =
        Set.univ ×ˢ Set.Icc (-(2 * alpha)⁻¹) (2 * alpha)⁻¹
      rw [closure_prod_eq, closure_univ, closure_Ioo hne]
    rw [hclosure]
    intro y hy
    exact ⟨hy.1, lt_of_lt_of_le (neg_lt_neg hrad) hy.2.1, lt_of_le_of_lt hy.2.2 hrad⟩
  have hWU : (W : Set Cylinder) ⊆ U := by
    intro y hy
    exact ⟨hy.1, lt_trans (neg_lt_neg hrad) hy.2.1, lt_trans hy.2.2 hrad⟩
  have hU : (U : Set Cylinder) ⊆ nk.map.source := by
    apply Set.Subset.trans ?_ nk.domain
    have hr := inv_anti₀ (neckModelTolerance_pos ha) (neckModelTolerance_le alpha)
    exact Set.prod_mono (subset_refl _) (Set.Ioo_subset_Ioo (neg_le_neg hr) hr)
  have hsub : (W : Set Cylinder) ⊆
      Set.univ ×ˢ Set.Ioo (-(neckModelTolerance alpha)⁻¹) (neckModelTolerance alpha)⁻¹ :=
    neck_window_subset_of_le (neckModelTolerance_pos ha) (neckModelTolerance_le alpha)
  have hord : ⌈(2 * alpha)⁻¹⌉₊ ≤ ⌈(neckModelTolerance alpha)⁻¹⌉₊ :=
    Nat.ceil_mono (inv_anti₀ (neckModelTolerance_pos ha)
      ((neckModelTolerance_le alpha).trans (by linarith)))
  let C : DifferentialGeometry.Geometry.Neck.MetricComparisonOn nk.cylinder.metric
      (rescaledMetric Sm t₀ (Sm.scalar t₀ p) nk.Q_pos) nk.map
      (W : Set Cylinder) (Set.Icc (-1) 0) ⌈(2 * alpha)⁻¹⌉₊ (neckModelTolerance alpha) :=
    (nk.comparison).mono hsub hord le_rfl
  have hsmall' : neckModelTolerance alpha ≤
      DifferentialGeometry.Geometry.Metric.backgroundJetSmallness
        (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ := by
    exact neckModelTolerance_le_smallness alpha
  have hC : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ (W : Set Cylinder), ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
        DifferentiableWithinAt ℝ (fun a => C.jet b a y v) (Set.Icc (-1 : ℝ) 0) s := by
    intro b s hs hu y hy v
    dsimp only [C, DifferentialGeometry.Geometry.Neck.MetricComparisonOn.mono]
    exact hjet b s hs hu y hy v
  have hC' : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 →
      ∀ z ∈ nk.map '' (U : Set Cylinder), ∀ v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
        DifferentiableWithinAt ℝ (fun a => cmp.jet b a z v) (Set.Icc (-1 : ℝ) 0) s := by
    intro b s hs z hz v
    exact hdiff b s hs z hz v
  obtain ⟨comp⟩ := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.exists_trans_on_open
    (Phi := nk.map) (F := Fmap) (U := U) (W := W)
    hU hWU (fun y hy => houter y hy) hVsource C cmp horder heps
    (neckModelTolerance_pos ha) hsmall' hC hC' hWK hWKU
  have hdelta : neckModelTolerance alpha +
      DifferentialGeometry.Geometry.Metric.backgroundJetConstant
        (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
        ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) * eps ≤ 2 * alpha := by
    have hbeta : neckModelTolerance alpha ≤ alpha := neckModelTolerance_le alpha
    have hconst : DifferentialGeometry.Geometry.Metric.backgroundJetConstant
        (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
        ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) * eps ≤ alpha := by
      exact backgroundJetConstant_mul_le_of_le_neckSourceTolerance ha heps'
    linarith
  have comp' : DifferentialGeometry.Geometry.Neck.MetricComparisonOn nk.cylinder.metric
      (rescaledMetric S t (S.scalar t x) hQ) (fun y => Fmap (nk.map y))
      (W : Set Cylinder) (Set.Icc (-1) 0) ⌈(2 * alpha)⁻¹⌉₊ (2 * alpha) :=
    comp.mono le_rfl le_rfl hdelta
  exact ⟨StrongNeck.ofComparison nk hQ Fmap comp' ha hsmall
    (neckModelTolerance_le alpha) hbase (fun y hy => houter y (hWU hy)) hVsource htime, rfl⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end LocalNeckTransport
