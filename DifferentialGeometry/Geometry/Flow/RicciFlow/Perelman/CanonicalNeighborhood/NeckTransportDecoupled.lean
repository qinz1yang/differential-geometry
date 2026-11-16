module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackgroundJetTransfer
public import DifferentialGeometry.Geometry.Neck.SpatialTransport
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
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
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

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def StrongNeck.mono {D : RealTimeInterval} {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
    {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D} {eps eps' : ℝ} {x : M} {t : ℝ}
    (neck : StrongNeck S eps x t) (heps : eps ≤ eps') (hsmall : eps' < 1 / 11) :
    StrongNeck S eps' x t where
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

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]

def StrongNeck.transport' {Dm : RealTimeInterval} {Sm : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P) Dm}
    {p : P} {t₀ : ℝ} {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D} {x : M}
    {t : ℝ} {alpha beta eps K : ℝ} {V : Set P} {times' : Set ℝ} {order' : ℕ}
    (nk : StrongNeck Sm beta p t₀) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn (rescaledMetric Sm t₀ (Sm.scalar t₀ p) nk.Q_pos)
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
    StrongNeck S (2 * alpha) x t where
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
        MDifferentiableAt Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel (nk.map : Cylinder → P) y := fun y hy =>
      nk.map.mdifferentiableAt (by simp) (nk.domain (hsub hy))
    exact (((nk.comparison).mono hsub horder le_rfl).trans cmp T hcore
      hmapdiff (fun y hy => Fmap.mdifferentiableAt (by simp) (hVsource (hcore y hy)))
      hjet).mono (subset_refl _) le_rfl (by linarith)

def StrongNeck.transportOfComparisons' {Dm : RealTimeInterval}
    {Sm : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P) Dm} {p : P} {D : RealTimeInterval}
    {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D} {x : M} {t : ℝ} {alpha beta eps : ℝ} {V : Set P}
    {order' : ℕ}
    (nk : StrongNeck Sm beta p 0) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn (rescaledMetric Sm 0 (Sm.scalar 0 p) nk.Q_pos)
      (rescaledMetric S t (S.scalar t x) hQ) Fmap V (Set.Icc (-1) 0) order' eps)
    (Phi : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ P) (hPhi : ∀ y, Phi y = nk.map y)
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
            (fun a => cmp.jet b a (Phi y) (fun q => mfderiv Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel Phi y (v q)))
            (Set.Icc (-1 : ℝ) 0) s)
    (hjet : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ (fun a => nk.comparison.jet b a y v)
            (Set.Icc (-1 : ℝ) 0) s) :
    StrongNeck S (2 * alpha) x t := by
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

def _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.transportOfComparisons' {gm : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P} {p : P}
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {x : M} {alpha beta eps : ℝ} {V : Set P} {order' : ℕ}
    (nk : SpatialNeck gm beta p) (hQ : 0 < metricScalarAt g x)
    (Fmap : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt gm p) nk.Q_pos gm)
      (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt g x) hQ g) Fmap V {0} order' eps)
    (Phi : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ P) (hPhi : ∀ y, Phi y = nk.map y)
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

def StrongNeck.transportOfComparisonsOfTolerances {Dm : RealTimeInterval}
    {Sm : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P) Dm} {p : P} {D : RealTimeInterval}
    {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D} {x : M} {t : ℝ} {alpha eps : ℝ} {V : Set P}
    {order' : ℕ}
    (nk : StrongNeck Sm (neckModelTolerance alpha) p 0) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn (rescaledMetric Sm 0 (Sm.scalar 0 p) nk.Q_pos)
      (rescaledMetric S t (S.scalar t x) hQ) Fmap V (Set.Icc (-1) 0) order' eps)
    (Phi : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ P) (hPhi : ∀ y, Phi y = nk.map y)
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
            (fun a => cmp.jet b a (Phi y) (fun q => mfderiv Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel Phi y (v q)))
            (Set.Icc (-1 : ℝ) 0) s)
    (hjet : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ (fun a => nk.comparison.jet b a y v)
            (Set.Icc (-1 : ℝ) 0) s) :
    StrongNeck S (2 * alpha) x t :=
  StrongNeck.transportOfComparisons' nk hQ Fmap cmp Phi hPhi hsmall heps
    (neckModelTolerance_pos ha) (neckModelTolerance_le alpha)
    (neckModelTolerance_le_smallness alpha)
    (backgroundJetConstant_mul_le_of_le_neckSourceTolerance ha heps') horder hbase hcore hVsource
    htime hdiff hjet

def _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.transportOfComparisonsOfTolerances {gm : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P} {p : P}
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {x : M} {alpha eps : ℝ} {V : Set P} {order' : ℕ}
    (nk : SpatialNeck gm (neckModelTolerance alpha) p) (hQ : 0 < metricScalarAt g x)
    (Fmap : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt gm p) nk.Q_pos gm)
      (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt g x) hQ g) Fmap V {0} order' eps)
    (Phi : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ P) (hPhi : ∀ y, Phi y = nk.map y)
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
