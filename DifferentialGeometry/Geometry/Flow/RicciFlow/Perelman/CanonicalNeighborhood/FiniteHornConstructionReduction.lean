module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComparisonComposition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDefs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W]
  [SigmaCompactSpace W]

omit [SigmaCompactSpace W] in
theorem FiniteHorn.exists_finiteHorn_neck_precision_eq_of_le {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    (H : FiniteHorn g) {alpha : ℝ} (halpha : 0 < alpha) (hsmall : alpha < 1 / 11)
    (hle : H.neckPrecision ≤ alpha) :
    ∃ H' : FiniteHorn g, H'.neckPrecision = alpha ∧ H'.collarDepth = H.collarDepth := by
  have horder : Nat.ceil alpha⁻¹ ≤ Nat.ceil H.neckPrecision⁻¹ :=
    Nat.ceil_le_ceil (inv_anti₀ H.neck_precision_pos hle)
  refine ⟨{ H with
    neckPrecision := alpha
    neck_precision_pos := halpha
    neck_precision_small := hsmall
    cylindrical_tail := ?_ }, rfl, rfl⟩
  obtain ⟨i, hi⟩ := H.cylindrical_tail
  refine ⟨i, fun x hx => ?_⟩
  obtain ⟨cyl, F, p, hcenter, hcross, hsource, hQ, hcmp⟩ := hi x hx
  obtain ⟨cmp⟩ := hcmp
  exact ⟨cyl, F, p, hcenter, hcross, hsource, hQ,
    ⟨Metric.Comparison.MetricComparisonOn.mono cmp (subset_refl _) horder hle⟩⟩

omit [SigmaCompactSpace W] in
theorem exists_finiteHorn_neck_precision_eq_iff_le {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} {alpha : ℝ}
    (halpha : 0 < alpha) (hsmall : alpha < 1 / 11) :
    (∃ H : FiniteHorn g, H.neckPrecision = alpha) ↔
      ∃ H : FiniteHorn g, H.neckPrecision ≤ alpha :=
  ⟨fun ⟨H, hH⟩ => ⟨H, hH.le⟩,
    fun ⟨H, hH⟩ => (FiniteHorn.exists_finiteHorn_neck_precision_eq_of_le H halpha hsmall hH).imp
      fun _ h => h.1⟩

omit [SigmaCompactSpace W] in
theorem FiniteHorn.exists_finiteHorn_collar_depth_eq_of_le {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    (H : FiniteHorn g) {collar : ℝ} (hcollar : 0 < collar) (hle : collar ≤ H.collarDepth) :
    ∃ H' : FiniteHorn g, H'.collarDepth = collar ∧ H'.neckPrecision = H.neckPrecision := by
  have hsource : (Set.univ : Set (Sphere 2)) ×ˢ Set.Icc (-collar) collar ⊆
      (Set.univ : Set (Sphere 2)) ×ˢ Set.Icc (-H.collarDepth) H.collarDepth := by
    rintro ⟨a, b⟩ ⟨-, hb⟩
    exact ⟨trivial, Set.Icc_subset_Icc (by linarith) hle hb⟩
  refine ⟨{ H with
    collarDepth := collar
    collar_depth_pos := hcollar
    cylindrical_tail := ?_ }, rfl, rfl⟩
  obtain ⟨i, hi⟩ := H.cylindrical_tail
  refine ⟨i, fun x hx => ?_⟩
  obtain ⟨cyl, F, p, hcenter, hcross, hsource', hQ, hcmp⟩ := hi x hx
  obtain ⟨cmp⟩ := hcmp
  exact ⟨cyl, F, p, hcenter, hcross, Set.Subset.trans hsource hsource', hQ,
    ⟨Metric.Comparison.MetricComparisonOn.mono cmp hsource le_rfl le_rfl⟩⟩

omit [SigmaCompactSpace W] in
theorem exists_finiteHorn_collar_depth_eq_iff_le {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} {collar : ℝ}
    (hcollar : 0 < collar) :
    (∃ H : FiniteHorn g, H.collarDepth = collar) ↔
      ∃ H : FiniteHorn g, collar ≤ H.collarDepth :=
  ⟨fun ⟨H, hH⟩ => ⟨H, hH.symm.le⟩,
    fun ⟨H, hH⟩ => (FiniteHorn.exists_finiteHorn_collar_depth_eq_of_le H hcollar hH).imp fun _ h => h.1⟩

end DifferentialGeometry.Geometry.Neck
