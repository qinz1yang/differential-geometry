module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseGeometry
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Data.ZMod.Basic
public import DifferentialGeometry.Topology.SphereSeparation.TwoSidedSeparation
public import DifferentialGeometry.Topology.ThreeManifold.LocalSeparation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.SphereSeparation (TwoSidedSeparation)
open DifferentialGeometry.Topology.ThreeManifold
  (collar_bands_opposite_sides not_mem_connectedComponentIn_of_odd_card_crossings)

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Manifold.ThreeSpaceModel ∞ M]

def TransversePath.negativeBand {p z : M} {sphere : Set M}
    (c : TransversePath p z sphere) : Set M :=
  c.collar '' (univ ×ˢ Ioo (-1 : ℝ) 0)

def TransversePath.positiveBand {p z : M} {sphere : Set M}
    (c : TransversePath p z sphere) : Set M :=
  c.collar '' (univ ×ˢ Ioo (0 : ℝ) 1)

omit [IsManifold Manifold.ThreeSpaceModel ∞ M] in
theorem TransversePath.strip_subset_source {p z : M} {sphere : Set M}
    (c : TransversePath p z sphere) :
    univ ×ˢ Ioo (-1 : ℝ) 1 ⊆ c.collar.source :=
  (Set.prod_mono (subset_refl _) Ioo_subset_Icc_self).trans c.collar_domain

omit [IsManifold Manifold.ThreeSpaceModel ∞ M] in
theorem TransversePath.bands_opposite_sides {p z : M} {sphere : Set M}
    (c : TransversePath p z sphere) (d : TwoSidedSeparation sphere) :
    (DifferentialGeometry.Topology.ThreeManifold.TransversePath.negativeBand c ⊆ d.positiveSide ∧
        DifferentialGeometry.Topology.ThreeManifold.TransversePath.positiveBand c ⊆ d.negativeSide) ∨
      (DifferentialGeometry.Topology.ThreeManifold.TransversePath.negativeBand c ⊆ d.negativeSide ∧
        DifferentialGeometry.Topology.ThreeManifold.TransversePath.positiveBand c ⊆ d.positiveSide) :=
  collar_bands_opposite_sides c.collar.toOpenPartialHomeomorph (a := -1) (b := 1)
    (by norm_num) (by norm_num)
    (DifferentialGeometry.Topology.ThreeManifold.TransversePath.strip_subset_source c) c.central_eq d

omit [IsManifold Manifold.ThreeSpaceModel ∞ M] in
private theorem TransversePath.odd_card_crossings_of_intersection {p z : M} {sphere : Set M}
    (c : TransversePath p z sphere) (hint : c.intersection = 1 ∨ c.intersection = -1) :
    Odd c.crossings.card := by
  have hneg : ((-1 : ℤ) : ZMod 2) = 1 := by decide
  have hsum : ((c.intersection : ℤ) : ZMod 2) = (c.crossings.card : ZMod 2) := by
    rw [TransversePath.intersection, Int.cast_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [Int.cast_one, Nat.cast_one]
    · rw [hneg, Nat.cast_one]
  rw [← ZMod.natCast_eq_one_iff_odd, ← hsum]
  rcases hint with h | h
  · rw [h, Int.cast_one]
  · rw [h, hneg]

omit [IsManifold Manifold.ThreeSpaceModel ∞ M] in
theorem TransversePath.not_mem_connectedComponentIn_of_intersection
    {p z : M} {sphere : Set M} (c : TransversePath p z sphere)
    (d : TwoSidedSeparation sphere) (hint : c.intersection = 1 ∨ c.intersection = -1) :
    z ∉ connectedComponentIn sphereᶜ p := by
  have h := not_mem_connectedComponentIn_of_odd_card_crossings c.collar.toOpenPartialHomeomorph
    (a := -1) (b := 1) (by norm_num) (by norm_num)
    (DifferentialGeometry.Topology.ThreeManifold.TransversePath.strip_subset_source c) c.central_eq d
    c.continuous c.crossings_interior c.crossings_eq c.transverse
    (DifferentialGeometry.Topology.ThreeManifold.TransversePath.odd_card_crossings_of_intersection c hint)
  rwa [c.start, c.finish] at h

end DifferentialGeometry.Topology.ThreeManifold
