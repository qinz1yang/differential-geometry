module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.OpenCoreEnd
public import DifferentialGeometry.Analysis.Calculus.OpenCoreStretch
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Product
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.OpenCoreMetric
public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.Defs
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel.Defs
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.OpenCoreNeighborhood
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder

@[expose] public section

section


set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold DifferentialGeometry
   DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

variable {H : FiniteVolumeHyperbolicModel.{u}} {T : HyperbolicTruncation H}
  {i : Fin T.count} (E : Truncation.CuspEndChart T i)

theorem cusp_range_subset_chart : range (T.cuspMap i) ⊆ E.chart.target := by
  rintro _ ⟨q, rfl⟩
  have hs : (q.1, q.2.val 0) ∈ E.chart.source := by
    rw [E.source_eq]
    exact ⟨trivial, (neg_lt_zero.mpr E.radius_pos).trans_le q.2.property⟩
  have he : E.chart (q.1, q.2.val 0) = T.cuspMap i q := by
    rw [E.on_cusp _ q.2.property]
    congr 1
    refine Prod.ext rfl ?_
    apply Subtype.ext
    ext j
    rw [Subsingleton.elim j 0]
    exact max_eq_left q.2.property
  exact he ▸ E.chart.map_source hs

end DifferentialGeometry.Geometry.Hyperbolic
end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold DifferentialGeometry
   DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

variable {H : FiniteVolumeHyperbolicModel.{u}} {T : HyperbolicTruncation H}
  (E : ∀ i : Fin T.count, Truncation.CuspEndChart T i)

theorem endChart_unique {i j : Fin T.count} {x : H.Carrier}
    (hi : x ∈ (E i).chart.target) (hj : x ∈ (E j).chart.target) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (Truncation.endNeighborhood_disjoint T hij)
    ((E i).end_subset hi) ((E j).end_subset hj)

end DifferentialGeometry.Geometry.Hyperbolic
end
end

section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

variable {H : FiniteVolumeHyperbolicModel.{u}}

end DifferentialGeometry.Geometry.Hyperbolic
end
end

set_option autoImplicit false

noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

section Pieces
end Pieces

end DifferentialGeometry.Geometry.Hyperbolic
