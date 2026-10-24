import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralDiskRecognition
import DifferentialGeometry.Topology.PlanarJordan.DiskUnion
import DifferentialGeometry.Topology.PlanarJordan.CompactRegion
import DifferentialGeometry.Topology.PiecewiseLinear.TopologicalCellInterior

open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology

theorem IsTopologicalCellWithInterior.mem_inside_image_boundary
    {X : Type*} [TopologicalSpace X] {D I : Set X}
    (hD : IsTopologicalCellWithInterior 2 D I)
    {f : X → Schoenflies.Plane} (hf : ContinuousOn f D) (hfi : InjOn f D)
    {P : X} (hP : P ∈ I) :
    f P ∈ Schoenflies.inside (f '' (D \ I)) := by
  have hID : I ⊆ D := by
    obtain ⟨φ, rfl⟩ := hD
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  have himg := hD.image_of_injOn hf hfi
  obtain ⟨θ⟩ := himg.isTopologicalCell
  have hcpt := isCompact_of_homeomorphClosedBall θ
  have hJ := PlanarJordan.isJordanCurve_frontier_of_homeomorphClosedBall θ
  have hi := PlanarJordan.interior_eq_inside_frontier_of_isCompact hcpt hJ
    (interior_nonempty_of_homeomorphClosedBall θ)
  have hfr : frontier (f '' D) = f '' (D \ I) := by
    rw [frontier, hcpt.isClosed.closure_eq, himg.interior_eq, ← hfi.image_sdiff_subset hID]
  rw [← hfr, ← hi, himg.interior_eq]
  exact ⟨P, hP, rfl⟩

end DifferentialGeometry.Topology
