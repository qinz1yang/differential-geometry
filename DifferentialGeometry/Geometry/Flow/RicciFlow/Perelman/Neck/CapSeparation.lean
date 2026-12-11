module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
public import DifferentialGeometry.Geometry.Neck.SpatialOverlap
public import DifferentialGeometry.Geometry.Neck.CapSeparation
public import DifferentialGeometry.Topology.Homotopy.LoopModel

public section
open DifferentialGeometry.Geometry.Neck

noncomputable section

open Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {p : M} {eps : ℝ}

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.disjoint_unit_slab_of_frontier_neck
    (cut : SpatialNeck g eps p) {epsb : ℝ} {pb : M}
    (boundary : SpatialNeck g epsb pb) (hb : epsb ≤ 1 / 1000)
    {s : ℝ} (hs : s ∈ Ioo (-epsb⁻¹) epsb⁻¹)
    {K : Set M} (hK : IsCompact K) (hinterior : (interior K).Nonempty)
    (hfront : frontier K = range (fun z : Sphere 2 => boundary.map (z, s)))
    {q C D c : ℝ} (hq : 0 < q) (hC : 0 < C) (hD : 0 ≤ D)
    (heps : 4323 * eps ≤ 1 / 2)
    (hscalar : ∀ x ∈ K, metricScalarAt g x ≤ C * q)
    (hboundary : c * q ≤ metricScalarAt g pb)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K,
      riemannianEDistOf (DifferentialGeometry.scaleMetric q hq g) x y ≤ ENNReal.ofReal D)
    (hfit : 2 * (15 + Real.sqrt (2 * C) * D) < eps⁻¹)
    (hsmall : 23040 * C * eps < c) :
    Disjoint K (cut.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
  exact (DifferentialGeometry.Geometry.Neck.SpatialNeck.disjoint_unit_slab_of_frontier_neck_of_subset cut) boundary hb hs Subset.rfl hK hinterior hfront
    hq hC hD heps hscalar hboundary hdiam hfit hsmall

omit [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Neck.exists_neck_cap_separation_tolerance
    {C D c : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
      (eps epsb : ℝ) (p pb : M), eps ≤ eta →
      ∀ (cut : SpatialNeck g eps p) (boundary : SpatialNeck g epsb pb),
        epsb ≤ 1 / 1000 → ∀ s ∈ Ioo (-epsb⁻¹) epsb⁻¹,
        ∀ (K : Set M), IsCompact K → (interior K).Nonempty →
          frontier K = range (fun z : Sphere 2 => boundary.map (z, s)) →
          ∀ (q : ℝ) (hq : 0 < q),
            (∀ x ∈ K, metricScalarAt g x ≤ C * q) →
            c * q ≤ metricScalarAt g pb →
            (∀ x ∈ K, ∀ y ∈ K,
              riemannianEDistOf (DifferentialGeometry.scaleMetric q hq g) x y ≤ ENNReal.ofReal D) →
            Disjoint K (cut.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
  obtain ⟨eta, heta, hsep⟩ := exists_neck_cap_separation_tolerance_of_subset hC hD hc
  refine ⟨eta, heta, ?_⟩
  intro M _ _ _ _ g eps epsb p pb heps cut boundary hb s hs K hK hKi hfront q hq hscalar hboundary hdiam
  exact hsep M g eps epsb p pb heps cut boundary hb s hs K K Subset.rfl hK hKi hfront q hq
    hscalar hboundary hdiam


end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
