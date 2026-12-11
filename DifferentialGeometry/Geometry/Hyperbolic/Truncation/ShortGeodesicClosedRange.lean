module

public import DifferentialGeometry.Topology.Manifold.InvarianceOfDomainManifold
public import DifferentialGeometry.Topology.Manifold.HalfLine
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepFun
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.CollarInterior
public import DifferentialGeometry.Topology.Manifold.Boundary.Collar
public import DifferentialGeometry.Topology.Manifold.CollarStretch
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.CuspBoundarySeparation

public section

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Geometry.Hyperbolic.Truncation

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)

theorem exists_nhds_disjoint_boundary (k i : Fin T.count) (hik : i ≠ k) (x : Topology.Torus) :
    ∃ V ∈ 𝓝 (T.cuspMap k (x, halfZero)), Disjoint V (range (T.cuspMap i)) := by
  classical
  have hsrc : ∀ {t : ℝ}, t < 0 → -1 < t → (halfSpaceOneLift (-t)).val 0 < 1 := by
    intro t ht h1
    rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg (by linarith)]; linarith
  let z₀ : boundaryBicollarCoordinateDomain := ⟨(x, 0), by constructor <;> norm_num⟩
  have hz₀ : signedCollarModel.IsInteriorPoint z₀ := BoundarylessManifold.isInteriorPoint
  have hnhds := Topology.image_interior_mem_nhds_of_finrank_three (N := H.Carrier) signedCollarModel
    (by simp [Module.finrank_prod]) (e := fun z : boundaryBicollarCoordinateDomain => boundaryBicollarCoordinate T k z.val)
    (continuous_boundaryBicollarCoordinate T k) (injective_boundaryBicollarCoordinate T k) hz₀
  have hval : boundaryBicollarCoordinate T k z₀.val = T.cuspMap k (x, halfZero) := boundaryBicollarCoordinate_zero T k x
  refine ⟨range fun z : boundaryBicollarCoordinateDomain => boundaryBicollarCoordinate T k z.val, ?_, ?_⟩
  · rw [← hval]
    exact Filter.mem_of_superset hnhds (image_subset_range _ _)
  · rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨q, hq⟩
    obtain ⟨⟨y1, y2⟩, hz1, hz2⟩ := z
    by_cases h0 : 0 ≤ y2
    · have h := hq
      change T.cuspMap i q = boundaryBicollarCoordinate T k (y1, y2) at h
      rw [boundaryBicollarCoordinate_of_nonneg T k (by exact h0)] at h
      exact Set.disjoint_left.mp (T.cusp_disjoint hik) ⟨q, h⟩ ⟨_, rfl⟩
    · have h := hq
      change T.cuspMap i q = boundaryBicollarCoordinate T k (y1, y2) at h
      rw [boundaryBicollarCoordinate_of_neg T k (by exact not_le.mp h0)] at h
      exact inclusion_collar_not_mem_range T k i (hsrc (not_le.mp h0) hz1)
        (halfSpaceOneLift_coord_pos (by linarith [not_le.mp h0])) y1 ⟨q, h⟩

theorem inclusion_not_mem_range_of_interior (i : Fin T.count) {c : T.core.Carrier}
    (hc : T.core.model.IsInteriorPoint c) : T.inclusion c ∉ range (T.cuspMap i) := by
  rintro ⟨q, hq⟩
  have hmem : T.inclusion c ∈ range T.inclusion ∩ range (T.cuspMap i) := ⟨⟨c, rfl⟩, ⟨q, hq⟩⟩
  rw [T.intersection i] at hmem
  obtain ⟨x₀, hx₀⟩ := hmem
  have hx₀' : T.cuspMap i (x₀, halfZero) = T.inclusion c := hx₀
  rw [T.cusp_zero] at hx₀'
  have hcc : c = T.boundary.torusMap i x₀ := T.embedding.isEmbedding.injective hx₀'.symm
  have hbd : T.core.model.IsBoundaryPoint c := by
    rw [hcc]; exact T.boundary.boundary_zero i x₀
  exact Set.disjoint_left.mp (T.core.model.disjoint_interior_boundary (M := T.core.Carrier)) hc hbd

theorem isClosed_range_cuspMap (i : Fin T.count) : IsClosed (range (T.cuspMap i)) := by
  classical
  refine isClosed_of_closure_subset fun p hp => ?_
  by_contra hpi
  have hV : ∃ V ∈ 𝓝 p, Disjoint V (range (T.cuspMap i)) := by
    have hex : p ∈ range T.inclusion ∪ ⋃ k, range (T.cuspMap k) := by rw [T.exhausts]; trivial
    rcases hex with ⟨c, rfl⟩ | hk
    · by_cases hc : T.core.model.IsInteriorPoint c
      · refine ⟨T.inclusion '' (T.core.interior : Set T.core.Carrier),
          T.interior_image.mem_nhds ⟨c, hc, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro _ ⟨c', hc', rfl⟩
        exact inclusion_not_mem_range_of_interior T i hc'
      · have hbd : T.core.model.IsBoundaryPoint c :=
          (T.core.model.isInteriorPoint_or_isBoundaryPoint c).resolve_left hc
        have hb : c ∈ T.boundary.image := by
          rw [← T.boundary_exhausted]; exact hbd
        obtain ⟨k, x, rfl⟩ := mem_iUnion.mp hb
        have hpk : T.inclusion (T.boundary.torusMap k x) = T.cuspMap k (x, halfZero) :=
          (T.cusp_zero k x).symm
        have hki : i ≠ k := by
          rintro rfl
          exact hpi ⟨(x, halfZero), hpk.symm⟩
        rw [hpk]
        exact exists_nhds_disjoint_boundary T k i hki x
    · obtain ⟨k, q, rfl⟩ := mem_iUnion.mp hk
      have hki : i ≠ k := by
        rintro rfl
        exact hpi ⟨q, rfl⟩
      rcases q.2.2.eq_or_lt with h0 | hpos
      · have hq : q = (q.1, halfZero) :=
          Prod.ext rfl (_root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation.eq_halfZero_of_coord h0.symm)
        rw [hq]
        exact exists_nhds_disjoint_boundary T k i hki q.1
      · refine ⟨cuspW T k, (isOpen_cuspW T k).mem_nhds ⟨q, hpos, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro _ ⟨q', -, rfl⟩ ⟨q'', hq''⟩
        exact Set.disjoint_left.mp (T.cusp_disjoint hki) ⟨q'', hq''⟩ ⟨q', rfl⟩
  obtain ⟨V, hVn, hVd⟩ := hV
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hp V hVn
  exact Set.disjoint_left.mp hVd hy1 hy2

end DifferentialGeometry.Geometry.Hyperbolic.Truncation
