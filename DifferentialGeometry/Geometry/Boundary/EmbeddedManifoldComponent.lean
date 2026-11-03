module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import DifferentialGeometry.Geometry.Boundary.EmbeddingFrontier
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Boundary

theorem frontier_connectedComponent_eq_iUnion_boundary
    {n : ℕ} [NeZero n] {M W : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W]
    [IsManifold (𝓡∂ n) ∞ W] [CompactSpace W]
    (e : W → M) (he : IsSmoothEmbedding (𝓡∂ n) (𝓡 n) ∞ e) (x : W) :
    IsCompact (e '' connectedComponent x) ∧
      IsConnected (e '' connectedComponent x) ∧
      closure (interior (e '' connectedComponent x)) = e '' connectedComponent x ∧
      IsPreconnected (interior (e '' connectedComponent x)) ∧
      frontier (e '' connectedComponent x) =
        e '' ((𝓡∂ n).boundary W ∩ connectedComponent x) := by
  let C := connectedComponent x
  let _ : LocallyConnectedSpace W :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace n) W
  have hCopen : IsOpen C := isOpen_connectedComponent
  have hCclosed : IsClosed C := isClosed_connectedComponent
  have hCcompact : IsCompact C := hCclosed.isCompact
  have hclosed : IsClosedEmbedding e := he.contMDiff.continuous.isClosedEmbedding he.isEmbedding.injective
  have hinterior_range : interior (range e) = e '' (𝓡∂ n).interior W :=
    (image_interior_eq_of_fullRank_embedding e he.contMDiff he.isEmbedding
      (fun y => (he.isImmersion.isImmersionAt y).mfderiv_injective (by simp)) (by simp)).symm
  obtain ⟨O, hO, hCO⟩ := he.isEmbedding.isInducing.image_eq_isOpen_inter_range hCopen
  have hinterior : interior (e '' C) = e '' ((𝓡∂ n).interior W ∩ C) := by
    calc
      interior (e '' C) = interior (O ∩ range e) := by rw [hCO]
      _ = O ∩ interior (range e) := by rw [interior_inter, hO.interior_eq]
      _ = O ∩ e '' (𝓡∂ n).interior W := by rw [hinterior_range]
      _ = O ∩ (range e ∩ e '' (𝓡∂ n).interior W) := by
        congr 1
        ext y
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨⟨w, rfl⟩, ⟨w, hw, rfl⟩⟩
        · intro hy
          exact hy.2
      _ = e '' C ∩ e '' (𝓡∂ n).interior W := by rw [← inter_assoc, ← hCO]
      _ = e '' (C ∩ (𝓡∂ n).interior W) := by rw [← image_inter he.isEmbedding.injective]
      _ = e '' ((𝓡∂ n).interior W ∩ C) := by rw [inter_comm]
  have hdense : closure ((𝓡∂ n).interior W ∩ C) = C := by
    apply subset_antisymm
    · exact closure_minimal (fun y hy => hy.2) hCclosed
    · have hd := DifferentialGeometry.Topology.Manifold.dense_manifold_interior (I := 𝓡∂ n) (M := W)
      have hsub := hd.open_subset_closure_inter hCopen
      simpa only [inter_comm] using hsub
  have hcompact : IsCompact (e '' C) := hCcompact.image he.contMDiff.continuous
  have hclosed_image : IsClosed (e '' C) := hcompact.isClosed
  have hregular : closure (interior (e '' C)) = e '' C := by
    rw [hinterior]
    rw [hclosed.isClosedMap.closure_image_eq_of_continuous he.contMDiff.continuous, hdense]
  have hpre : IsPreconnected (interior (e '' C)) := by
    rw [hinterior]
    exact (DifferentialGeometry.Topology.Manifold.isPreconnected_manifold_interior_inter_connectedComponent
      (I := 𝓡∂ n) x).image e he.contMDiff.continuous.continuousOn
  have hfront : frontier (e '' C) = e '' ((𝓡∂ n).boundary W ∩ C) := by
    have hdiff : C \ ((𝓡∂ n).interior W ∩ C) = (𝓡∂ n).boundary W ∩ C := by
      rw [← (𝓡∂ n).compl_interior]
      ext y
      simp only [mem_sdiff]
      constructor
      · rintro ⟨hyC, hyI⟩
        exact ⟨fun hyint => hyI ⟨hyint, hyC⟩, hyC⟩
      · rintro ⟨hyI, hyC⟩
        exact ⟨hyC, fun hy => hyI hy.1⟩
    rw [hclosed_image.frontier_eq, hinterior, ← image_sdiff he.isEmbedding.injective, hdiff]
  exact ⟨hcompact, isConnected_connectedComponent.image e he.contMDiff.continuous.continuousOn,
    hregular, hpre, hfront⟩

end DifferentialGeometry.Geometry.Boundary
