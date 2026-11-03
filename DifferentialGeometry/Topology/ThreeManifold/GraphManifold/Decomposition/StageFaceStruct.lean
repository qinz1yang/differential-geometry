module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFacesParams
public import DifferentialGeometry.Analysis.Calculus.Manifold.RegularLevel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.Boundary
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}}

theorem exists_open_inter_pieceBoundary_eq (P : PieceEmbedding W)
    (Fm : ModelBoundaryFace P) :
    ∃ O : Set W.Carrier, IsOpen O ∧ O ∩ pieceBoundary P = P.map '' Fm.1 :=
  DifferentialGeometry.exists_open_inter_boundary_image_eq
    P.isClosedEmbedding_map.isEmbedding Fm.subset (isOpen_boundaryFaceSet P Fm)

theorem exists_mem_lt_of_regular {f : W.Carrier → ℝ} {x : W.Carrier}
    (hx : x ∈ W.interior) (hf : MDifferentiableAt W.model 𝓘(ℝ, ℝ) f x) (hf0 : f x = 0)
    (hdf : mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0) {s : Set W.Carrier} (hs : s ∈ 𝓝 x) :
    (∃ y ∈ s, f y < 0) ∧ ∃ y ∈ s, 0 < f y :=
  DifferentialGeometry.exists_lt_and_pos_of_mfderiv_ne_zero
    (show W.model.IsInteriorPoint x from hx) hf hf0 hdf hs

theorem lt_of_mem_interior_sublevel {f : W.Carrier → ℝ} {x : W.Carrier}
    (hx : x ∈ W.interior) (hf : MDifferentiableAt W.model 𝓘(ℝ, ℝ) f x)
    (hreg : f x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0) (hxi : x ∈ interior {y | f y ≤ 0}) :
    f x < 0 := by
  have hxle : f x ≤ 0 := (interior_subset hxi : x ∈ {y | f y ≤ 0})
  rcases hxle.lt_or_eq with h | h
  · exact h
  · obtain ⟨-, y, hy, hpos⟩ := exists_mem_lt_of_regular hx hf h (hreg h)
      (mem_interior_iff_mem_nhds.1 hxi)
    exact absurd (show f y ≤ 0 from hy) (not_le.2 hpos)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
