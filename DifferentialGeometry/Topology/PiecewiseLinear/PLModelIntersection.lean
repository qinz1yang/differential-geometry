/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LabelledCell
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOn
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCompactModelEmbedding

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem IsPLHomeomorphInto.isPolyhedron_inter_preimage_image
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    {v f : E3 → M} {Q S : Set E3} (hv : IsPLHomeomorphInto 3 v Q)
    (hf : IsPLOn 3 3 f S) (hcompact : IsCompact (S ∩ f ⁻¹' (v '' Q))) :
    IsPolyhedron (S ∩ f ⁻¹' (v '' Q)) :=
  isPolyhedron_inter_preimage_of_isPLHomeomorphInto hv hf hcompact

theorem IsPLHomeomorphInto.mono_of_polyhedron
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {u : E3 → M} {P Q : Set E3} (hu : IsPLHomeomorphInto 3 u P)
    (hQ : IsPolyhedron Q) (hQP : Q ⊆ P) : IsPLHomeomorphInto 3 u Q :=
  (hu.isPLOn.mono_of_isPolyhedron hQ hQP).isPLHomeomorphInto_of_isCompact
    hQ.isCompact (hu.injOn.mono hQP)

theorem IsPLCellOn.isPolyhedron_inter_preimage_boundary
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {A B : Set M} {u : E3 → M} {P S : Set E3} (hcell : IsPLCellOn 3 A B)
    (hu : IsPLHomeomorphInto 3 u P) (hS : IsPolyhedron S) (hSP : S ⊆ P) :
    IsPolyhedron (S ∩ u ⁻¹' B) := by
  obtain ⟨Q, r, v, hr, hv, -, rfl⟩ := hcell
  have hJ : IsPolyhedron (r '' stdSimplexBoundary 3) :=
    hr.isPLSphere_image_stdSimplexBoundary.isPolyhedron
  have hJQ : r '' stdSimplexBoundary 3 ⊆ Q := by
    rw [← hr.image_eq]
    exact image_mono fun x hx => hx.1
  have hvJ := hv.mono_of_polyhedron hJ hJQ
  have hclosed : IsClosed (v '' (r '' stdSimplexBoundary 3)) :=
    (hJ.isCompact.image_of_continuousOn hvJ.continuousOn).isClosed
  have huS := hu.isPLOn.mono_of_isPolyhedron hS hSP
  obtain ⟨C, hC, heq⟩ := continuousOn_iff_isClosed.mp
    (hu.continuousOn.mono hSP) _ hclosed
  exact isPolyhedron_inter_preimage_of_isPLHomeomorphInto hvJ huS (by
    rw [inter_comm, heq]
    exact hS.isCompact.inter_left hC)

end DifferentialGeometry.Topology.PiecewiseLinear
