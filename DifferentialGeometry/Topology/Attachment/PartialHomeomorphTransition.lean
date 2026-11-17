module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Attachment.BoundaryGluing

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

variable {E F H K M N Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Q]
  [ChartedSpace H M] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}

theorem contMDiffOn_openPartialHomeomorph_trans_symm_self (e : OpenPartialHomeomorph M Q) :
    ContMDiffOn I I ∞ (e.trans e.symm) (e.trans e.symm).source :=
  contMDiffOn_id.congr fun _ hx => e.left_inv hx.1

theorem contMDiffOn_openPartialHomeomorph_trans_symm_of_disjoint (e : OpenPartialHomeomorph M Q)
    (f : OpenPartialHomeomorph N Q) (hd : Disjoint e.target f.target) :
    ContMDiffOn I J ∞ (e.trans f.symm) (e.trans f.symm).source :=
  fun _ hx => False.elim (hd.le_bot ⟨e.map_source hx.1, hx.2⟩)

end DifferentialGeometry.Topology
