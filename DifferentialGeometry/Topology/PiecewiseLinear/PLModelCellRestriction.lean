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

theorem IsPLOn.isPLHomeomorphInto_of_isCompact {N : Type*} [TopologicalSpace N]
    [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → N}
    (hf : IsPLOn 3 3 f P) (hP : IsCompact P) (hinj : InjOn f P) :
    IsPLHomeomorphInto 3 f P :=
  IsPLOn.isPLHomeomorphInto_model hf hP hinj

theorem IsPLHomeomorphInto.mono_of_model_cell
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {u : EuclideanSpace ℝ (Fin 3) → M} {P S B : Set (EuclideanSpace ℝ (Fin 3))}
    (hu : IsPLHomeomorphInto 3 u P) {d : ℕ} (hS : IsPLCellOn d S B) (hSP : S ⊆ P) :
    IsPLHomeomorphInto 3 u S := by
  have hpoly : IsPolyhedron S := by
    obtain ⟨Q, r, v, hr, hv, rfl, -⟩ := hS
    exact (IsPLBall.isPolyhedron ⟨r, hr⟩).image_of_isPiecewiseAffineOn
      (isPLOn_iff_isPiecewiseAffineOn.mp hv.isPLOn) hv.injOn
  exact (hu.isPLOn.mono_of_isPolyhedron hpoly hSP).isPLHomeomorphInto_of_isCompact
    hS.isCompact (hu.injOn.mono hSP)

end DifferentialGeometry.Topology.PiecewiseLinear
