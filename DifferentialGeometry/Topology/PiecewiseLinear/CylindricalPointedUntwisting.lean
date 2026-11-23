/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CombinatorialSolidTorusOfCylindricalDiagram
public import DifferentialGeometry.Topology.PiecewiseLinear.SolidTorusTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexPointedPseudoIsotopy

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem IsCylindricalDiagram.exists_endMap_id_preserving_stdCenter
    {S : Set F} {f : (Fin 3 → ℝ) × ℝ → F}
    (hf : IsCylindricalDiagram f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) S)
    (hdim : Module.finrank ℝ F = 3)
    (hclosed : f (stdCenter 1, 0) = f (stdCenter 1, 1)) :
    ∃ g : (Fin 3 → ℝ) × ℝ → F,
      IsCylindricalDiagram g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) S ∧
      (∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), g (x, 0) = g (x, 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g (stdCenter 1, t) = f (stdCenter 1, t) := by
  have hP := (isPLBall_stdSimplex 2).isPolyhedron
  obtain ⟨u, hu, hfu⟩ := hf.exists_isPLHomeomorphOn_endMap hP
  have hp : stdCenter 1 ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := by
    constructor
    · intro i
      norm_num [stdCenter]
    · norm_num [stdCenter, Fin.sum_univ_three]
  have hup : u (stdCenter 1) = stdCenter 1 :=
    hf.eq_of_eq_top (hu.bijOn.mapsTo hp) hp ((hfu _ hp).symm.trans hclosed)
  have hiso := hf.isPLPseudoIsotopicToId_endMap_of_finrank_eq_three
    (isPLBall_stdSimplex 2) hdim hu hfu
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨp⟩ := hiso.exists_isPLHomeomorphOn_fixed_stdCenter hup
  refine ⟨f ∘ Ψ, hf.comp_of_ends hP.isPLHomeomorphOn_id hu hΨ hΨ0 hΨ1,
    fun x hx => ?_, fun t ht => ?_⟩
  · change f (Ψ (x, 0)) = f (Ψ (x, 1))
    rw [hΨ0 x hx, hΨ1 x hx]
    exact hfu x hx
  · change f (Ψ (stdCenter 1, t)) = f (stdCenter 1, t)
    rw [hΨp t ht]

end DifferentialGeometry.Topology.PiecewiseLinear
