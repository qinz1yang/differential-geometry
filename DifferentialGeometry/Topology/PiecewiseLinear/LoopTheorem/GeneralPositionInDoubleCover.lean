/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.DoublePointFibreAgreement
import DifferentialGeometry.Topology.PiecewiseLinear.SingularNormalForm
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.GeneralPositionInDoubleBufferedInduction

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def HasNormalSingularCrossingAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : SingularTwoCell M) (BdM : Set M) (y : M) : Prop :=
  ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
    HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
      (e '' (e.source ∩ BdM)) (e y)

theorem buffered_step_preserves_doublePoint_cover
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {G A : SingularTwoCell M} {C V : Set M}
    (hdomain : A.domain = G.domain)
    (hfibre : ∀ z ∉ V, (A : EuclideanSpace ℝ (Fin 2) → M) ⁻¹' {z} =
      (G : EuclideanSpace ℝ (Fin 2) → M) ⁻¹' {z})
    (hG : doublePointSet G G.domain ⊆ C) (hV : V ⊆ C) :
    doublePointSet A A.domain ⊆ C := by
  simpa [hdomain, Set.iUnion_const] using
    doublePointSet_subset_iUnion_of_buffered_steps
      (X := EuclideanSpace ℝ (Fin 2)) (Y := M) (P := G.domain) 1
      (fun k => if k = 0 then (G : EuclideanSpace ℝ (Fin 2) → M) else
        (A : EuclideanSpace ℝ (Fin 2) → M))
      (fun _ => C) (fun _ => V)
      (by
        intro i z hz
        fin_cases i
        simpa using hfibre z hz)
      (by
        intro i
        simpa only [Set.iUnion_const] using hV)
      (by
        simpa [Set.iUnion_const] using hG)
      ⟨1, by norm_num⟩

end DifferentialGeometry.Topology.PiecewiseLinear
