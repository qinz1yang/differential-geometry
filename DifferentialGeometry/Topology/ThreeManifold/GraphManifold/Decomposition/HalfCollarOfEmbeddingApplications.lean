module

public import DifferentialGeometry.Topology.Manifold.TorusCollar
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HalfCollarOfEmbedding

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff
open Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.HalfCollar

theorem halfCollar_instance_torusIcc :
    ∃ d : PartialDiffeomorph halfCollarModel halfCollarModel (Torus × EuclideanHalfSpace 1)
      (Torus × Icc (0 : ℝ) 1) ∞,
      d.source = halfCollarSource ∧ d.target = {p | (p.2 : ℝ) < 1 / 2} ∧
      ∀ (t : Torus) (s : EuclideanHalfSpace 1) (z : Icc (0 : ℝ) 1),
        s.val 0 < 1 → (z : ℝ) = s.val 0 / 2 → d (t, s) = (t, z) := by
  have h0 : ∀ t : Torus, halfCollarModel.IsBoundaryPoint ((t, iccEnd false) :
      Torus × Icc (0 : ℝ) 1) := by
    intro t
    have hb : (iccEnd false : Icc (0 : ℝ) 1) = ⊥ := by
      ext
      simp [iccEnd]
    change (t, iccEnd false) ∈ halfCollarModel.boundary (Torus × Icc (0 : ℝ) 1)
    rw [ModelWithCorners.boundary_of_boundaryless_left, hb]
    exact ⟨trivial, Icc_isBoundaryPoint_bot⟩
  obtain ⟨d, hs, ht, hv⟩ := halfCollar_of_boundary_embedding_general
    (J := halfCollarModel) rfl
    (Or.inr ⟨(EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))),
      fun h => by
        have := congrArg (fun L => L ((0, 0), EuclideanSpace.single 0 1)) h
        simp at this,
      DifferentialGeometry.Topology.Manifold.range_halfCollarModel⟩)
    (id : Torus × Icc (0 : ℝ) 1 → Torus × Icc (0 : ℝ) 1)
    (IsSmoothEmbedding.id (I := halfCollarModel) (M := Torus × Icc (0 : ℝ) 1) (n := ∞)) h0
  exact ⟨d, hs, ht.trans (image_id _), hv⟩

end DifferentialGeometry.Topology.HalfCollar
