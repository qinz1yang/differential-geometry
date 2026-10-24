import Mathlib.Topology.Homotopy.Equiv
import DifferentialGeometry.Topology.Homotopy.SpherePrecomposition
import DifferentialGeometry.Topology.Simplex.HomotopyExtension
import DifferentialGeometry.Topology.Simplex.TriangleCubeSphere
import DifferentialGeometry.Topology.Simplex.TriangleGenLoop
import DifferentialGeometry.Topology.Simplex.TriangleSphere
import DifferentialGeometry.Topology.Simplex.VertexContraction
import DifferentialGeometry.Topology.Homotopy.CubeSphereLocalHomeomorph
import DifferentialGeometry.Topology.Simplex.SphereCollapse

noncomputable section

open ContinuousMap
open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem triangleSphereMap_natural (g : C(coordinateSet ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x) (f : C(X, Y)) :
    triangleSphereMap (f.comp g) (f x) (fun p hp => congrArg f (hg p hp)) =
      f.comp (triangleSphereMap g x hg) := by
  change simplexSphereMap (f.comp g) (f x) (fun p hp => congrArg f (hg p hp)) =
    f.comp (simplexSphereMap g x hg)
  exact simplexSphereMap_natural (n := 1) g x hg f

theorem genLoopSphereHomeomorph_triangleGenLoop_comp (g : C(coordinateSet ℝ (Fin 3), X))
    (x : X) (hg : ∀ p ∈ boundary (Fin 3), g p = x) :
    (Topology.genLoopSphereHomeomorph 1 x (triangleGenLoop g x hg)).val.comp
      triangleCubeSphereMap = g := by
  ext p
  obtain ⟨q, rfl⟩ := triangleJoin_surjective p
  rw [ContinuousMap.comp_apply, triangleCubeSphereMap_triangleJoin,
    Topology.genLoopSphereHomeomorph_projection]
  rfl

def triangleSphereCollapse :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  triangleSphereMap triangleCubeSphereMap (Topology.cubeSphereBasepoint 1)
    triangleCubeSphereMap_boundary

theorem triangleSphereMap_eq_comp_triangleSphereCollapse
    (g : C(coordinateSet ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x) :
    triangleSphereMap g x hg =
      (Topology.genLoopSphereHomeomorph 1 x (triangleGenLoop g x hg)).val.comp
        triangleSphereCollapse := by
  let f := (Topology.genLoopSphereHomeomorph 1 x (triangleGenLoop g x hg)).val
  have hfg : f.comp triangleCubeSphereMap = g :=
    genLoopSphereHomeomorph_triangleGenLoop_comp g x hg
  have hfx : f (Topology.cubeSphereBasepoint 1) = x :=
    (Topology.genLoopSphereHomeomorph 1 x (triangleGenLoop g x hg)).property
  have h := triangleSphereMap_natural triangleCubeSphereMap (Topology.cubeSphereBasepoint 1)
    triangleCubeSphereMap_boundary f
  simpa only [hfg, hfx, triangleSphereCollapse] using h

private theorem triangleCubeSphereMap_surjective : Function.Surjective triangleCubeSphereMap := by
  intro z
  obtain ⟨v, rfl⟩ := Topology.cubeSphereProjection_surjective 1 z
  refine ⟨triangleJoin (v 0, v 1), ?_⟩
  rw [triangleCubeSphereMap_triangleJoin]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem triangleCubeSphereMap_isQuotientMap :
    _root_.Topology.IsQuotientMap triangleCubeSphereMap :=
  .of_surjective_continuous triangleCubeSphereMap_surjective triangleCubeSphereMap.continuous

private theorem triangleCubeSphereMap_fiber (p q : coordinateSet ℝ (Fin 3))
    (h : triangleCubeSphereMap p = triangleCubeSphereMap q) :
    p = q ∨ p ∈ boundary (Fin 3) ∧ q ∈ boundary (Fin 3) := by
  obtain ⟨⟨s, t⟩, rfl⟩ := triangleJoin_surjective p
  obtain ⟨⟨u, v⟩, rfl⟩ := triangleJoin_surjective q
  let a : Fin 2 → unitInterval := ![s, t]
  let b : Fin 2 → unitInterval := ![u, v]
  have hab : Topology.cubeSphereProjection 1 a = Topology.cubeSphereProjection 1 b := by
    simpa only [triangleCubeSphereMap_triangleJoin, a, b] using h
  by_cases ha : a ∈ Cube.boundary (Fin 2)
  · by_cases hb : b ∈ Cube.boundary (Fin 2)
    · refine Or.inr ⟨(triangleJoin_mem_boundary_iff (s, t)).mpr ?_,
        (triangleJoin_mem_boundary_iff (u, v)).mpr ?_⟩
      · simpa only [a] using ha
      · simpa only [b] using hb
    · have hbi : b ∈ Topology.cubeInterior (Fin 2) := by
        simpa only [Topology.cubeInterior_eq_compl_boundary, Set.mem_compl_iff, not_not] using hb
      have heq : a = b := Topology.cubeSphereProjection_eq_of_mem 1 hbi hab
      exact (hb (by simpa only [heq] using ha)).elim
  · have hai : a ∈ Topology.cubeInterior (Fin 2) := by
      simpa only [Topology.cubeInterior_eq_compl_boundary, Set.mem_compl_iff, not_not] using ha
    have hb : b ∉ Cube.boundary (Fin 2) := by
      intro hb
      have heq : b = a := Topology.cubeSphereProjection_eq_of_mem 1 hai hab.symm
      have hba : a ∈ Cube.boundary (Fin 2) := by
        rw [← heq]
        exact hb
      exact ha hba
    have hbi : b ∈ Topology.cubeInterior (Fin 2) := by
      simpa only [Topology.cubeInterior_eq_compl_boundary, Set.mem_compl_iff, not_not] using hb
    have heq : b = a := Topology.cubeSphereProjection_eq_of_mem 1 hai hab.symm
    exact Or.inl (by
      have hjoin := congrArg (fun c : Fin 2 → unitInterval => triangleJoin (c 0, c 1)) heq.symm
      simpa [a, b] using hjoin)

theorem triangleSphereCollapse_homotopyEquiv :
    ∃ e : ContinuousMap.HomotopyEquiv
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      e.toFun = triangleSphereCollapse := by
  obtain ⟨e, he⟩ := simplexSphereMap_homotopyEquiv_of_isQuotientMap
    triangleCubeSphereMap (Topology.cubeSphereBasepoint 1) triangleCubeSphereMap_boundary
    triangleCubeSphereMap_isQuotientMap triangleCubeSphereMap_fiber
  refine ⟨e, ?_⟩
  have hcollapse : triangleSphereCollapse =
      simplexSphereMap triangleCubeSphereMap (Topology.cubeSphereBasepoint 1)
        triangleCubeSphereMap_boundary := rfl
  rw [hcollapse]
  exact he

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem triangleSphereMap_class_eq_precompose
    (g : C(coordinateSet ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x) :
    (Topology.homotopyGroupFreeSphereEquiv 1 x).symm
      (ZerothHomotopy.mk (triangleSphereMap g x hg)) =
      Topology.homotopyGroupSpherePrecompose 1 x triangleSphereCollapse
        (⟦triangleGenLoop g x hg⟧ : HomotopyGroup (Fin 2) X x) := by
  unfold Topology.homotopyGroupSpherePrecompose
  rw [Topology.homotopyGroupToFreeSphere_mk, Topology.freeSpherePrecompose_mk,
    triangleSphereMap_eq_comp_triangleSphereCollapse]

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem homotopyGroupSpherePrecompose_triangleSphereCollapse_bijective (x : X) :
    Function.Bijective (Topology.homotopyGroupSpherePrecompose 1 x triangleSphereCollapse) := by
  obtain ⟨e, he⟩ := triangleSphereCollapse_homotopyEquiv
  rw [← he]
  exact Topology.homotopyGroupSpherePrecompose_homotopyEquiv 1 x e

end DifferentialGeometry.Simplex
