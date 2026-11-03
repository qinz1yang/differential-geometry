module

public import DifferentialGeometry.Topology.VectorField.Index
public import DifferentialGeometry.Topology.VectorField.ContinuousIsolatedZeroGerm
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
open Bundle Filter Set
open scoped Manifold ContDiff Topology
noncomputable section
namespace DifferentialGeometry.VectorField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuousOn_model_tangentSection_iff {V : E → E} {s : Set E} :
    ContinuousOn (fun y => (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) E)) s ↔ ContinuousOn V s := by
  constructor
  · intro hc y hy
    have hh := (FiberBundle.continuousWithinAt_section E).mp (hc y hy)
    simpa only [trivializationAt_model_space_apply] using! hh
  · intro hc y hy
    apply (FiberBundle.continuousWithinAt_section E).mpr
    simpa only [trivializationAt_model_space_apply] using! hc y hy

theorem index_model_eq_localDegree {d : ℕ}
    {V : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hV : HasContinuousIsolatedZero 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) V x) :
    index 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) V x hV =
      DifferentialGeometry.LocalDegree.euclideanLocalDegree V x (hasContinuousIsolatedZero_modelSpace_iff.mp hV) := by
  let f : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    (Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      (EuclideanSpace ℝ (Fin (d + 1))) 1).toPartialDiffeomorph
  have hh := index_eq_localDegree 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) f (Set.mem_univ x) hV
  change index 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) V x hV =
    DifferentialGeometry.LocalDegree.euclideanLocalDegree
      (_root_.VectorField.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) id V) x _ at hh
  have hid : _root_.VectorField.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) id V = V :=
    _root_.VectorField.mpullback_id
  exact hh.trans (DifferentialGeometry.LocalDegree.euclideanLocalDegree_congr _
    (hasContinuousIsolatedZero_modelSpace_iff.mp hV) (Filter.Eventually.of_forall (congrFun hid)))

end DifferentialGeometry.VectorField
