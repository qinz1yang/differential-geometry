module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.Ehresmann.FibreProjectionOpen

@[expose] public section

set_option autoImplicit false

open Set Function Topology

namespace DifferentialGeometry.Topology

theorem isOpenMap_fst_example :
    IsOpenMap (fun q : ((univ : Set (ℝ × Circle)) ∩ Prod.fst ⁻¹' (univ : Set ℝ) :
        Set (ℝ × Circle)) => (⟨q.1.1, q.2.2⟩ : (univ : Set ℝ))) := by
  refine isOpenMap_restrict_fibreProj (X := (univ : Set (ℝ × Circle))) (f := Prod.fst)
    (Bs := (univ : Set ℝ)) (C := (univ : Set ℝ)) (E := ℝ) (Q := Circle) subset_rfl ?_
  intro y _
  refine ⟨id, id, univ, y, rfl, Topology.IsEmbedding.id, isOpen_univ, by simp, continuous_id,
    by simp, fun x z => rfl⟩

end DifferentialGeometry.Topology
