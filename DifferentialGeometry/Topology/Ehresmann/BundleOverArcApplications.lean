module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.Ehresmann.BundleOverArc

@[expose] public section

set_option autoImplicit false

open Set Function Topology

namespace DifferentialGeometry.Topology

theorem exists_trivialization_product :
    ∃ E : Circle × ℝ → Circle × ℝ, ContinuousOn E (univ ×ˢ Icc 0 1) ∧
      InjOn E (univ ×ˢ Icc 0 1) ∧
      (∀ z, ∀ s ∈ Icc (0 : ℝ) 1, (E (z, s)).2 = s) ∧
      E '' (univ ×ˢ Icc 0 1) = (univ : Set (Circle × ℝ)) ∩ Prod.snd ⁻¹' (id '' Icc (0 : ℝ) 1) := by
  refine exists_bundle_trivialization_over_arc (π := Prod.snd) (a := id)
    (P := (univ : Set (Circle × ℝ))) (injOn_id _) fun t _ => ?_
  refine ⟨univ, isOpen_univ, mem_univ t, id, continuousOn_id, injOn_id _, fun z s _ => rfl, ?_⟩
  ext p
  constructor
  · rintro ⟨q, ⟨-, hq⟩, rfl⟩
    exact ⟨mem_univ _, q.2, hq, rfl⟩
  · rintro ⟨-, s, hs, hps⟩
    refine ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩
    have h2 : p.2 = s := hps.symm
    rw [h2]
    exact hs

end DifferentialGeometry.Topology
