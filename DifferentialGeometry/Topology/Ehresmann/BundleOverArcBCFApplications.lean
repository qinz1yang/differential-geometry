import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.Instances.Sphere
import DifferentialGeometry.Topology.Ehresmann.BundleOverArcBCF

set_option autoImplicit false

open Set Function Topology

namespace DifferentialGeometry.Topology

theorem exists_trivialization_product_BCF :
    ∃ E : Circle × ℝ → Circle × ℝ, ContinuousOn E (univ ×ˢ Icc 0 1) ∧
      InjOn E (univ ×ˢ Icc 0 1) ∧
      (∀ z, ∀ s ∈ Icc (0 : ℝ) 1, (E (z, s)).2 = s) ∧
      E '' (univ ×ˢ Icc 0 1) = (univ : Set (Circle × ℝ)) ∩ Prod.snd ⁻¹' (id '' Icc (0 : ℝ) 1) := by
  refine exists_bundle_trivialization_over_arc_BCF (π := Prod.snd) (a := id)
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
