module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_homotopy_of_preconnected_family
    {C X : Type*} [TopologicalSpace C] [PreconnectedSpace C] [TopologicalSpace X]
    {U : Set X} {S : C → Set X}
    {φ : C → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, U)}
    (_hφ : ∀ c, Set.range (φ c) = S c)
    (hlocal : ∀ c, ∃ V ∈ 𝓝 c, ∀ a ∈ V, ∀ b ∈ V, (φ a).Homotopic (φ b)) :
    ∀ a b, (φ a).Homotopic (φ b) := by
  intro a b
  let A : Set C := {c | (φ a).Homotopic (φ c)}
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro c hc
    obtain ⟨V, hV, hVh⟩ := hlocal c
    filter_upwards [hV] with d hd
    exact hc.trans (hVh c (mem_of_mem_nhds hV) d hd)
  have hAclosed : IsClosed A := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro c hc
    obtain ⟨V, hV, hVh⟩ := hlocal c
    filter_upwards [hV] with d hd hdA
    exact hc (hdA.trans (hVh d hd c (mem_of_mem_nhds hV)))
  have haA : a ∈ A := ContinuousMap.Homotopic.refl (φ a)
  have hA : A = univ := by
    rcases isClopen_iff.mp (⟨hAclosed, hAopen⟩ : IsClopen A) with h | h
    · rw [h] at haA
      exact False.elim haA
    · exact h
  exact show b ∈ A from hA.symm ▸ mem_univ b

end DifferentialGeometry.Topology
