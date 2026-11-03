module

public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {K : ModelWithCorners ℝ G H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]

theorem isLocalDiffeomorphAt_of_eventually_eq_comp
    {V : TopologicalSpace.Opens N} {Φ : V → P}
    (hΦ : IsLocalDiffeomorph J K ∞ Φ) {g : M → N} {x : M}
    (hg : IsLocalDiffeomorphAt I J ∞ g x) {f : M → P}
    (hV : ∀ᶠ y in 𝓝 x, g y ∈ V)
    (hf : ∀ᶠ y in 𝓝 x, ∀ hy : g y ∈ V, f y = Φ ⟨g y, hy⟩) :
    IsLocalDiffeomorphAt I K ∞ f x := by
  classical
  have hx : g x ∈ V := hV.self_of_nhds
  let g' : M → V := fun y => if hy : g y ∈ V then ⟨g y, hy⟩ else ⟨g x, hx⟩
  have hg'eq : (fun y => (g' y : N)) =ᶠ[𝓝 x] g := by
    filter_upwards [hV] with y hy
    simp only [g', dite_eq_left hy]
  have hcod := DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict (V := V)
    (fun y => (g' y).2) (DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq hg'eq hg)
  have hcomp := hcod.comp K P (hΦ _)
  refine DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq ?_ hcomp
  filter_upwards [hV, hf] with y hy hfy
  rw [hfy hy]
  simp only [Function.comp_apply, g', dite_eq_left hy]

theorem isLocalDiffeomorphAt_of_invariant
    {f : M → P} {T : M → M} {x : M}
    (hT : IsLocalDiffeomorphAt I I ∞ T x) (hfT : ∀ y, f (T y) = f y)
    (hf : IsLocalDiffeomorphAt I K ∞ f (T x)) : IsLocalDiffeomorphAt I K ∞ f x := by
  have h := hT.comp K P hf
  rwa [show f ∘ T = f from funext hfT] at h

end DifferentialGeometry.Topology.Manifold
