module

public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

public section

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
    (fun y => (g' y).2) (DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq hg'eq hg)
  have hcomp := hcod.comp K P (hΦ _)
  refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_ hcomp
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

namespace DifferentialGeometry.Topology.Manifold

theorem bijective_mfderiv_of_comp {E H M F G N E' H' M' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {K : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    {f : M → N} {g : N → M'} {x : M} (hg : MDifferentiableAt J K g (f x))
    (hf : MDifferentiableAt I J f x) (hgb : Bijective (mfderiv J K g (f x)))
    (hb : Bijective (mfderiv I K (g ∘ f) x)) : Bijective (mfderiv I J f x) := by
  rw [mfderiv_comp x hg hf, ContinuousLinearMap.coe_comp] at hb
  refine ⟨hb.injective.of_comp, fun y => ?_⟩
  obtain ⟨v, hv⟩ := hb.surjective (mfderiv J K g (f x) y)
  exact ⟨v, hgb.injective hv⟩

end DifferentialGeometry.Topology.Manifold
