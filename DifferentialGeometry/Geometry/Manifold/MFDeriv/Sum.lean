module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M']
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]

theorem contMDiffAt_of_comp_inl {f : M ⊕ M' → N} {a : M}
    (h : ContMDiffAt I J ∞ (f ∘ Sum.inl) a) : ContMDiffAt I J ∞ f (Sum.inl a) := by
  have hr : ContMDiff I I ∞ (Sum.elim id (fun _ => a) : M ⊕ M' → M) :=
    ContMDiff.sumElim contMDiff_id contMDiff_const
  have h1 : ContMDiffAt I J ∞ ((f ∘ Sum.inl) ∘ (Sum.elim id (fun _ => a) : M ⊕ M' → M))
      (Sum.inl a) := h.comp (Sum.inl a) (hr _)
  apply h1.congr_of_eventuallyEq
  filter_upwards [isOpen_range_inl.mem_nhds (Set.mem_range_self a)] with y hy
  obtain ⟨b, rfl⟩ := hy
  rfl

theorem contMDiffAt_of_comp_inr {f : M ⊕ M' → N} {a : M'}
    (h : ContMDiffAt I J ∞ (f ∘ Sum.inr) a) : ContMDiffAt I J ∞ f (Sum.inr a) := by
  have hr : ContMDiff I I ∞ (Sum.elim (fun _ => a) id : M ⊕ M' → M') :=
    ContMDiff.sumElim contMDiff_const contMDiff_id
  have h1 : ContMDiffAt I J ∞ ((f ∘ Sum.inr) ∘ (Sum.elim (fun _ => a) id : M ⊕ M' → M'))
      (Sum.inr a) := h.comp (Sum.inr a) (hr _)
  apply h1.congr_of_eventuallyEq
  filter_upwards [isOpen_range_inr.mem_nhds (Set.mem_range_self a)] with y hy
  obtain ⟨b, rfl⟩ := hy
  rfl

end DifferentialGeometry.Geometry.Manifold
