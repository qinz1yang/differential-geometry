module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Function Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E H F H' G K M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {L : ModelWithCorners ℝ G K}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace P] [ChartedSpace K P]

theorem contMDiff_of_surjective_isLocalDiffeomorph
    {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    {u : N → P} (hu : ContMDiff I L ∞ (u ∘ f)) : ContMDiff J L ∞ u := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  let hx := hf x
  let φ := hx.localInverse
  have hcomp : ContMDiffAt J L ∞ (fun z => (u ∘ f) (φ z)) (f x) :=
    (hu (φ (f x))).comp (f x) hx.contMDiffAt_localInverse
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hx.localInverse_open_source.mem_nhds hx.localInverse_mem_source] with z hz
  change u z = u (f (φ z))
  rw [hx.localInverse_right_inv hz]


theorem continuousAt_of_surjective_isLocalDiffeomorph
    {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f)
    {u : N → P} {x : M} (hu : ContinuousAt (u ∘ f) x) :
    ContinuousAt u (f x) := by
  let hx := hf x
  let φ := hx.localInverse
  have hcomp : ContinuousAt (fun z => (u ∘ f) (φ z)) (f x) :=
    hu.comp_of_eq hx.continuousAt_localInverse
      (hx.localInverse_left_inv (x' := x) hx.localInverse_mem_target)
  refine hcomp.congr ?_
  filter_upwards [hx.localInverse_open_source.mem_nhds hx.localInverse_mem_source] with z hz
  change u (f (φ z)) = u z
  rw [hx.localInverse_right_inv hz]

theorem continuous_of_surjective_isLocalDiffeomorph
    {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    {u : N → P} (hu : Continuous (u ∘ f)) : Continuous u := by
  rw [continuous_def]
  intro s hs
  have hpre : u ⁻¹' s = f '' (f ⁻¹' (u ⁻¹' s)) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨x, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  rw [hpre]
  exact hf.isLocalHomeomorph.isOpenMap _ (hu.isOpen_preimage s hs)

end DifferentialGeometry.Topology.Manifold
