module

public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

set_option autoImplicit false

open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

theorem contMDiffOn_sphere_iff_coordinates
    {E F G X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 3 + 1)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace X] [ChartedSpace G X]
    [IsManifold J ∞ X] (e : E ≃L[ℝ] ℂ × ℂ)
    {g : X → sphere (0 : E) 1} {s : Set X} (hs : IsOpen s) :
    ContMDiffOn J (𝓡 3) ∞ g s ↔
      ContMDiffOn J 𝓘(ℝ, ℂ) ∞ (fun x => (e (g x : E)).1) s ∧
        ContMDiffOn J 𝓘(ℝ, ℂ) ∞ (fun x => (e (g x : E)).2) s := by
  constructor
  · intro hg
    have hval : ContMDiffOn J 𝓘(ℝ, E) ∞ (fun x => (g x : E)) s :=
      (contMDiff_coe_sphere (m := ∞) (n := 3)).comp_contMDiffOn hg
    have hpair : ContMDiffOn J 𝓘(ℝ, ℂ × ℂ) ∞ (fun x => e (g x : E)) s :=
      e.contDiff.contMDiff.comp_contMDiffOn hval
    constructor
    · simpa [Function.comp_def] using
        (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contMDiff.comp_contMDiffOn hpair
    · simpa [Function.comp_def] using
        (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contMDiff.comp_contMDiffOn hpair
  · rintro ⟨h₁, h₂⟩
    intro x hx
    let U : TopologicalSpace.Opens X := ⟨s, hs⟩
    have hpair : ContMDiffOn J 𝓘(ℝ, ℂ × ℂ) ∞ (fun y => e (g y : E)) s :=
      h₁.prodMk_space h₂
    have hvalOn : ContMDiffOn J 𝓘(ℝ, E) ∞ (fun y => (g y : E)) s := by
      have h := e.symm.contDiff.contMDiff.comp_contMDiffOn hpair
      simpa [Function.comp_def] using h
    have hval : ContMDiff J 𝓘(ℝ, E) ∞ (fun y : U => (g y : E)) := fun y =>
      contMDiffAt_subtype_iff.mpr ((hvalOn (y : X) y.2).contMDiffAt (hs.mem_nhds y.2))
    have hg : ContMDiff J (𝓡 3) ∞ (fun y : U => g y) :=
      ContMDiff.codRestrict_sphere (n := 3) hval (fun y => (g y).2)
    exact (contMDiffAt_subtype_iff.mp (hg ⟨x, hx⟩)).contMDiffWithinAt

end DifferentialGeometry.Topology.ThreeManifold
