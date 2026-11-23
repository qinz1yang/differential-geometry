module

public import DifferentialGeometry.Topology.Manifold.OpenSubtype

@[expose] public section

set_option autoImplicit false
noncomputable section

open Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem mfderiv_ne_zero_of_surjective_comp
    {EU HU U : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU]
    [TopologicalSpace HU] {J : ModelWithCorners ℝ EU HU}
    [TopologicalSpace U] [ChartedSpace HU U]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {e : U → M} {u : U} (he : ContMDiffAt J I ∞ e u)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hs : Surjective (mfderiv J 𝓘(ℝ, ℝ) (fun v : U => f (e v)) u)) :
    mfderiv I 𝓘(ℝ, ℝ) f (e u) ≠ 0 := by
  intro h0
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hcomp : mfderiv J 𝓘(ℝ, ℝ) (fun v : U => f (e v)) u =
      (mfderiv I 𝓘(ℝ, ℝ) f (e u)).comp (mfderiv J I e u) :=
    mfderiv_comp u (hf.mdifferentiableAt hn) (he.mdifferentiableAt hn)
  have hL : mfderiv J 𝓘(ℝ, ℝ) (fun v : U => f (e v)) u = 0 := by
    rw [hcomp, h0, ContinuousLinearMap.zero_comp]
  exact
    letI : Nontrivial (TangentSpace (𝓘(ℝ, ℝ)) (f (e u))) :=
      inferInstanceAs (Nontrivial ℝ)
    (LinearMap.ne_zero_of_surjective hs) (by
      ext x
      exact congrArg (fun g : TangentSpace J u →L[ℝ]
          TangentSpace (𝓘(ℝ, ℝ)) (f (e u)) => g x) hL)

theorem mfderiv_ne_zero_of_surjective_restrict_open
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {U : TopologicalSpace.Opens M} (f : M → ℝ) (u : U)
    (hs : Surjective (mfderiv I 𝓘(ℝ, ℝ) (fun v : U => f v) u)) :
    mfderiv I 𝓘(ℝ, ℝ) f u.1 ≠ 0 := by
  have hL : mfderiv I 𝓘(ℝ, ℝ) (fun v : U => f v) u ≠ 0 := by
    intro hL0
    exact
      letI : Nontrivial (TangentSpace (𝓘(ℝ, ℝ)) (f u.1)) :=
        inferInstanceAs (Nontrivial ℝ)
      (LinearMap.ne_zero_of_surjective hs) (by
        ext x
        exact congrArg (fun g : TangentSpace I u →L[ℝ]
            TangentSpace (𝓘(ℝ, ℝ)) (f u.1) => g x) hL0)
  rwa [DifferentialGeometry.mfderiv_restrict_open (I := I) f U u] at hL

end DifferentialGeometry.Topology.Manifold
