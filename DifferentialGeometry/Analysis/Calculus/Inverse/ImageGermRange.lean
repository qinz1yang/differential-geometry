module

public import DifferentialGeometry.Analysis.Calculus.Inverse.SmoothLocalInverse

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter

open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem range_fderiv_le_of_image_germ_eq {X Y E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : X → E} {g : Y → E} {s : Set X} {t : Set Y}
    (hs : IsOpen s) (ht : IsOpen t)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g t)
    {a : X} {b : Y} (ha : a ∈ s) (hb : b ∈ t) (hvalue : f a = g b)
    (hinj : Function.Injective (fderiv ℝ g b))
    {α : ℕ → X} {β : ℕ → Y} (hα : Tendsto α atTop (𝓝 a)) (hβ : Tendsto β atTop (𝓝 b))
    (hgerm : ∀ᶠ n in atTop, Filter.map f (𝓝 (α n)) = Filter.map g (𝓝 (β n))) :
    LinearMap.range (fderiv ℝ f a).toLinearMap ≤
      LinearMap.range (fderiv ℝ g b).toLinearMap := by
  obtain ⟨r, U, V, hU, hUb, hV, hbV, _hVs, hr, hleft, hrb⟩ :=
    exists_smooth_local_leftInverse ht hg hb hinj
  have hra : r (f a) = b := by rw [hvalue]; exact hrb
  have hfa : ContDiffAt ℝ ∞ f a := hf.contDiffAt (hs.mem_nhds ha)
  have hgb : ContDiffAt ℝ ∞ g b := hg.contDiffAt (ht.mem_nhds hb)
  have hraSmooth : ContDiffAt ℝ ∞ r (f a) := by
    rw [hvalue]
    exact hr.contDiffAt (hU.mem_nhds hUb)
  have hgr : ContDiffAt ℝ ∞ g (r (f a)) := by rwa [hra]
  let G : X → E := g ∘ r ∘ f
  have hG : ContDiffAt ℝ ∞ G a := hgr.comp a (hraSmooth.comp a hfa)
  have hevent : ∀ᶠ n in atTop, fderiv ℝ G (α n) = fderiv ℝ f (α n) := by
    filter_upwards [hβ.eventually (hV.mem_nhds hbV), hgerm] with n hn hgn
    have hfix : {y : E | g (r y) = y} ∈ Filter.map g (𝓝 (β n)) := by
      apply Filter.mem_map.mpr
      apply Filter.mem_of_superset (hV.mem_nhds hn)
      intro z hz
      change g (r (g z)) = g z
      rw [hleft z hz]
    rw [← hgn] at hfix
    have heq : G =ᶠ[𝓝 (α n)] f := Filter.mem_map.mp hfix
    exact heq.fderiv_eq
  have hDGa : ContinuousAt (fderiv ℝ G) a :=
    (hG.fderiv_right (m := 0) (by simp)).continuousAt
  have hDfa : ContinuousAt (fderiv ℝ f) a :=
    (hfa.fderiv_right (m := 0) (by simp)).continuousAt
  have hD : fderiv ℝ G a = fderiv ℝ f a :=
    tendsto_nhds_unique (hDGa.tendsto.comp hα)
      ((hDfa.tendsto.comp hα).congr' (Filter.EventuallyEq.symm hevent))
  have hchain := (hgr.differentiableAt (by simp)).hasFDerivAt.comp a
    ((hraSmooth.differentiableAt (by simp)).hasFDerivAt.comp a
      (hfa.differentiableAt (by simp)).hasFDerivAt)
  have hfactor : fderiv ℝ f a = (fderiv ℝ g b).comp
      ((fderiv ℝ r (f a)).comp (fderiv ℝ f a)) := by
    exact hD.symm.trans (by simpa only [G, hra] using hchain.fderiv)
  rintro v ⟨z, rfl⟩
  refine ⟨fderiv ℝ r (f a) (fderiv ℝ f a z), ?_⟩
  exact (congrArg (fun L : X →L[ℝ] E => L z) hfactor).symm

end DifferentialGeometry.Analysis
