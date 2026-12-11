module

public import Mathlib.Topology.Instances.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import DifferentialGeometry.Analysis.Calculus.Inverse.SmoothLocalInverse

public section

noncomputable section

open Set Filter

open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem range_fderiv_le_of_coincident_germ_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : ℂ → E} {s : Set ℂ} (hs : IsOpen s) (hX : ContDiffOn ℝ ∞ X s)
    {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s) (hvalue : X a = X b)
    (hDb : Function.Injective (fderiv ℝ X b))
    {α β : ℕ → ℂ} (hα : Tendsto α atTop (𝓝 a)) (hβ : Tendsto β atTop (𝓝 b))
    (hgerm : ∀ᶠ n in atTop, Filter.map X (𝓝 (α n)) = Filter.map X (𝓝 (β n))) :
    LinearMap.range (fderiv ℝ X a).toLinearMap ≤
      LinearMap.range (fderiv ℝ X b).toLinearMap := by
  obtain ⟨r, U, V, hU, hUb, hV, hbV, _hVs, hr, hleft, hrb⟩ :=
    exists_smooth_local_leftInverse hs hX hb hDb
  have hra : r (X a) = b := by rw [hvalue]; exact hrb
  have hXa : ContDiffAt ℝ ∞ X a := hX.contDiffAt (hs.mem_nhds ha)
  have : ContDiffAt ℝ ∞ X b := hX.contDiffAt (hs.mem_nhds hb)
  have hraSmooth : ContDiffAt ℝ ∞ r (X a) := by
    rw [hvalue]
    exact hr.contDiffAt (hU.mem_nhds hUb)
  have hXr : ContDiffAt ℝ ∞ X (r (X a)) := by rwa [hra]
  let G : ℂ → E := X ∘ r ∘ X
  have hG : ContDiffAt ℝ ∞ G a := hXr.comp a (hraSmooth.comp a hXa)
  have hevent : ∀ᶠ n in atTop, fderiv ℝ G (α n) = fderiv ℝ X (α n) := by
    filter_upwards [hβ.eventually (hV.mem_nhds hbV), hgerm] with n hn hgn
    have hfix : {y : E | X (r y) = y} ∈ Filter.map X (𝓝 (β n)) := by
      apply Filter.mem_map.mpr
      apply Filter.mem_of_superset (hV.mem_nhds hn)
      intro z hz
      change X (r (X z)) = X z
      rw [hleft z hz]
    rw [← hgn] at hfix
    have heq : G =ᶠ[𝓝 (α n)] X := Filter.mem_map.mp hfix
    exact heq.fderiv_eq
  have hDGa : ContinuousAt (fderiv ℝ G) a :=
    (hG.fderiv_right (m := 0) (by simp)).continuousAt
  have hDXa : ContinuousAt (fderiv ℝ X) a :=
    (hXa.fderiv_right (m := 0) (by simp)).continuousAt
  have hD : fderiv ℝ G a = fderiv ℝ X a :=
    tendsto_nhds_unique (hDGa.tendsto.comp hα)
      ((hDXa.tendsto.comp hα).congr' (Filter.EventuallyEq.symm hevent))
  have hchain := (hXr.differentiableAt (by simp)).hasFDerivAt.comp a
    ((hraSmooth.differentiableAt (by simp)).hasFDerivAt.comp a
      (hXa.differentiableAt (by simp)).hasFDerivAt)
  have hfactor : fderiv ℝ X a = (fderiv ℝ X b).comp
      ((fderiv ℝ r (X a)).comp (fderiv ℝ X a)) := by
    exact hD.symm.trans (by simpa only [G, hra] using hchain.fderiv)
  rintro v ⟨z, rfl⟩
  refine ⟨fderiv ℝ r (X a) (fderiv ℝ X a z), ?_⟩
  exact (congrArg (fun L : ℂ →L[ℝ] E => L z) hfactor).symm

end DifferentialGeometry.Analysis
