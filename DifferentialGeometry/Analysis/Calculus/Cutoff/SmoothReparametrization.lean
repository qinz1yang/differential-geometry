module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Clamp.Smooth
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

noncomputable section

open Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

omit [IsManifold I ∞ N] in
theorem exists_contMDiff_reparametrization
    {f : ℝ → N} {K : Set ℝ} {a b : ℝ}
    (hK : IsOpen K) (hab : a < b) (hseg : Set.Icc a b ⊆ K)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ f K) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s, ρ s ∈ K) ∧
      Set.EqOn ρ id (Set.Icc a b) ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (f ∘ ρ) ∧
      Set.EqOn (f ∘ ρ) f (Set.Icc a b) := by
  obtain ⟨ρ, lo, hi, hlo, hhi, hρ, hρ_id, hρ_deriv, hρ_range⟩ :=
    exists_smooth_time_clamp_range_subset hK hab hseg
  have hρMD : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ρ :=
    contMDiff_iff_contDiff.mpr hρ
  refine ⟨ρ, hρ, hρ_range, ?_, ?_, ?_⟩
  · intro s hs
    exact hρ_id ⟨hlo.le.trans hs.1, hs.2.trans hhi.le⟩
  · rw [← contMDiffOn_univ]
    exact hf.comp hρMD.contMDiffOn (fun s _ => hρ_range s)
  · intro s hs
    exact congrArg f (hρ_id ⟨hlo.le.trans hs.1, hs.2.trans hhi.le⟩)

end DifferentialGeometry
