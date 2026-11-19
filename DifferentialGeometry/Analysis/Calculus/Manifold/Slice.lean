module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem hasDerivAt_slice {G : M × ℝ → ℝ} {W : Set M} (hW : IsOpen W)
    (hG : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G (W ×ˢ univ))
    {b : M} (hb : b ∈ W) (t : ℝ) :
    HasDerivAt (fun s => G (b, s)) (deriv (fun s => G (b, s)) t) t := by
  have h1 : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G (b, t) :=
    hG.contMDiffAt ((hW.prod isOpen_univ).mem_nhds ⟨hb, mem_univ _⟩)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => G (b, s)) t :=
    h1.comp t (contMDiffAt_const.prodMk contMDiffAt_id)
  exact ((contMDiffAt_iff_contDiffAt.mp h2).differentiableAt (by simp)).hasDerivAt

theorem continuous_slice {G : M × ℝ → ℝ} {W : Set M} (hW : IsOpen W)
    (hG : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G (W ×ˢ univ))
    {b : M} (hb : b ∈ W) : Continuous fun s => G (b, s) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_slice hW hG hb t).continuousAt

end DifferentialGeometry.Analysis
