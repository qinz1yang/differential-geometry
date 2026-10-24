import DifferentialGeometry.Topology.Manifold.ChartPatch.Interpolation

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

theorem exists_contMDiffOn_eqOn_of_convex_chartInterpolation
    {E F H G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace G N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {n : ℕ∞ω} {A W T : Set M}
    (hA : IsOpen A) (hW : IsOpen W) (hT : IsOpen T)
    {f : M → N} {q : M → F} {χ : M → ℝ}
    (hf : ContMDiffOn I J n f A)
    (hq : ContMDiffOn I 𝓘(ℝ, F) n q (W ∩ T))
    (hχ : ContMDiffOn I 𝓘(ℝ, ℝ) n χ W)
    (hχrange : MapsTo χ W (Icc 0 1))
    (hχA : W ∩ tsupport χ ⊆ A)
    (hχT : W ∩ tsupport (fun x ↦ 1 - χ x) ⊆ T)
    (e : OpenPartialHomeomorph F N)
    (he : ContMDiffOn 𝓘(ℝ, F) J n e e.source)
    (heinv : ContMDiffOn J 𝓘(ℝ, F) n e.symm e.target)
    {D : Set F} (hD : Convex ℝ D) (hDe : D ⊆ e.source)
    (hqD : MapsTo q (W ∩ T) D)
    (hfD : ∀ x ∈ W ∩ T ∩ tsupport χ,
      f x ∈ e.target ∧ e.symm (f x) ∈ D) :
    ∃ g : M → N,
      ContMDiffOn I J n g W ∧
      EqOn g f (W ∩ {x | χ x = 1}) ∧
      EqOn g (e ∘ q) (W ∩ {x | χ x = 0}) ∧
      MapsTo g (W ∩ T) e.target ∧
      (∀ x ∈ W ∩ T,
        g x = e (q x + χ x • (e.symm (f x) - q x))) ∧
      (∀ x ∈ W ∩ T,
        e.symm (g x) = q x + χ x • (e.symm (f x) - q x)) := by
  obtain ⟨g, hg, hχone, hχzero, htarget, hformula, hinverse⟩ :=
    exists_contMDiffOn_supported_chart_interpolation hA hW hT hf hq hχ hχrange
      hχA hχT e he heinv hD hDe hqD hfD
  exact ⟨g, hg, hχone, hχzero, htarget, hformula, hinverse⟩

end DifferentialGeometry.Topology.Manifold
