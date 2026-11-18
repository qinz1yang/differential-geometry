module

public import DifferentialGeometry.Analysis.Calculus.CutoffExtension

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

theorem exists_regular_extension_agree
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ I.interior M)
    (f : M → ℝ) (c : ℝ) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hreg : ∀ x ∈ U, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (hK : IsCompact {x | x ∈ U ∧ f x ≤ c}) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ x, F x = c → mfderiv I 𝓘(ℝ, ℝ) F x ≠ 0) ∧
      (∀ x, F x = c → x ∈ I.interior M) ∧
      (∀ x, F x ≤ c ↔ (x ∈ U ∧ f x ≤ c)) ∧
      (∀ x, F x = c ↔ (x ∈ U ∧ f x = c)) ∧
      ∀ x, x ∈ U → f x ≤ c → F =ᶠ[𝓝 x] f := by
  obtain ⟨F, hFs, hregF, hle, hFK⟩ :=
    DifferentialGeometry.Analysis.exists_contMDiff_regularLevel_extension
      (I := I) U hU f c hf hreg hK
  refine ⟨F, hFs, hregF, ?_, hle, ?_, hFK⟩
  · intro x hx
    exact hU ((hle x).mp hx.le).1
  · intro x
    constructor
    · intro hx
      obtain ⟨hxU, hfxle⟩ := (hle x).mp hx.le
      exact ⟨hxU, (hFK x hxU hfxle).self_of_nhds.symm.trans hx⟩
    · rintro ⟨hxU, hfxc⟩
      exact (hFK x hxU hfxc.le).self_of_nhds.trans hfxc

end DifferentialGeometry.Topology
