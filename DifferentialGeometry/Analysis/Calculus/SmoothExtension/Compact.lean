module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

open Filter Set
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_contDiff_compactSupport_extension_on_isCompact
    {n : ℕ∞} {f : E → F} {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ n f U) :
    ∃ g : E → F, ContDiff ℝ n g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝ˢ K] f := by
  obtain ⟨χ, hχsmooth, hχcompact, hχone, hχsupport, _⟩ :=
    exists_mfd_bump (I := 𝓘(ℝ, E)) hK hU hKU
  let g : E → F := fun x => χ x • f x
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) n g := by
    apply contMDiff_of_tsupport
    intro x hx
    have hxχ : x ∈ tsupport χ := (tsupport_smul_subset_left χ f) hx
    have hfx : ContDiffAt ℝ n f x := (hf x (hχsupport hxχ)).contDiffAt
      (hU.mem_nhds (hχsupport hxχ))
    exact (hχsmooth.of_le (by exact_mod_cast le_top)).contMDiffAt.smul hfx.contMDiffAt
  refine ⟨g, contMDiff_iff_contDiff.mp hg, ?_, ?_⟩
  · exact hχcompact.smul_right
  · filter_upwards [hχone] with x hx
    simp only [g, hx, Pi.one_apply, one_smul]

theorem exists_contDiff_eqOn_cthickening
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {φ : E → ℝ} (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ Ω) :
    ∃ δ, 0 < δ ∧ ∃ φExt : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φExt ∧
      Metric.cthickening δ K ⊆ Ω ∧ EqOn φExt φ (Metric.cthickening δ K) := by
  obtain ⟨g, hg_smooth, _hg_compact, hg_eq⟩ :=
    exists_contDiff_compactSupport_extension_on_isCompact hK hΩ hKΩ hφ
  obtain ⟨W, hW_open, hKW, hW_eq⟩ := eventually_nhdsSet_iff_exists.mp hg_eq
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open (hΩ.inter hW_open)
    (fun x hx => ⟨hKΩ hx, hKW hx⟩)
  exact ⟨δ, hδ, g, hg_smooth, fun x hx => (hδU hx).1, fun x hx => hW_eq x (hδU hx).2⟩

end DifferentialGeometry.Analysis
