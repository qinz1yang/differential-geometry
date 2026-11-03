module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

set_option autoImplicit false

open Set Filter

namespace DifferentialGeometry.Analysis

open scoped Manifold ContDiff Topology

theorem exists_contDiff_approx_eqOn_of_isClosed_of_isCompact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : Continuous g) {U : Set E} (hU : IsOpen U) (hgU : ContDiffOn ℝ ∞ g U)
    {P C N : Set E} (hP : IsClosed P) (hPU : P ⊆ U) (hC : IsCompact C) (hN : IsOpen N)
    (hCN : C ⊆ N) {η : ℝ} (heta : 0 < η) :
    ∃ g' : E → F, Continuous g' ∧
      (∃ W : Set E, IsOpen W ∧ C ⊆ W ∧ ContDiffOn ℝ ∞ g' (U ∪ W)) ∧
      (∀ z ∈ P, g' z = g z) ∧ (∀ z, z ∉ N → g' z = g z) ∧ ∀ z, ‖g' z - g z‖ < η := by
  classical
  obtain ⟨h, hh⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (𝓘(ℝ, E)) (n := (⊤ : ℕ∞))
    (t := fun z => Metric.ball (g z) η) (fun z => convex_ball _ _)
    (fun z => ⟨g z, (hg.continuousAt.eventually (Metric.ball_mem_nhds (g z) heta)).mono
      fun y hy => by simpa [Metric.mem_ball, dist_comm] using hy⟩)
  have hhs : ContDiff ℝ ∞ (h : E → F) := contMDiff_iff_contDiff.1 h.contMDiff
  have hK : IsClosed (C \ U) := (hC.diff hU).isClosed
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E))
    (n := (⊤ : ℕ∞)) (s := C \ U) (t := N ∩ Pᶜ) hK
    (by
      rw [(hN.inter hP.isOpen_compl).interior_eq]
      exact fun z hz => ⟨hCN hz.1, fun hzP => hz.2 (hPU hzP)⟩)
  obtain ⟨O, hO, hKO, hOχ⟩ := mem_nhdsSet_iff_exists.1 hχ1
  have hχs : ContDiff ℝ ∞ (χ : E → ℝ) := contMDiff_iff_contDiff.1 χ.contMDiff
  refine ⟨fun z => g z + χ z • (h z - g z), ?_, ⟨U ∪ O, hU.union hO, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact hg.add (hχs.continuous.smul (hhs.continuous.sub hg))
  · intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · exact Or.inr (hKO ⟨hz, hzU⟩)
  · intro z hz
    apply ContDiffAt.contDiffWithinAt
    have hz' : z ∈ U ∨ z ∈ O := by
      rcases hz with hz | hz | hz
      · exact Or.inl hz
      · exact Or.inl hz
      · exact Or.inr hz
    rcases hz' with hz | hz
    · have hgz : ContDiffAt ℝ ∞ g z := hgU.contDiffAt (hU.mem_nhds hz)
      exact hgz.add (hχs.contDiffAt.smul (hhs.contDiffAt.sub hgz))
    · refine hhs.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hz] with y hy
      have : χ y = 1 := hOχ hy
      simp [this]
  · intro z hz
    have : χ z = 0 := hχ0 z (fun hz' => hz'.2 hz)
    simp [this]
  · intro z hz
    have : χ z = 0 := hχ0 z (fun hz' => hz hz'.1)
    simp [this]
  · intro z
    have h1 : ‖h z - g z‖ < η := by
      have := hh z
      rwa [Metric.mem_ball, dist_eq_norm] at this
    have h2 : |χ z| ≤ 1 := abs_le.2 ⟨by linarith [(hχI z).1], (hχI z).2⟩
    calc ‖g z + χ z • (h z - g z) - g z‖ = |χ z| * ‖h z - g z‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖h z - g z‖ := by gcongr
      _ < η := by rwa [one_mul]

end DifferentialGeometry.Analysis
