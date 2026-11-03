module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

noncomputable section

open Bundle Manifold Set Topology Function
open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ G] in
private lemma exists_iteratedFDeriv_uniformBound_of_contDiff_hasCompactSupport
    {F : G → ℝ} (hF : ContDiff ℝ ∞ F) (hF_compact : HasCompactSupport F)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, ∀ y : G,
      ‖iteratedFDeriv ℝ j F y‖ ≤ C := by
  classical
  induction k with
  | zero =>
      have h_iterCont : Continuous (fun y : G => iteratedFDeriv ℝ 0 F y) :=
        hF.continuous_iteratedFDeriv (m := 0) (by exact_mod_cast le_top)
      have h_iter_support : HasCompactSupport (fun y : G => iteratedFDeriv ℝ 0 F y) :=
        hF_compact.iteratedFDeriv (𝕜 := ℝ) 0
      obtain ⟨C, hC⟩ := h_iterCont.bounded_above_of_compact_support h_iter_support
      refine ⟨max C 0, le_max_right _ _, ?_⟩
      intro j hj y
      interval_cases j
      exact (hC y).trans (le_max_left _ _)
  | succ k ih =>
      obtain ⟨C, hC_nn, hC⟩ := ih
      have h_iterCont : Continuous (fun y : G => iteratedFDeriv ℝ (k + 1) F y) :=
        hF.continuous_iteratedFDeriv (m := k + 1) (by exact_mod_cast le_top)
      have h_iter_support : HasCompactSupport (fun y : G => iteratedFDeriv ℝ (k + 1) F y) :=
        hF_compact.iteratedFDeriv (𝕜 := ℝ) (k + 1)
      obtain ⟨D, hD⟩ := h_iterCont.bounded_above_of_compact_support h_iter_support
      refine ⟨max C (max D 0), ?_, ?_⟩
      · exact le_trans hC_nn (le_max_left _ _)
      intro j hj y
      by_cases hjk : j ≤ k
      · exact (hC j hjk y).trans (le_max_left _ _)
      · have hj_eq : j = k + 1 := by omega
        rw [hj_eq]
        refine (hD y).trans ?_
        exact le_trans (le_max_left _ _) (le_max_right _ _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ G] in
theorem exists_contDiff_compactSupport_chartExtension
    (e : OpenPartialHomeomorph M G)
    (he : ContMDiffOn (modelWithCornersSelf ℝ G) I ∞ e.symm e.target)
    {f : M → ℝ} (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ f)
    (hf_compact : HasCompactSupport f) (hsupp : tsupport f ⊆ e.source) :
    ∃ F : G → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ y ∈ e.target, F y = f (e.symm y)) ∧
      (∀ y ∉ e.target, F y = 0) ∧
      (∀ k, ∃ C, 0 ≤ C ∧ ∀ j ≤ k, ∀ y,
        ‖iteratedFDeriv ℝ j F y‖ ≤ C) := by
  classical
  let K : Set G := e '' tsupport f
  let F : G → ℝ := fun y => if y ∈ e.target then f (e.symm y) else 0
  have hK_subset : K ⊆ e.target := by
    rintro y ⟨x, hx, rfl⟩
    exact e.map_source (hsupp hx)
  have hK_compact : IsCompact K :=
    hf_compact.isCompact.image_of_continuousOn (e.continuousOn_toFun.mono hsupp)
  have hF_support : Function.support F ⊆ K := by
    intro y hy
    by_contra hyK
    have hF_zero : F y = 0 := by
      by_cases hyt : y ∈ e.target
      · have hsymm_not : e.symm y ∉ tsupport f := by
          intro hs
          exact hyK ⟨e.symm y, hs, e.right_inv hyt⟩
        have hf_zero : f (e.symm y) = 0 := by
          by_contra hne
          exact hsymm_not (subset_tsupport _ (Function.mem_support.mpr hne))
        simp [F, hyt, hf_zero]
      · simp [F, hyt]
    exact hy hF_zero
  have hF_compact : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hK_compact hF_support
  have hformula : ContMDiffOn (modelWithCornersSelf ℝ G)
      (modelWithCornersSelf ℝ ℝ) ∞ (fun y => f (e.symm y)) e.target :=
    hf.comp_contMDiffOn he
  have hF_smooth : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyK : y ∈ K
    · have hyt : y ∈ e.target := hK_subset hyK
      have hsmoothAt : ContDiffAt ℝ ∞ (fun z => f (e.symm z)) y :=
        hformula.contDiffOn.contDiffAt (e.open_target.mem_nhds hyt)
      exact hsmoothAt.congr_of_eventuallyEq (by
        filter_upwards [e.open_target.mem_nhds hyt] with z hz
        simp [F, hz])
    · have hzero_on : ∀ z ∈ Kᶜ, F z = 0 := by
        intro z hz
        by_cases hzt : z ∈ e.target
        · have hsymm_not : e.symm z ∉ tsupport f := by
            intro hs
            exact hz ⟨e.symm z, hs, e.right_inv hzt⟩
          have hf_zero : f (e.symm z) = 0 := by
            by_contra hne
            exact hsymm_not (subset_tsupport _ (Function.mem_support.mpr hne))
          simp [F, hzt, hf_zero]
        · simp [F, hzt]
      have hcompl_open : IsOpen Kᶜ := hK_compact.isClosed.isOpen_compl
      exact ContDiffAt.congr_of_eventuallyEq
        (f := fun _ : G => (0 : ℝ)) contDiffAt_const (by
          filter_upwards [hcompl_open.mem_nhds hyK] with z hz
          exact hzero_on z hz)
  refine ⟨F, hF_smooth, hF_compact, ?_, ?_, ?_⟩
  · intro y hy
    simp [F, hy]
  · intro y hy
    simp [F, hy]
  · intro k
    exact exists_iteratedFDeriv_uniformBound_of_contDiff_hasCompactSupport
      hF_smooth hF_compact k

end Geometry
end DifferentialGeometry

end
