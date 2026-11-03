module

public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Topology.Constructions

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology.Planar

theorem exists_open_side_frontier_eq_real_of_localDiffeomorph_on_open
    (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source)
    (heInv : ContDiffOn ℝ ∞ e.symm e.target)
    {O : Set ℂ} (hO : IsOpen O) (hOt : O ⊆ e.target)
    (h0 : (0 : ℂ) ∈ e.source) (he0 : e 0 ∈ O) :
    let S := O ∩ e '' (e.source ∩ {z : ℂ | 0 < z.im})
    IsOpen S ∧ S ⊆ O ∧ S.Nonempty ∧
      e 0 ∈ closure S ∩ closure (interior Sᶜ) ∧
      O ∩ frontier S = {y | y ∈ O ∧ (e.symm y).im = 0} ∧
      ∀ y ∈ O ∩ frontier S, ∃ τ : ℂ,
        HasDerivAt (fun t : ℝ => e (((e.symm y).re + t : ℝ) : ℂ)) τ 0 ∧
        τ ≠ 0 ∧ e (((e.symm y).re : ℝ) : ℂ) = y ∧
        ∀ᶠ t in 𝓝 0,
          e (((e.symm y).re + t : ℝ) : ℂ) ∈ O ∩ frontier S := by
  let U : Set ℂ := {z | 0 < z.im}
  let V : Set ℂ := {z | z.im < 0}
  let T : Set ℂ := e '' (e.source ∩ U)
  let N : Set ℂ := e '' (e.source ∩ V)
  let S : Set ℂ := O ∩ T
  have himage (W : Set ℂ) : e.IsImage W (e '' (e.source ∩ W)) := by
    intro z hz
    rw [e.image_source_inter_eq']
    simp only [mem_inter_iff, mem_preimage, e.map_source hz, e.left_inv hz, true_and]
  have hTimage : e.IsImage U T := himage U
  have hNimage : e.IsImage V N := himage V
  have hT : IsOpen T :=
    e.isOpen_image_source_inter (isOpen_lt continuous_const Complex.continuous_im)
  have hN : IsOpen N :=
    e.isOpen_image_source_inter (isOpen_lt Complex.continuous_im continuous_const)
  have hS : IsOpen S := hO.inter hT
  have h0U : (0 : ℂ) ∈ closure U := by
    simp only [U, Complex.closure_setOfPred_lt_im, mem_ofPred_eq, Complex.zero_im,
      le_refl]
  have h0V : (0 : ℂ) ∈ closure V := by
    simp only [V, Complex.closure_setOfPred_im_lt, mem_ofPred_eq, Complex.zero_im,
      le_refl]
  have h0T : e 0 ∈ closure T := (hTimage.closure.apply_mem_iff h0).mpr h0U
  have h0N : e 0 ∈ closure N := (hNimage.closure.apply_mem_iff h0).mpr h0V
  have h0S : e 0 ∈ closure S := hO.inter_closure ⟨he0, h0T⟩
  have hNc : N ⊆ Sᶜ := by
    rintro y ⟨z, ⟨hz, hzV⟩, rfl⟩ hyS
    have hzU : z ∈ U := (hTimage.apply_mem_iff hz).mp hyS.2
    change z.im < 0 at hzV
    change 0 < z.im at hzU
    exact lt_asymm hzV hzU
  have h0Other : e 0 ∈ closure (interior Sᶜ) :=
    closure_mono (interior_maximal hNc hN) h0N
  have hST : O ∩ frontier S = O ∩ frontier T := by
    simpa only [S, inter_comm] using (frontier_inter_open_inter (s := T) hO)
  have hfront : O ∩ frontier S = {y | y ∈ O ∧ (e.symm y).im = 0} := by
    rw [hST]
    ext y
    by_cases hy : y ∈ O
    · simp only [mem_inter_iff, mem_ofPred_eq, hy, true_and]
      simpa only [U, Complex.frontier_setOfPred_lt_im, mem_ofPred_eq] using
        (hTimage.frontier.symm_apply_mem_iff (hOt hy)).symm
    · simp only [mem_inter_iff, mem_ofPred_eq, hy, false_and]
  refine ⟨hS, inter_subset_left, closure_nonempty_iff.mp ⟨e 0, h0S⟩,
    ⟨h0S, h0Other⟩, hfront, ?_⟩
  intro y hy
  have hyO : y ∈ O := hy.1
  have hyim : (e.symm y).im = 0 := by
    have hy' := hy
    rw [hfront] at hy'
    exact hy'.2
  have hxreal : ((e.symm y).re : ℂ) = e.symm y := by
    apply Complex.ext
    · rfl
    · exact hyim.symm
  let l : ℝ → ℂ := fun t => (((e.symm y).re + t : ℝ) : ℂ)
  let γ : ℝ → ℂ := fun t => e (l t)
  have hl : HasDerivAt l (1 : ℂ) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add (e.symm y).re).ofReal_comp
  have hl0 : l 0 = e.symm y := by
    simpa only [l, add_zero] using hxreal
  have hlsource : l 0 ∈ e.source := by
    rw [hl0]
    exact e.map_target (hOt hyO)
  have hdE : DifferentiableAt ℝ e (l 0) :=
    (he.contDiffAt (e.open_source.mem_nhds hlsource)).differentiableAt (by simp)
  let τ : ℂ := fderiv ℝ e (l 0) 1
  have hγ : HasDerivAt γ τ 0 := hdE.hasFDerivAt.comp_hasDerivAt 0 hl
  have hγ0 : γ 0 = y := by
    change e (l 0) = y
    rw [hl0, e.right_inv (hOt hyO)]
  have hdInv : DifferentiableAt ℝ e.symm y :=
    (heInv.contDiffAt (e.open_target.mem_nhds (hOt hyO))).differentiableAt (by simp)
  have hback : HasDerivAt (e.symm ∘ γ) (fderiv ℝ e.symm y τ) 0 :=
    hdInv.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hls : ∀ᶠ t in 𝓝 0, l t ∈ e.source :=
    hl.continuousAt.eventually (e.open_source.mem_nhds hlsource)
  have hbackEq : l =ᶠ[𝓝 0] e.symm ∘ γ := by
    filter_upwards [hls] with t ht
    exact (e.left_inv ht).symm
  have hleft : HasDerivAt l (fderiv ℝ e.symm y τ) 0 :=
    hback.congr_of_eventuallyEq hbackEq
  have hτ : τ ≠ 0 := by
    intro hτ0
    have hderiv := hleft.unique hl
    rw [hτ0, map_zero] at hderiv
    exact zero_ne_one hderiv
  have hγO : ∀ᶠ t in 𝓝 0, γ t ∈ O :=
    hγ.continuousAt.eventually (by rw [hγ0]; exact hO.mem_nhds hyO)
  refine ⟨τ, hγ, hτ, ?_, ?_⟩
  · simpa only [γ, l, add_zero] using hγ0
  · filter_upwards [hls, hγO] with t ht htO
    rw [hfront]
    refine ⟨htO, ?_⟩
    change (e.symm (e (l t))).im = 0
    rw [e.left_inv ht]
    exact Complex.ofReal_im _

theorem exists_open_side_frontier_eq_real_of_localDiffeomorph_of_subset
    (e : OpenPartialHomeomorph ℂ ℂ) (he : ContDiffOn ℝ ∞ e e.source)
    (heInv : ContDiffOn ℝ ∞ e.symm e.target) (h0 : (0 : ℂ) ∈ e.source)
    {O0 : Set ℂ} (hO0 : IsOpen O0) (he0 : e 0 ∈ O0) :
    ∃ O : Set ℂ, IsOpen O ∧ e 0 ∈ O ∧ O ⊆ O0 ∧ O ⊆ e.target ∧
      let S := O ∩ e '' (e.source ∩ {z : ℂ | 0 < z.im})
      IsOpen S ∧ S ⊆ O ∧ S.Nonempty ∧
      e 0 ∈ closure S ∩ closure (interior Sᶜ) ∧
      O ∩ frontier S = {y | y ∈ O ∧ (e.symm y).im = 0} ∧
      ∀ y ∈ O ∩ frontier S, ∃ τ : ℂ,
        HasDerivAt (fun t : ℝ => e (((e.symm y).re + t : ℝ) : ℂ)) τ 0 ∧
        τ ≠ 0 ∧ e (((e.symm y).re : ℝ) : ℂ) = y ∧
        ∀ᶠ t in 𝓝 0,
          e (((e.symm y).re + t : ℝ) : ℂ) ∈ O ∩ frontier S := by
  let O : Set ℂ := O0 ∩ e.target
  have hO : IsOpen O := hO0.inter e.open_target
  have he0O : e 0 ∈ O := ⟨he0, e.map_source h0⟩
  have hOt : O ⊆ e.target := inter_subset_right
  obtain ⟨hS, hSO, hSne, hclosure, hfront, hcurve⟩ :=
    exists_open_side_frontier_eq_real_of_localDiffeomorph_on_open e he heInv hO hOt h0 he0O
  exact ⟨O, hO, he0O, inter_subset_left, hOt, hS, hSO, hSne, hclosure, hfront, hcurve⟩

theorem exists_open_side_frontier_eq_real_of_localDiffeomorph
    (e : OpenPartialHomeomorph ℂ ℂ) (he : ContDiffOn ℝ ∞ e e.source)
    (heInv : ContDiffOn ℝ ∞ e.symm e.target) (h0 : (0 : ℂ) ∈ e.source) :
    ∃ O : Set ℂ, IsOpen O ∧ e 0 ∈ O ∧ O ⊆ e.target ∧
      let S := O ∩ e '' (e.source ∩ {z : ℂ | 0 < z.im})
      IsOpen S ∧ S ⊆ O ∧ S.Nonempty ∧
      e 0 ∈ closure S ∩ closure (interior Sᶜ) ∧
      O ∩ frontier S = {y | y ∈ O ∧ (e.symm y).im = 0} ∧
      ∀ y ∈ O ∩ frontier S, ∃ τ : ℂ,
        HasDerivAt (fun t : ℝ => e (((e.symm y).re + t : ℝ) : ℂ)) τ 0 ∧
        τ ≠ 0 ∧ e (((e.symm y).re : ℝ) : ℂ) = y ∧
        ∀ᶠ t in 𝓝 0,
          e (((e.symm y).re + t : ℝ) : ℂ) ∈ O ∩ frontier S := by
  obtain ⟨O, hO, he0O, -, hOt, hS, hSO, hSne, hclosure, hfront, hcurve⟩ :=
    exists_open_side_frontier_eq_real_of_localDiffeomorph_of_subset e he heInv h0
      isOpen_univ (mem_univ _)
  exact ⟨O, hO, he0O, hOt, hS, hSO, hSne, hclosure, hfront, hcurve⟩

end DifferentialGeometry.Topology.Planar
