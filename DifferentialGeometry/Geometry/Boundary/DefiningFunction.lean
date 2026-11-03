module

public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

noncomputable section
open Set Metric Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry

private theorem buffered_image_geometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : OpenPartialHomeomorph E E) {R : ℝ} (hR : 1 < R)
    (hsource : e.source = ball (0 : E) R) :
    IsCompact (e '' closedBall (0 : E) 1) ∧
      closure (e '' ball (0 : E) 1) = e '' closedBall (0 : E) 1 ∧
      frontier (e '' ball (0 : E) 1) = e '' sphere (0 : E) 1 ∧
      e '' closedBall (0 : E) 1 ⊆ e.target ∧
      e '' sphere (0 : E) 1 ⊆ e.target := by
  have hclosed : closedBall (0 : E) 1 ⊆ e.source := by
    rw [hsource]
    exact closedBall_subset_ball hR
  have hball : ball (0 : E) 1 ⊆ e.source := ball_subset_closedBall.trans hclosed
  have hsphere : sphere (0 : E) 1 ⊆ e.source := sphere_subset_closedBall.trans hclosed
  have hcompact : IsCompact (e '' closedBall (0 : E) 1) :=
    (isCompact_closedBall (0 : E) 1).image_of_continuousOn (e.continuousOn.mono hclosed)
  have htarget : e '' closedBall (0 : E) 1 ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hclosed hx)
  have hclsub : closure (e '' ball (0 : E) 1) ⊆ e '' closedBall (0 : E) 1 :=
    closure_minimal (image_mono ball_subset_closedBall) hcompact.isClosed
  have himage : e.IsImage (ball (0 : E) 1) (e '' ball (0 : E) 1) := by
    intro x hx
    constructor
    · rintro ⟨y, hy, heq⟩
      have hyx := e.injOn (hball hy) hx heq
      simpa only [hyx] using hy
    · intro h
      exact mem_image_of_mem e h
  have hclosure : closure (e '' ball (0 : E) 1) = e '' closedBall (0 : E) 1 := by
    have h := himage.closure.image_eq
    rw [closure_ball (0 : E) one_ne_zero,
      inter_eq_right.mpr hclosed, inter_eq_right.mpr (hclsub.trans htarget)] at h
    exact h.symm
  have hfrontier : frontier (e '' ball (0 : E) 1) = e '' sphere (0 : E) 1 := by
    have h := himage.frontier.image_eq
    have hfsub : frontier (e '' ball (0 : E) 1) ⊆ e.target :=
      frontier_subset_closure.trans (hclsub.trans htarget)
    rw [frontier_ball (0 : E) one_ne_zero, inter_eq_right.mpr hsphere,
      inter_eq_right.mpr hfsub] at h
    exact h.symm
  exact ⟨hcompact, hclosure, hfrontier, htarget,
    (image_mono sphere_subset_closedBall).trans htarget⟩

theorem boundaryDefiningFunction_comp_openPartialHomeomorph {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph E E) {R : ℝ} (hR : 1 < R)
    (hsource : e.source = Metric.ball 0 R)
    (he : ContDiffOn ℝ 1 e e.source)
    (hei : ContDiffOn ℝ 1 e.symm e.target) :
    ContDiffOn ℝ 1 (fun y => ‖e.symm y‖ ^ 2 - 1) e.target ∧
      (∀ y ∈ closure (e '' Metric.ball 0 1), ‖e.symm y‖ ^ 2 - 1 ≤ 0) ∧
      (∀ y ∈ frontier (e '' Metric.ball 0 1),
        ‖e.symm y‖ ^ 2 - 1 = 0 ∧
          fderiv ℝ (fun y => ‖e.symm y‖ ^ 2 - 1) y ≠ 0) := by
  let g : E → ℝ := fun y => ‖e.symm y‖ ^ 2 - 1
  have hgs : ContDiffOn ℝ 1 g e.target :=
    (ContDiffOn.norm_sq (𝕜 := ℝ) hei).sub contDiffOn_const
  have hclosed : closedBall (0 : E) 1 ⊆ e.source := by
    rw [hsource]
    exact closedBall_subset_ball hR
  obtain ⟨_, hclosure, hfrontier, _, _⟩ := buffered_image_geometry e hR hsource
  refine ⟨hgs, ?_, ?_⟩
  · intro y hy
    rw [hclosure] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [e.left_inv (hclosed hx)]
    have hxnorm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    nlinarith [norm_nonneg x]
  · intro y hy
    rw [hfrontier] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hxs : x ∈ e.source := hclosed (sphere_subset_closedBall hx)
    have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    constructor
    · rw [e.left_inv hxs, hxnorm]
      norm_num
    · intro hzero
      have hdg : DifferentiableAt ℝ g (e x) :=
        (hgs.contDiffAt (e.open_target.mem_nhds (e.map_source hxs))).differentiableAt (by simp)
      have hde : DifferentiableAt ℝ e x :=
        (he.contDiffAt (e.open_source.mem_nhds hxs)).differentiableAt (by simp)
      have hgerm : g ∘ e =ᶠ[𝓝 x] (fun z : E => ‖z‖ ^ 2 - 1) := by
        filter_upwards [e.open_source.mem_nhds hxs] with z hz
        simp only [Function.comp_apply, g, e.left_inv hz]
      have hchain := fderiv_comp x hdg hde
      change fderiv ℝ (g ∘ e) x = _ at hchain
      have hrad : HasFDerivAt (fun z : E => ‖z‖ ^ 2 - 1) ((2 : ℕ) • innerSL ℝ x) x :=
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
      rw [hgerm.fderiv_eq, hrad.fderiv] at hchain
      change fderiv ℝ g (e x) = 0 at hzero
      rw [hzero, ContinuousLinearMap.zero_comp] at hchain
      have hv := congrArg (fun L : E →L[ℝ] ℝ => L x) hchain
      simp only [two_smul, _root_.add_apply, _root_.zero_apply] at hv
      change inner ℝ x x + inner ℝ x x = 0 at hv
      rw [real_inner_self_eq_norm_sq, hxnorm] at hv
      norm_num at hv

end DifferentialGeometry.Geometry
