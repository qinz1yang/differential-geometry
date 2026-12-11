module

public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Analysis.Complex.RiemannMapping.BoundaryModulus
public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.Basic
public import DifferentialGeometry.Geometry.Boundary.DefiningFunction
public import DifferentialGeometry.Geometry.Boundary.StrictExteriorBall
public import DifferentialGeometry.Topology.MetricSpace.FrontierBall
public import DifferentialGeometry.Analysis.Elliptic.Harmonic.GradientEstimate

public section

section

section

noncomputable section

open Set Metric Filter
open scoped Topology ContDiff

namespace Complex

private theorem closed_unit_disk_subset_source
    (e : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hsource : e.source = ball (0 : ℂ) r) :
    closedBall (0 : ℂ) 1 ⊆ e.source := by
  rw [hsource]
  exact closedBall_subset_ball hr

theorem buffered_disk_image_geometry
    (e : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hsource : e.source = ball (0 : ℂ) r) :
    IsOpen (e '' ball (0 : ℂ) 1) ∧
      IsCompact (e '' closedBall (0 : ℂ) 1) ∧
      closure (e '' ball (0 : ℂ) 1) = e '' closedBall (0 : ℂ) 1 ∧
      frontier (e '' ball (0 : ℂ) 1) = e '' sphere (0 : ℂ) 1 ∧
      e '' closedBall (0 : ℂ) 1 ⊆ e.target ∧
      e '' sphere (0 : ℂ) 1 ⊆ e.target ∧
      Bornology.IsBounded (e '' ball (0 : ℂ) 1) := by
  have hclosed := closed_unit_disk_subset_source e hr hsource
  have hball : ball (0 : ℂ) 1 ⊆ e.source := ball_subset_closedBall.trans hclosed
  have hsphere : sphere (0 : ℂ) 1 ⊆ e.source := sphere_subset_closedBall.trans hclosed
  have hcompact : IsCompact (e '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (e.continuousOn.mono hclosed)
  have htarget : e '' closedBall (0 : ℂ) 1 ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hclosed hx)
  have hclsub : closure (e '' ball (0 : ℂ) 1) ⊆ e '' closedBall (0 : ℂ) 1 :=
    closure_minimal (image_mono ball_subset_closedBall) hcompact.isClosed
  have himage : e.IsImage (ball (0 : ℂ) 1) (e '' ball (0 : ℂ) 1) := by
    intro x hx
    constructor
    · rintro ⟨y, hy, heq⟩
      have hyx := e.injOn (hball hy) hx heq
      simpa only [hyx] using hy
    · intro h
      exact mem_image_of_mem e h
  have hclosure : closure (e '' ball (0 : ℂ) 1) = e '' closedBall (0 : ℂ) 1 := by
    have h := himage.closure.image_eq
    rw [closure_ball (0 : ℂ) one_ne_zero,
      inter_eq_right.mpr hclosed, inter_eq_right.mpr (hclsub.trans htarget)] at h
    exact h.symm
  have hfrontier : frontier (e '' ball (0 : ℂ) 1) = e '' sphere (0 : ℂ) 1 := by
    have h := himage.frontier.image_eq
    have hfsub : frontier (e '' ball (0 : ℂ) 1) ⊆ e.target :=
      frontier_subset_closure.trans (hclsub.trans htarget)
    rw [frontier_ball (0 : ℂ) one_ne_zero, inter_eq_right.mpr hsphere,
      inter_eq_right.mpr hfsub] at h
    exact h.symm
  refine ⟨e.isOpen_image_of_subset_source isOpen_ball hball, hcompact, hclosure,
    hfrontier, htarget, ?_, ?_⟩
  · exact (image_mono sphere_subset_closedBall).trans htarget
  · exact hcompact.isBounded.subset (image_mono ball_subset_closedBall)

theorem buffered_disk_image_defining_function
    (e : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hsource : e.source = ball (0 : ℂ) r)
    (he : ContDiffOn ℝ ∞ e e.source) (hinv : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (fun y => ‖e.symm y‖ ^ 2 - 1) e.target ∧
      (∀ y ∈ closure (e '' ball (0 : ℂ) 1), ‖e.symm y‖ ^ 2 - 1 ≤ 0) ∧
      ∀ y ∈ frontier (e '' ball (0 : ℂ) 1),
        ‖e.symm y‖ ^ 2 - 1 = 0 ∧
          fderiv ℝ (fun z => ‖e.symm z‖ ^ 2 - 1) y ≠ 0 := by
  have h := DifferentialGeometry.Geometry.boundaryDefiningFunction_comp_openPartialHomeomorph
    e hr hsource (he.of_le (by simp)) (hinv.of_le (by simp))
  exact ⟨(ContDiffOn.norm_sq (𝕜 := ℝ) hinv).sub contDiffOn_const, h.2.1, h.2.2⟩

end Complex

end

end

section

noncomputable section

open Set Metric Filter
open scoped Topology ContDiff NNReal

namespace Complex

theorem interior_closure_buffered_disk_image
    (e : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hsource : e.source = ball (0 : ℂ) r) :
    interior (closure (e '' ball (0 : ℂ) 1)) = e '' ball (0 : ℂ) 1 := by
  obtain ⟨_, _, hclosure, _, hKtarget, _, _⟩ := buffered_disk_image_geometry e hr hsource
  have hclosed : closedBall (0 : ℂ) 1 ⊆ e.source := by
    rw [hsource]
    exact closedBall_subset_ball hr
  have hball : ball (0 : ℂ) 1 ⊆ e.source := ball_subset_closedBall.trans hclosed
  have htarget : e '' ball (0 : ℂ) 1 ⊆ e.target :=
    (image_mono ball_subset_closedBall).trans hKtarget
  have himage : e.IsImage (ball (0 : ℂ) 1) (e '' ball (0 : ℂ) 1) := by
    apply OpenPartialHomeomorph.IsImage.of_image_eq
    rw [inter_eq_right.mpr hball, inter_eq_right.mpr htarget]
  have hi : interior (closure (e '' ball (0 : ℂ) 1)) ⊆ e.target := by
    apply interior_subset.trans
    rw [hclosure]
    exact hKtarget
  have h := himage.closure.interior.image_eq
  rw [closure_ball (0 : ℂ) one_ne_zero, interior_closedBall (0 : ℂ) one_ne_zero,
    inter_eq_right.mpr hball, inter_eq_right.mpr hi] at h
  exact h.symm

theorem exists_exterior_point_near_frontier_buffered_disk_image
    (e : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hsource : e.source = ball (0 : ℂ) r)
    {p : ℂ} (hp : p ∈ frontier (e '' ball (0 : ℂ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ ball p ε, z ∉ closure (e '' ball (0 : ℂ) 1) := by
  have hU := (buffered_disk_image_geometry e hr hsource).1
  have hpout : p ∉ e '' ball (0 : ℂ) 1 := by
    rw [hU.frontier_eq] at hp
    exact hp.2
  have hpext : p ∈ closure (closure (e '' ball (0 : ℂ) 1))ᶜ := by
    rw [closure_compl, interior_closure_buffered_disk_image e hr hsource]
    exact hpout
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hpext ε hε
  exact ⟨z, by simpa only [mem_ball, dist_comm] using hdist, hz⟩

theorem exists_lipschitzOnWith_inverse_ball_of_contDiffOn
    (e : OpenPartialHomeomorph ℂ ℂ) (hinv : ContDiffOn ℝ 1 e.symm e.target)
    {p : ℂ} (hp : p ∈ e.target) :
    ∃ ε : ℝ, 0 < ε ∧ ball p ε ⊆ e.target ∧
      ∃ C : ℝ≥0, LipschitzOnWith C e.symm (ball p ε) := by
  obtain ⟨C, s, hs, hLip⟩ :=
    (hinv.contDiffAt (e.open_target.mem_nhds hp)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (e.open_target.mem_nhds hp))
  exact ⟨ε, hε, hsub.trans inter_subset_right, C, hLip.mono (hsub.trans inter_subset_left)⟩

end Complex

end

end
end

section

section

noncomputable section

open Set Filter Metric InnerProductSpace
open scoped Topology

namespace Complex

theorem exists_norm_gt_on_cthickening_frontier_of_unit_disk_homeomorph
    (e : OpenPartialHomeomorph ℂ ℂ) (htarget : e.target = ball (0 : ℂ) 1)
    (hfrontier : IsCompact (frontier e.source)) {a : ℝ} (ha : a < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ cthickening δ (frontier e.source),
      z ∈ e.source → a < ‖e z‖ := by
  have hsub : closedBall (0 : ℂ) a ⊆ e.target := by
    rw [htarget]
    exact closedBall_subset_ball ha
  let K := e.symm '' closedBall (0 : ℂ) a
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) a).image_of_continuousOn
    (e.continuousOn_invFun.mono hsub)
  have hFK : frontier e.source ⊆ Kᶜ := by
    intro z hz hKz
    obtain ⟨y, hy, rfl⟩ := hKz
    have hs := e.map_target (hsub hy)
    exact (e.open_source.frontier_eq ▸ hz).2 hs
  obtain ⟨δ, hδ, hd⟩ := hfrontier.exists_cthickening_subset_open hK.isClosed.isOpen_compl hFK
  refine ⟨δ, hδ, ?_⟩
  intro z hz hzs
  apply lt_of_not_ge
  intro hnorm
  exact hd hz ⟨e z, mem_closedBall_zero_iff.mpr hnorm, e.left_inv hzs⟩

open scoped Classical in
theorem exists_bounded_harmonic_log_norm_collar
    (e : OpenPartialHomeomorph ℂ ℂ) (htarget : e.target = ball (0 : ℂ) 1)
    (hfrontier : IsCompact (frontier e.source))
    (he : DifferentiableOn ℂ e e.source) :
    ∃ δ : ℝ, 0 < δ ∧
      ContinuousOn (e.source.piecewise (fun z => Real.log ‖e z‖) (fun _ => 0))
        (cthickening δ (frontier e.source)) ∧
      (∀ z ∈ cthickening δ (frontier e.source),
        |e.source.piecewise (fun z => Real.log ‖e z‖) (fun _ => 0) z| ≤ Real.log 2) ∧
      ∀ z ∈ thickening δ (frontier e.source) ∩ e.source,
        HarmonicAt (fun z => Real.log ‖e z‖) z := by
  classical
  obtain ⟨δ, hδ, hnorm⟩ :=
    exists_norm_gt_on_cthickening_frontier_of_unit_disk_homeomorph e htarget hfrontier
      (show (1 / 2 : ℝ) < 1 by norm_num)
  let u := e.source.piecewise (fun z => Real.log ‖e z‖) (fun _ => 0)
  have hne (z : ℂ) (hz : z ∈ cthickening δ (frontier e.source)) (hzs : z ∈ e.source) :
      e z ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hnorm z hz hzs))
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hzs : z ∈ e.source
    · have huc : ContinuousAt (fun z => Real.log ‖e z‖) z :=
        ((e.continuousOn_toFun z hzs).continuousAt (e.open_source.mem_nhds hzs)).norm.log
          (norm_ne_zero_iff.mpr (hne z hz hzs))
      have heq : u =ᶠ[𝓝 z] fun z => Real.log ‖e z‖ := by
        filter_upwards [e.open_source.mem_nhds hzs] with w hw
        exact piecewise_eq_of_mem e.source _ _ hw
      exact (huc.congr_of_eventuallyEq heq).continuousWithinAt
    · by_cases hzf : z ∈ frontier e.source
      · exact (continuousAt_piecewise_log_norm_of_unit_disk_homeomorph e
        htarget hzf).continuousWithinAt
      · have hzc : z ∉ closure e.source := by
          intro hzcl
          apply hzf
          rw [e.open_source.frontier_eq]
          exact ⟨hzcl, hzs⟩
        have heq : u =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzc] with w hw
          exact piecewise_eq_of_notMem e.source _ _ (fun hws => hw (subset_closure hws))
        exact (continuousAt_const.congr_of_eventuallyEq heq).continuousWithinAt
  · intro z hz
    by_cases hzs : z ∈ e.source
    · rw [piecewise_eq_of_mem e.source _ _ hzs]
      have hnorm1 : ‖e z‖ < 1 := mem_ball_zero_iff.mp (htarget ▸ e.map_source hzs)
      have hnormpos : 0 < ‖e z‖ := norm_pos_iff.mpr (hne z hz hzs)
      have hlognonpos : Real.log ‖e z‖ ≤ 0 := Real.log_nonpos hnormpos.le hnorm1.le
      rw [abs_of_nonpos hlognonpos]
      have hlow := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (hnorm z hz hzs).le
      have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [hhalf] at hlow
      linarith
    · rw [piecewise_eq_of_notMem e.source _ _ hzs, abs_zero]
      exact Real.log_nonneg (by norm_num)
  · intro z hz
    have hz' : z ∈ cthickening δ (frontier e.source) :=
      thickening_subset_cthickening δ (frontier e.source) hz.1
    exact (he.analyticOnNhd e.open_source z hz.2).harmonicAt_log_norm (hne z hz' hz.2)

end Complex

end

end

section

noncomputable section

open Set Filter Metric InnerProductSpace
open DifferentialGeometry.Analysis
open scoped Topology ContDiff

namespace Complex

theorem exists_log_norm_boundary_growth_of_buffered_disk
    (W f : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hWsource : W.source = ball (0 : ℂ) r)
    (hW : ContDiffOn ℝ ∞ W W.source) (hWi : ContDiffOn ℝ ∞ W.symm W.target)
    (hfsource : f.source = W '' ball (0 : ℂ) 1)
    (hftarget : f.target = ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f f.source) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ p ∈ frontier f.source,
      ∀ z ∈ f.source ∩ ball p ε, |Real.log ‖f z‖| ≤ C * dist z p := by
  classical
  let U := f.source
  let K := frontier U
  let g : ℂ → ℝ := fun y => ‖W.symm y‖ ^ 2 - 1
  let u : ℂ → ℝ := U.piecewise (fun z => Real.log ‖f z‖) (fun _ => 0)
  obtain ⟨hUopen, hcompact, hclosure, hfrontier, hKt, hKft, _⟩ :=
    buffered_disk_image_geometry W hr hWsource
  have hKcompact : IsCompact K := by
    apply hcompact.of_isClosed_subset isClosed_frontier
    rw [← hclosure]
    simpa only [K, U, hfsource] using (frontier_subset_closure (s := W '' ball (0 : ℂ) 1))
  have hKtarget : K ⊆ W.target := by simpa only [K, U, hfsource, hfrontier] using hKft
  obtain ⟨hgs, hgle, hgreg⟩ := buffered_disk_image_defining_function W hr hWsource hW hWi
  have hzero : ∀ p ∈ K, g p = 0 := by
    intro p hp
    exact (hgreg p (by simpa only [K, U, hfsource] using hp)).1
  have hreg : ∀ p ∈ K, gradient g p ≠ 0 := by
    intro p hp hgrad
    have hn := (hgreg p (by simpa only [K, U, hfsource] using hp)).2
    apply hn
    ext v
    have h := inner_gradient_left (f := g) (x := p) (y := v)
    rw [hgrad, inner_zero_left] at h
    exact h.symm
  obtain ⟨δg, ρ, hδg, hρ, hsphere⟩ :=
    DifferentialGeometry.Geometry.Boundary.exists_uniform_strict_exterior_ball_on_compact_regular_level W.open_target
      (hgs.of_le (by decide)) hKcompact hKtarget hzero hreg
  obtain ⟨δu, hδu, huc, hubound, huh⟩ :=
    exists_bounded_harmonic_log_norm_collar f hftarget hKcompact hf
  let δ := min δg δu / 2
  have hδ : 0 < δ := half_pos (lt_min hδg hδu)
  have hδg' : δ < δg := by dsimp only [δ]; linarith [min_le_left δg δu]
  have hδu' : δ < δu := by dsimp only [δ]; linarith [min_le_right δg δu]
  let gap := Real.sqrt (ρ ^ 2 + δ ^ 2 / 2) - ρ
  have hgap : 0 < gap := by
    dsimp only [gap]
    apply sub_pos.mpr
    exact (Real.lt_sqrt hρ.le).mpr (by nlinarith)
  let C := Real.log 2 / Real.log ((ρ + gap) / ρ) / ρ
  have hlog : 0 < Real.log ((ρ + gap) / ρ) :=
    Real.log_pos ((one_lt_div hρ).mpr (by linarith))
  have hM : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hC : 0 ≤ C := div_nonneg (div_nonneg hM hlog.le) hρ.le
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro p hp z hz
  let a := p + ρ • (‖gradient g p‖⁻¹ • gradient g p)
  have ha : dist a p = ρ := (hsphere p hp).1
  have hcap : closedBall p δ ⊆ cthickening δu K :=
    (closedBall_subset_closedBall hδu'.le).trans (closedBall_subset_cthickening hp δu)
  have hcapOpen : ball p δ ⊆ thickening δu K := by
    intro y hy
    apply mem_thickening_iff.mpr
    exact ⟨p, hp, (mem_ball.mp hy).trans hδu'⟩
  have hsep (y : ℂ) (hy : y ∈ closure U ∩ closedBall p δ) :
      ρ ^ 2 + dist y p ^ 2 / 2 ≤ ‖y - a‖ ^ 2 := by
    have hyg : g y ≤ 0 := hgle y (by simpa only [U, hfsource] using hy.1)
    simpa only [dist_eq_norm, a, g] using (hsphere p hp).2 y
      (mem_ball.mpr ((mem_closedBall.mp hy.2).trans_lt hδg')) hyg
  have hext (y : ℂ) (hy : y ∈ closure U ∩ closedBall p δ) : ρ ≤ ‖y - a‖ := by
    have h := hsep y hy
    nlinarith [norm_nonneg (y - a), sq_nonneg (dist y p)]
  have hrim (y : ℂ) (hy : y ∈ closure U ∩ sphere p δ) : ρ + gap ≤ ‖y - a‖ := by
    have h := hsep y ⟨hy.1, sphere_subset_closedBall hy.2⟩
    rw [mem_sphere.mp hy.2] at h
    dsimp only [gap]
    rw [add_sub_cancel]
    exact (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, h⟩
  have hclcap : closure (U ∩ ball p δ) ⊆ cthickening δu K :=
    (closure_minimal (inter_subset_right.trans ball_subset_closedBall)
      isClosed_closedBall).trans hcap
  have hharm : HarmonicOnNhd u (U ∩ ball p δ) := by
    intro y hy
    have heq : u =ᶠ[𝓝 y] fun z => Real.log ‖f z‖ := by
      filter_upwards [f.open_source.mem_nhds hy.1] with x hx
      exact piecewise_eq_of_mem U _ _ hx
    exact (harmonicAt_congr_nhds heq).mpr (huh y ⟨hcapOpen hy.2, hy.1⟩)
  have hu0 (y : ℂ) (hy : y ∈ frontier U ∩ closedBall p δ) : u y = 0 := by
    have hnot : y ∉ U := (f.open_source.frontier_eq ▸ hy.1).2
    exact piecewise_eq_of_notMem U _ _ hnot
  have hub (y : ℂ) (hy : y ∈ closure U ∩ sphere p δ) : |u y| ≤ Real.log 2 :=
    hubound y (hcap (sphere_subset_closedBall hy.2))
  have hcompare := abs_le_logarithmic_boundary_barrier f.open_source hρ hgap hM
    (huc.mono hclcap) hharm hu0 hub hext hrim z (subset_closure hz)
  have hzs : z ∈ f.source := hz.1
  rw [piecewise_eq_of_mem f.source _ _ hzs] at hcompare
  have hznorm : 0 < ‖z - a‖ := hρ.trans_le (hext z ⟨subset_closure hz.1,
    ball_subset_closedBall hz.2⟩)
  have hnormle : ‖z - a‖ ≤ ρ + dist z p := by
    have h := dist_triangle z p a
    rw [dist_comm p a, ha, dist_eq_norm z a] at h
    linarith
  have hlogle : Real.log (‖z - a‖ / ρ) ≤ dist z p / ρ := by
    have h := Real.log_le_sub_one_of_pos (div_pos hznorm hρ)
    have hd : ‖z - a‖ / ρ ≤ (ρ + dist z p) / ρ := (div_le_div_iff_of_pos_right hρ).mpr hnormle
    have he : (ρ + dist z p) / ρ - 1 = dist z p / ρ := by field_simp; ring
    linarith
  exact hcompare.trans ((mul_le_mul_of_nonneg_left hlogle (div_nonneg hM hlog.le)).trans_eq
    (by dsimp only [C]; ring))

end Complex

end

end
end

section

noncomputable section

open Set Filter Metric InnerProductSpace
open DifferentialGeometry.Analysis
open scoped Topology ContDiff

namespace Complex

theorem exists_deriv_bound_of_buffered_disk
    (W f : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hWsource : W.source = ball (0 : ℂ) r)
    (hW : ContDiffOn ℝ ∞ W W.source) (hWi : ContDiffOn ℝ ∞ W.symm W.target)
    (hfsource : f.source = W '' ball (0 : ℂ) 1)
    (hftarget : f.target = ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f f.source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ f.source, ‖deriv f z‖ ≤ B := by
  let U := f.source
  let K := frontier U
  obtain ⟨hUopen, hcompact, hclosure, hfrontier, hKt, hKft, _⟩ :=
    buffered_disk_image_geometry W hr hWsource
  have hKcompact : IsCompact K := by
    apply hcompact.of_isClosed_subset isClosed_frontier
    rw [← hclosure]
    simpa only [K, U, hfsource] using (frontier_subset_closure (s := W '' ball (0 : ℂ) 1))
  have hKne : K.Nonempty := by
    rw [show K = frontier (W '' ball (0 : ℂ) 1) by simp only [K, U, hfsource], hfrontier]
    exact ⟨W 1, mem_image_of_mem W (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1)⟩
  obtain ⟨ε, C, hε, hC, hgrowth⟩ := exists_log_norm_boundary_growth_of_buffered_disk
    W f hr hWsource hW hWi hfsource hftarget hf
  obtain ⟨δ, hδ, hnorm⟩ := exists_norm_gt_on_cthickening_frontier_of_unit_disk_homeomorph
    f hftarget hKcompact (show (1 / 2 : ℝ) < 1 by norm_num)
  let η := min ε δ / 2
  have hη : 0 < η := half_pos (lt_min hε hδ)
  have hηε : 2 * η ≤ ε := by dsimp only [η]; linarith [min_le_left ε δ]
  have hηδ : 2 * η ≤ δ := by dsimp only [η]; linarith [min_le_right ε δ]
  have hnear (z : ℂ) (hz : z ∈ U) (hzη : infDist z K < η) : ‖deriv f z‖ ≤ 32 * C := by
    let d := infDist z K
    have hzK : z ∉ K := by
      change z ∉ frontier f.source
      rw [f.open_source.frontier_eq]
      exact fun h => h.2 hz
    have hd : 0 < d := (isClosed_frontier.notMem_iff_infDist_pos hKne).mp hzK
    obtain ⟨p, hp, hdp⟩ := hKcompact.exists_infDist_eq_dist hKne z
    have hballU : ball z (d / 2) ⊆ U :=
      (ball_subset_ball (by linarith : d / 2 ≤ d)).trans
        (DifferentialGeometry.Topology.MetricSpace.ball_infDist_frontier_subset_of_isOpen f.open_source hz hKne)
    have hynear (y : ℂ) (hy : y ∈ ball z (d / 2)) : dist y p < 2 * d := by
      have h := dist_triangle y z p
      change d = dist z p at hdp
      rw [← hdp] at h
      have hdist := mem_ball.mp hy
      linarith
    have hyδ (y : ℂ) (hy : y ∈ ball z (d / 2)) : y ∈ cthickening δ K := by
      apply mem_cthickening_of_dist_le y p δ K hp
      exact (hynear y hy).le.trans (by change 2 * d ≤ δ; linarith)
    have hne (y : ℂ) (hy : y ∈ ball z (d / 2)) : f y ≠ 0 :=
      norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans
        (hnorm y (hyδ y hy) (hballU hy)))
    have hu : HarmonicOnNhd (fun y => Real.log ‖f y‖) (ball z (d / 2)) := fun y hy =>
      (hf.analyticOnNhd f.open_source y (hballU hy)).harmonicAt_log_norm (hne y hy)
    have huBound : ∀ y ∈ ball z (d / 2), |Real.log ‖f y‖| ≤ 2 * C * d := by
      intro y hy
      have h := hgrowth p hp y ⟨hballU hy, mem_ball.mpr ((hynear y hy).trans_le (by linarith))⟩
      exact h.trans ((mul_le_mul_of_nonneg_left (hynear y hy).le hC).trans_eq (by ring))
    have hgrad := norm_gradient_le_of_harmonicOnNhd_ball_complex (half_pos hd) hu huBound
    have hgrad' : ‖gradient (fun y => Real.log ‖f y‖) z‖ ≤ 32 * C := by
      convert hgrad using 1
      field_simp
      ring
    rw [norm_deriv_eq_norm_mul_norm_gradient_log_norm
      ((hf z hz).differentiableAt (f.open_source.mem_nhds hz))
      (hne z (mem_ball_self (half_pos hd)))]
    have hn : ‖f z‖ ≤ 1 := (mem_ball_zero_iff.mp (hftarget ▸ f.map_source hz)).le
    exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (by simpa
      only [one_mul] using hgrad')
  let L := closure U ∩ {z : ℂ | η ≤ infDist z K}
  have hLcompact : IsCompact L := by
    have hclosed : IsClosed {z : ℂ | η ≤ infDist z K} :=
      isClosed_le continuous_const (continuous_infDist_pt K)
    apply hcompact.of_isClosed_subset (isClosed_closure.inter hclosed)
    intro z hz
    rw [← hclosure]
    simpa only [U, hfsource] using hz.1
  have hLU : L ⊆ U := by
    intro z hz
    by_contra hzu
    have hzK : z ∈ K := by
      change z ∈ frontier f.source
      rw [f.open_source.frontier_eq]
      exact ⟨hz.1, hzu⟩
    have hi : infDist z K = 0 := infDist_zero_of_mem hzK
    have hh : η ≤ infDist z K := hz.2
    rw [hi] at hh
    exact (not_le_of_gt hη) hh
  have hcont : ContinuousOn (deriv f) L :=
    (hf.analyticOnNhd f.open_source).deriv.continuousOn.mono hLU
  obtain ⟨B, hB⟩ := hLcompact.exists_bound_of_continuousOn hcont
  refine ⟨max (32 * C) B, (by positivity), ?_⟩
  intro z hz
  by_cases hn : infDist z K < η
  · exact (hnear z hz hn).trans (le_max_left _ _)
  · exact (hB z ⟨subset_closure hz, le_of_not_gt hn⟩).trans (le_max_right _ _)

end Complex

end

end

section

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff NNReal

namespace Complex

theorem exists_lipschitzOnWith_riemann_map_comp_of_buffered_disk
    (W f : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hWsource : W.source = ball (0 : ℂ) r)
    (hW : ContDiffOn ℝ ∞ W W.source) (hWi : ContDiffOn ℝ ∞ W.symm W.target)
    (hfsource : f.source = W '' ball (0 : ℂ) 1)
    (hftarget : f.target = ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f f.source) :
    ∃ C : ℝ≥0, LipschitzOnWith C (f ∘ W) (ball (0 : ℂ) 1) := by
  obtain ⟨B, hB, hfB⟩ := exists_deriv_bound_of_buffered_disk W f hr hWsource hW hWi
    hfsource hftarget hf
  have hball : closedBall (0 : ℂ) 1 ⊆ W.source := by
    rw [hWsource]
    exact closedBall_subset_ball hr
  have hcont : ContinuousOn (fderiv ℝ W) (closedBall (0 : ℂ) 1) :=
    (hW.continuousOn_fderiv_of_isOpen W.open_source (by simp)).mono hball
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  let C : ℝ≥0 := Real.toNNReal (B * max L 0)
  have hC : (C : ℝ) = B * max L 0 := Real.coe_toNNReal _ (by positivity)
  have hdiff (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : DifferentiableAt ℝ (f ∘ W) z := by
    have hzW : W z ∈ f.source := hfsource ▸ mem_image_of_mem W hz
    have hdW := (hW.contDiffAt (W.open_source.mem_nhds (hball
      (ball_subset_closedBall hz)))).differentiableAt (by simp)
    exact (((hf _ hzW).differentiableAt (f.open_source.mem_nhds hzW)).restrictScalars ℝ).comp z hdW
  refine ⟨C, (convex_ball (0 : ℂ) 1).lipschitzOnWith_of_nnNorm_fderiv_le hdiff ?_⟩
  intro z hz
  apply NNReal.coe_le_coe.mp
  rw [coe_nnNorm, hC]
  have hzW : W z ∈ f.source := hfsource ▸ mem_image_of_mem W hz
  have hdf := (hf _ hzW).differentiableAt (f.open_source.mem_nhds hzW)
  have hdW := (hW.contDiffAt (W.open_source.mem_nhds (hball
    (ball_subset_closedBall hz)))).differentiableAt (by simp)
  rw [fderiv_comp z (hdf.restrictScalars ℝ) hdW]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  have hreal : ‖fderiv ℝ f (W z)‖ = ‖deriv f (W z)‖ := by
    rw [hdf.hasDerivAt.complexToReal_fderiv.fderiv, norm_smul]
    simp
  rw [hreal]
  exact mul_le_mul (hfB _ hzW) ((hL z (ball_subset_closedBall hz)).trans (le_max_left _ _))
    (norm_nonneg _) hB

theorem exists_continuous_closed_unit_disk_extension
    {g : ℂ → ℂ} (hg : UniformContinuousOn g (ball (0 : ℂ) 1))
    (hmap : MapsTo g (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) :
    ∃ G : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1),
      ∀ z (hz : z ∈ ball (0 : ℂ) 1),
        (G ⟨z, ball_subset_closedBall hz⟩ : ℂ) = g z := by
  let i : ball (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := Set.inclusion ball_subset_closedBall
  have hi : Isometry i := fun _ _ => rfl
  have hd : DenseRange i := (denseRange_inclusion_iff ball_subset_closedBall).mpr (by
    rw [closure_ball (0 : ℂ) one_ne_zero])
  let g₀ : ball (0 : ℂ) 1 → ℂ := fun z => g z
  let G₀ := (hi.isUniformInducing.isDenseInducing hd).extend g₀
  have hGc : UniformContinuous G₀ :=
    uniformContinuous_uniformly_extend hi.isUniformInducing hd hg.restrict
  have heq (z : ball (0 : ℂ) 1) : G₀ (i z) = g z :=
    uniformly_extend_of_ind hi.isUniformInducing hd hg.restrict z
  have hGmap (z : closedBall (0 : ℂ) 1) : G₀ z ∈ closedBall (0 : ℂ) 1 := by
    refine hd.induction_on z (isClosed_closedBall.preimage hGc.continuous) ?_
    intro x
    rw [heq]
    exact hmap x.property
  refine ⟨⟨fun z => ⟨G₀ z, hGmap z⟩, hGc.continuous.subtype_mk _⟩, ?_⟩
  intro z hz
  exact heq ⟨z, hz⟩

theorem lipschitzWith_of_eq_on_open_unit_disk
    {g : ℂ → ℂ} {C : ℝ≥0} (hg : LipschitzOnWith C g (ball (0 : ℂ) 1))
    (G : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1))
    (heq : ∀ z (hz : z ∈ ball (0 : ℂ) 1),
      (G ⟨z, ball_subset_closedBall hz⟩ : ℂ) = g z) : LipschitzWith C G := by
  let i : ball (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := Set.inclusion ball_subset_closedBall
  have hd : DenseRange i := (denseRange_inclusion_iff ball_subset_closedBall).mpr (by
    rw [closure_ball (0 : ℂ) one_ne_zero])
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply hd.induction_on₂ (p := fun x y => dist (G x) (G y) ≤ (C : ℝ) * dist x y) ?_ ?_ x y
  · exact isClosed_le
      ((G.continuous.comp continuous_fst).dist (G.continuous.comp continuous_snd))
      (continuous_const.mul (continuous_fst.dist continuous_snd))
  · intro z w
    change dist (G (i z) : ℂ) (G (i w) : ℂ) ≤ (C : ℝ) * dist (z : ℂ) (w : ℂ)
    rw [heq z z.property, heq w w.property]
    exact hg.dist_le_mul z z.property w w.property

theorem exists_lipschitz_riemann_map_comp_extension_of_buffered_disk
    (W f : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hWsource : W.source = ball (0 : ℂ) r)
    (hW : ContDiffOn ℝ ∞ W W.source) (hWi : ContDiffOn ℝ ∞ W.symm W.target)
    (hfsource : f.source = W '' ball (0 : ℂ) 1)
    (hftarget : f.target = ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f f.source) :
    ∃ (C : ℝ≥0) (G : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)),
      LipschitzWith C G ∧ ∀ z (hz : z ∈ ball (0 : ℂ) 1),
        (G ⟨z, ball_subset_closedBall hz⟩ : ℂ) = f (W z) := by
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_riemann_map_comp_of_buffered_disk
    W f hr hWsource hW hWi hfsource hftarget hf
  obtain ⟨G, hG⟩ := exists_continuous_closed_unit_disk_extension hC.uniformContinuousOn (fun z hz =>
    ball_subset_closedBall (hftarget ▸ f.map_source (hfsource ▸ mem_image_of_mem W hz)))
  exact ⟨C, G, lipschitzWith_of_eq_on_open_unit_disk hC G hG, hG⟩

end Complex

end

end
