module

public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Analysis.Calculus.Manifold.AbsolutelyContinuous
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def chartMetricQuad (g : ℝ → SmoothRiemannianMetric I M) (p : M) (t : ℝ)
    (z ξ : E) : ℝ :=
  (g t).inner ((extChartAt I p).symm z)
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z ξ)
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z ξ)

omit [FiniteDimensional ℝ E] in
theorem lVelocity_extChartAt_symm_comp (p : M) {v : ℝ → E} {s : ℝ}
    (hv : DifferentiableAt ℝ v s) (hs : v s ∈ (extChartAt I p).target) :
    (mfderiv% (fun r => (extChartAt I p).symm (v r)) s) (1 : ℝ) =
      mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (v s) (deriv v s) := by
  have hg : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (v s) :=
    ((contMDiffOn_extChartAt_symm (n := 1) (I := I) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hs)).mdifferentiableAt one_ne_zero
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) v s := hv.mdifferentiableAt
  rw [show (fun r => (extChartAt I p).symm (v r)) = (extChartAt I p).symm ∘ v from rfl,
    mfderiv_comp s hg hf, mfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
theorem exists_absolutelyContinuousOnInterval_of_speedSq_le
    {g : ℝ → SmoothRiemannianMetric I M} {V : ℝ → M → ℝ} {a b Q : ℝ} (hab : a < b)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Ioo a b))
    (hcont : ContinuousWithinAt γ (Iio b) b)
    (hQ : ∀ s ∈ Ioo a b, (g s).inner (γ s) ((mfderiv% γ s) (1 : ℝ))
      ((mfderiv% γ s) (1 : ℝ)) ≤ Q)
    (hlam : ∃ c₁ ∈ Ioo a b, ∃ lam > 0, ∀ s ∈ Ioo c₁ b, ∀ ξ : E,
      lam * ‖ξ‖ ^ 2 ≤ chartMetricQuad g (γ b) s (extChartAt I (γ b) (γ s)) ξ)
    (hVb : ∃ c₂ ∈ Ioo a b, ∃ CV, ∀ s ∈ Icc c₂ b, |V s (γ s)| ≤ CV) :
    ∃ c ∈ Ioo a b, Manifold.absolutelyContinuousOnInterval I γ c b ∧
      ∃ C, ∀ s ∈ Ioo c b, |(1 / 2 : ℝ) * (g s).inner (γ s) ((mfderiv% γ s) (1 : ℝ))
        ((mfderiv% γ s) (1 : ℝ)) + V s (γ s)| ≤ C := by
  classical
  obtain ⟨c₁, hc₁, lam, hlam_pos, hlam_bound⟩ := hlam
  obtain ⟨c₂, hc₂, CV, hCV⟩ := hVb
  set p := γ b with hp
  set e := extChartAt I p with he
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.closedBall (e p) (2 * r) ⊆ e.target := by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := I) p) (e p)
      (mem_extChartAt_target p)
    exact ⟨ε / 4, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans h⟩
  have hcb : ContinuousWithinAt γ (Iic b) b := continuousWithinAt_Iio_iff_Iic.1 hcont
  obtain ⟨l, hl, hsub⟩ : ∃ l < b, Ioc l b ⊆ γ ⁻¹' (e.source ∩ e ⁻¹' Metric.ball (e p) r) := by
    have hO : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e p) r) :=
      (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
        Metric.isOpen_ball
    have hN := hcb.preimage_mem_nhdsWithin
      (hO.mem_nhds ⟨mem_extChartAt_source p, Metric.mem_ball_self hr⟩)
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 hN
    exact ⟨l, hl, hsub⟩
  set M₀ := max (max a l) (max c₁ c₂) with hM₀
  have hM₀b : M₀ < b := by
    rw [hM₀]
    exact max_lt (max_lt hab hl) (max_lt hc₁.2 hc₂.2)
  have haM : a ≤ M₀ := by
    rw [hM₀]; exact le_trans (le_max_left a l) (le_max_left _ _)
  have hlM : l ≤ M₀ := by
    rw [hM₀]; exact le_trans (le_max_right a l) (le_max_left _ _)
  have hc₁M : c₁ ≤ M₀ := by
    rw [hM₀]; exact le_trans (le_max_left c₁ c₂) (le_max_right _ _)
  have hc₂M : c₂ ≤ M₀ := by
    rw [hM₀]; exact le_trans (le_max_right c₁ c₂) (le_max_right _ _)
  set c := (M₀ + b) / 2 with hcdef
  have hac : a < c := by rw [hcdef]; linarith
  have hlc : l < c := by rw [hcdef]; linarith
  have hc₁c : c₁ < c := by rw [hcdef]; linarith
  have hc₂c : c₂ < c := by rw [hcdef]; linarith
  have hcb' : c < b := by rw [hcdef]; linarith
  have hgood : ∀ s ∈ Icc c b, γ s ∈ e.source ∧ e (γ s) ∈ Metric.ball (e p) r := fun s hs =>
    hsub ⟨lt_of_lt_of_le hlc hs.1, hs.2⟩
  have hγcont : ContinuousOn γ (Icc c b) := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact hcb.mono fun t ht => ht.2
    · exact ((hγ s ⟨hac.trans_le hs.1, hlt⟩).contMDiffAt (isOpen_Ioo.mem_nhds
        ⟨hac.trans_le hs.1, hlt⟩)).continuousAt.continuousWithinAt
  set u : ℝ → E := fun s => e (γ s) with hu_def
  have hucont : ContinuousOn u (Icc c b) :=
    (continuousOn_extChartAt p).comp hγcont fun s hs => (hgood s hs).1
  have hback : ∀ s ∈ Icc c b, γ s = e.symm (u s) := fun s hs => (e.left_inv (hgood s hs).1).symm
  have hdiff : ∀ s ∈ Ico c b, HasDerivAt u (deriv u s) s := by
    intro s hs
    have hsab : s ∈ Ioo a b := ⟨hac.trans_le hs.1, hs.2⟩
    have hγs : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s :=
      ((hγ s hsab).contMDiffAt (isOpen_Ioo.mem_nhds hsab)).mdifferentiableAt one_ne_zero
    have hes : MDifferentiableAt I 𝓘(ℝ, E) e (γ s) :=
      mdifferentiableAt_extChartAt (by rw [← extChartAt_source (I := I)]; exact (hgood s ⟨hs.1,
        hs.2.le⟩).1)
    exact (mdifferentiableAt_iff_differentiableAt.1 (hes.comp s hγs)).hasDerivAt
  have huIcc : ∀ s ∈ Icc c b, u s ∈ Metric.closedBall (e p) (2 * r) := fun s hs =>
    Metric.ball_subset_closedBall (_root_.Metric.ball_subset_ball (by linarith) (hgood s hs).2)
  have hsq : ∀ s ∈ Ico c b,
      (g s).inner (γ s) ((mfderiv% γ s) (1 : ℝ)) ((mfderiv% γ s) (1 : ℝ)) =
        chartMetricQuad g p s (u s) (deriv u s) := by
    intro s hs
    have hsI : s ∈ Icc c b := ⟨hs.1, hs.2.le⟩
    have hev : γ =ᶠ[𝓝 s] fun r => e.symm (u r) := by
      filter_upwards [Ioo_mem_nhds (lt_of_lt_of_le hlc hs.1) hs.2] with t ht
      exact e.left_inv (hsub ⟨ht.1, ht.2.le⟩).1 |>.symm
    have hmf := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I) hev
    have hvel : (mfderiv% γ s) (1 : ℝ) =
        (mfderiv% (fun r => e.symm (u r)) s) (1 : ℝ) := by
      with_unfolding_all exact congrArg (fun L => L (1 : ℝ)) hmf
    have hvel2 := lVelocity_extChartAt_symm_comp (I := I) p (v := u) (s := s)
      (hdiff s hs).differentiableAt (hball (huIcc s hsI))
    rw [hvel, hvel2]
    exact congrArg₂ (fun z w => (g s).inner z w w) (hback s hsI) rfl
  have hder : ∀ s ∈ Ico c b, ‖deriv u s‖ ≤ Real.sqrt (|Q| / lam) := by
    intro s hs
    have h1 := hlam_bound s ⟨lt_of_lt_of_le hc₁c hs.1, hs.2⟩ (deriv u s)
    have h2 := hQ s ⟨hac.trans_le hs.1, hs.2⟩
    rw [hsq s hs] at h2
    have h3 : ‖deriv u s‖ ^ 2 ≤ |Q| / lam := by
      rw [le_div_iff₀ hlam_pos]
      nlinarith [le_abs_self Q]
    calc ‖deriv u s‖ = Real.sqrt (‖deriv u s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (|Q| / lam) := Real.sqrt_le_sqrt h3
  set C₀ := Real.sqrt (|Q| / lam)
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  have hdist : ∀ x ∈ Icc c b, ∀ y ∈ Icc c b, x ≤ y → ‖u y - u x‖ ≤ C₀ * (y - x) := by
    intro x hx y hy hxy
    have hsubxy : Icc x y ⊆ Icc c b := Icc_subset_Icc hx.1 hy.2
    have h := norm_image_sub_le_of_norm_deriv_right_le_segment (hucont.mono hsubxy)
      (fun t ht => (hdiff t ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩).hasDerivWithinAt)
      (fun t ht => hder t ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩) y (right_mem_Icc.2 hxy)
    exact h
  have hLip : LipschitzOnWith (Real.toNNReal C₀) u (uIcc c b) := by
    rw [uIcc_of_le hcb'.le]
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ hC₀, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    rcases le_total x y with hxy | hyx
    · rw [norm_sub_rev, abs_of_nonpos (by linarith)]
      linarith [hdist x hx y hy hxy]
    · rw [abs_of_nonneg (by linarith)]
      linarith [hdist y hy x hx hyx]
  have hAC : Manifold.absolutelyContinuousOnInterval I γ c b := by
    have hsrcAC : MapsTo γ (uIcc c b) (chartAt H p).source := by
      intro s hs
      rw [uIcc_of_le hcb'.le] at hs
      rw [← extChartAt_source (I := I)]
      exact (hgood s hs).1
    have huAC : AbsolutelyContinuousOnInterval u c b := hLip.absolutelyContinuousOnInterval
    exact Manifold.absolutelyContinuousOnInterval_of_extChartAt (I := I) (γ := γ)
      (a := c) (b := b) p hsrcAC (by simpa only [hu_def, Function.comp_def] using huAC)
  refine ⟨c, ⟨hac, hcb'⟩, hAC, ?_⟩
  refine ⟨|Q| / 2 + CV, fun s hs => ?_⟩
  have hsI : s ∈ Icc c b := Ioo_subset_Icc_self hs
  have hQb := hQ s ⟨hac.trans hs.1, hs.2⟩
  have hCVs := hCV s ⟨le_trans hc₂c.le hs.1.le, hs.2.le⟩
  have hSnn : 0 ≤ (g s).inner (γ s) ((mfderiv% γ s) (1 : ℝ)) ((mfderiv% γ s) (1 : ℝ)) :=
    metric_inner_self_nonneg (I := I) (g s) (γ s) _
  have hVle : V s (γ s) ≤ CV := (abs_le.mp hCVs).2
  have hVge : -CV ≤ V s (γ s) := (abs_le.mp hCVs).1
  have hSabs : (g s).inner (γ s) ((mfderiv% γ s) (1 : ℝ)) ((mfderiv% γ s) (1 : ℝ)) ≤ |Q| :=
    le_trans hQb (le_abs_self Q)
  have hQnn : 0 ≤ |Q| := abs_nonneg Q
  rw [abs_le]
  constructor <;> nlinarith

end DifferentialGeometry.Geometry.Riemannian.Geodesic
