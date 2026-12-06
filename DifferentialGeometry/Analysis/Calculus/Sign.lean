module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp

public section

set_option autoImplicit false
section

open Set Filter Metric

open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_pos_radius_im_neg_of_real_trace
    {V : Set ℂ} (hV : IsOpen V) (h0V : (0 : ℂ) ∈ V)
    {K : ℂ → ℂ} (hK : ContDiffOn ℝ 1 K V)
    (htrace : (fun t : ℝ => (K (t : ℂ)).im) =ᶠ[𝓝 0] (fun _ => 0))
    (hneg : (fderiv ℝ K 0 Complex.I).im < 0) :
    ∃ r : ℝ, 0 < r ∧ ball (0 : ℂ) r ⊆ V ∧
      ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → (K z).im < 0 := by
  have hDK : ContinuousAt (fderiv ℝ K) (0 : ℂ) :=
    (hK.continuousOn_fderiv_of_isOpen hV le_rfl).continuousAt (hV.mem_nhds h0V)
  have hd : ContinuousAt (fun z : ℂ => (fderiv ℝ K z Complex.I).im) 0 :=
    Complex.continuous_im.continuousAt.comp (hDK.clm_apply continuousAt_const)
  have hnegative : ∀ᶠ z in 𝓝 (0 : ℂ), (fderiv ℝ K z Complex.I).im < 0 :=
    hd (Iio_mem_nhds hneg)
  have hreal : ∀ᶠ z in 𝓝 (0 : ℂ), (K (z.re : ℂ)).im = 0 :=
    (Complex.continuous_re.tendsto (0 : ℂ)).eventually htrace
  have hcontrol : ∀ᶠ z in 𝓝 (0 : ℂ),
      z ∈ V ∧ (fderiv ℝ K z Complex.I).im < 0 ∧ (K (z.re : ℂ)).im = 0 := by
    filter_upwards [hV.mem_nhds h0V, hnegative, hreal] with z hz hdz htz
    exact ⟨hz, hdz, htz⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hcontrol
  refine ⟨r, hr, fun z hz => (hball hz).1, ?_⟩
  intro z hz hzim
  let x : ℂ := (z.re : ℂ)
  have hx : x ∈ ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    calc
      ‖x‖ = |z.re| := by simp only [x, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z
      _ < r := hz
  let η := ContinuousAffineMap.lineMap (R := ℝ) x z
  have hηball : MapsTo η (Icc (0 : ℝ) 1) (ball (0 : ℂ) r) :=
    (convex_ball (0 : ℂ) r).mapsTo_lineMap hx hz
  have hηV : MapsTo η (Icc (0 : ℝ) 1) V :=
    fun t ht => (hball (hηball ht)).1
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => (K (η s)).im)
        (fderiv ℝ K (η t) (z - x)).im t := by
    have hηd : HasDerivAt η (z - x) t := AffineMap.hasDerivAt_lineMap
    have hKd : DifferentiableAt ℝ K (η t) :=
      (hK.contDiffAt (hV.mem_nhds (hηV ht))).differentiableAt one_ne_zero
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      (hKd.hasFDerivAt.comp_hasDerivAt t hηd)
  have hdelta : z - x = z.im • Complex.I := by
    apply Complex.ext <;> simp [x, Complex.real_smul]
  have hanti : StrictAntiOn (fun t : ℝ => (K (η t)).im) (Icc (0 : ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hderiv t ht').deriv]
      have heval : (fderiv ℝ K (η t) (z - x)).im =
          z.im * (fderiv ℝ K (η t) Complex.I).im := by
        rw [hdelta, map_smul]
        change Complex.imCLM (z.im • fderiv ℝ K (η t) Complex.I) = _
        rw [map_smul]
        rfl
      rw [heval]
      exact mul_neg_of_pos_of_neg hzim (hball (hηball ht')).2.1
  have hzero : (K x).im = 0 := (hball hz).2.2
  have hlt := hanti (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) zero_lt_one
  simpa only [η, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_one,
    AffineMap.lineMap_apply_zero, hzero] using hlt

end DifferentialGeometry.Analysis
