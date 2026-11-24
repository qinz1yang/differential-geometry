module

public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.Distribution
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.RealDeriv
public import DifferentialGeometry.Analysis.Calculus.LogNorm

@[expose] public section

noncomputable section

open Set MeasureTheory Filter InnerProductSpace
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem integral_complexDivergence_closedBall {F G : ℂ → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) {R : ℝ} (hR : 0 < R) :
    (∫ z in Metric.closedBall (0 : ℂ) R, complexDivergence F G z) =
      ∫ θ in -Real.pi..Real.pi, R *
        (F (Complex.polarCoord.symm (R, θ)) * Real.cos θ +
          G (Complex.polarCoord.symm (R, θ)) * Real.sin θ) := by
  let B : ℝ → ℝ := fun r => ∫ θ in -Real.pi..Real.pi,
    F (Complex.polarCoord.symm (r, θ)) * Real.cos θ +
      G (Complex.polarCoord.symm (r, θ)) * Real.sin θ
  have hp : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hjoint : Continuous (fun p : ℝ × ℝ =>
      F (Complex.polarCoord.symm p) * Real.cos p.2 +
      G (Complex.polarCoord.symm p) * Real.sin p.2) :=
    ((hF.continuous.comp hp).mul (Real.continuous_cos.comp continuous_snd)).add
      ((hG.continuous.comp hp).mul (Real.continuous_sin.comp continuous_snd))
  have hB : Continuous B := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    convert! hjoint
  have hsmall : Tendsto (fun r : ℝ => r * B r) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.mul (hB.tendsto 0))
  have hdiv : Continuous (complexDivergence F G) :=
    ((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const).add
      ((hG.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hset : {z : ℂ | ‖z‖ ≤ R} = Metric.closedBall (0 : ℂ) R := by
    ext z
    simp
  have hi : IntegrableOn (complexDivergence F G) {z : ℂ | ‖z‖ ≤ R} := by
    rw [hset]
    exact hdiv.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hlim := (tendsto_integral_annulus_zero hi).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  have hout := ((tendsto_const_nhds (x := R * B R)).sub hsmall).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  have hgreen : Tendsto (fun r : ℝ => ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
      complexDivergence F G z) (𝓝[>] 0) (𝓝 (R * B R)) := by
    apply (show Tendsto (fun r => R * B R - r * B r) (𝓝[>] 0) (𝓝 (R * B R)) by
      simpa using hout).congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hR).filter_mono inf_le_left] with r hr hrR
    rw [integral_complexDivergence_annulus hr hrR.le (fun _ _ => hF.contDiffAt)
      (fun _ _ => hG.contDiffAt), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have he := tendsto_nhds_unique hlim hgreen
  rw [hset] at he
  simpa only [B, intervalIntegral.integral_const_mul] using he

theorem integral_laplacian_closedBall {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    {R : ℝ} (hR : 0 < R) :
    (∫ z in Metric.closedBall (0 : ℂ) R, Laplacian.laplacian f z) =
      ∫ θ in -Real.pi..Real.pi, R *
        fderiv ℝ f (Complex.polarCoord.symm (R, θ)) (Complex.polarCoord.symm (1, θ)) := by
  have hd := hf.fderiv_right (m := 1) (by norm_num)
  have h := integral_complexDivergence_closedBall
    (F := fun q => fderiv ℝ f q 1) (G := fun q => fderiv ℝ f q Complex.I)
    (hd.clm_apply contDiff_const) (hd.clm_apply contDiff_const) hR
  simp only [complexDivergence_gradient hf.contDiffAt] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  erw [apply_polar_unit]
  ring

end DifferentialGeometry.Analysis

section LocalGreenIdentitySource

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem contDiffOn_complexDivergence {F G : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hF : ContDiffOn ℝ ∞ F s) (hG : ContDiffOn ℝ ∞ G s) :
    ContDiffOn ℝ ∞ (complexDivergence F G) s := by
  intro z hz
  have hFz := (hF z hz).contDiffAt (hs.mem_nhds hz)
  have hGz := (hG z hz).contDiffAt (hs.mem_nhds hz)
  exact (((hFz.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).add
    ((hGz.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)).contDiffWithinAt

theorem exists_contDiff_eq_near_closedBall_of_open
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f : V → ℝ} {s : Set V} {R : ℝ} (hR : 0 ≤ R) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hDs : Metric.closedBall (0 : V) R ⊆ s) :
    ∃ F : V → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∀ z ∈ Metric.closedBall (0 : V) R, F =ᶠ[𝓝 z] f := by
  have hR' : max R 0 = R := max_eq_left hR
  obtain ⟨F, hF, hFc, hFeq⟩ :=
    exists_contDiff_compactSupport_extension_on_isCompact
      (isCompact_closedBall (0 : V) (max R 0)) hs (by rw [hR']; exact hDs) hf
  rw [hR'] at hFeq
  exact ⟨F, hF, hFc, fun z hz => hFeq.filter_mono (nhds_le_nhdsSet hz)⟩

theorem integral_complexDivergence_closedBall_of_open {F G : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hF : ContDiffOn ℝ ∞ F s) (hG : ContDiffOn ℝ ∞ G s)
    {R : ℝ} (hR : 0 < R) (hDs : Metric.closedBall (0 : ℂ) R ⊆ s) :
    (∫ z in Metric.closedBall (0 : ℂ) R, complexDivergence F G z) =
      ∫ θ in -Real.pi..Real.pi, R *
        (F (Complex.polarCoord.symm (R, θ)) * Real.cos θ +
          G (Complex.polarCoord.symm (R, θ)) * Real.sin θ) := by
  obtain ⟨F', hF', _, heF⟩ := exists_contDiff_eq_near_closedBall_of_open hR.le hs hF hDs
  obtain ⟨G', hG', _, heG⟩ := exists_contDiff_eq_near_closedBall_of_open hR.le hs hG hDs
  calc
    _ = ∫ z in Metric.closedBall (0 : ℂ) R, complexDivergence F' G' z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      unfold complexDivergence
      rw [(heF z hz).fderiv_eq, (heG z hz).fderiv_eq]
    _ = _ := integral_complexDivergence_closedBall (hF'.of_le (by simp))
      (hG'.of_le (by simp)) hR
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro θ _
      have hz : Complex.polarCoord.symm (R, θ) ∈ Metric.closedBall (0 : ℂ) R := by
        simp [Complex.polarCoord_symm_apply, abs_of_pos hR]
      dsimp only
      rw [(heF _ hz).eq_of_nhds, (heG _ hz).eq_of_nhds]

end DifferentialGeometry.Analysis

end

end LocalGreenIdentitySource

section LogKernelSource

noncomputable section

open Set InnerProductSpace
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace

namespace DifferentialGeometry.Analysis

def diskImageLogKernel (w z : ℂ) : ℝ := Real.log ‖1 - conj w * z‖

def diskNeumannLogKernel (w z : ℂ) : ℝ := Real.log ‖z - w‖ + diskImageLogKernel w z

theorem diskImageLogKernel_argument_ne_zero {w z : ℂ} (h : ‖w‖ * ‖z‖ < 1) :
    1 - conj w * z ≠ 0 := by
  intro he
  have hh := congrArg norm (sub_eq_zero.mp he)
  simp only [norm_one, norm_mul, Complex.norm_conj] at hh
  linarith

theorem contDiffOn_diskImageLogKernel :
    ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => diskImageLogKernel q.1 q.2)
      {q | ‖q.1‖ * ‖q.2‖ < 1} := by
  have h : ContDiff ℝ ∞ (fun q : ℂ × ℂ => 1 - conj q.1 * q.2) := by
    exact contDiff_const.sub ((Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd)
  exact (h.contDiffOn.norm ℝ (fun _ hq => diskImageLogKernel_argument_ne_zero hq)).log
    (fun _ hq => norm_ne_zero_iff.mpr (diskImageLogKernel_argument_ne_zero hq))

theorem harmonicAt_diskImageLogKernel {w z : ℂ} (h : ‖w‖ * ‖z‖ < 1) :
    HarmonicAt (diskImageLogKernel w) z := by
  apply AnalyticAt.harmonicAt_log_norm
  · fun_prop
  · exact diskImageLogKernel_argument_ne_zero h

theorem hasDerivAt_log_norm_complex {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (h : HasDerivAt f v t) (hne : f t ≠ 0) :
    HasDerivAt (fun r => Real.log ‖f r‖) (inner ℝ (f t) v / ‖f t‖ ^ 2) t := by
  have h' : HasDerivAt (fun r => Real.log ‖f r‖)
      (((‖f t‖ ^ 2)⁻¹ : ℝ) * inner ℝ (f t) v) t := by
    simpa only [Function.comp_def, smul_apply, innerSL_apply_apply, smul_eq_mul,
      ContinuousLinearMap.compSL_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((hasFDerivAt_log_norm hne).comp t h.hasFDerivAt).hasDerivAt
  simpa only [div_eq_inv_mul, mul_comm] using h'

end DifferentialGeometry.Analysis

end

end LogKernelSource
