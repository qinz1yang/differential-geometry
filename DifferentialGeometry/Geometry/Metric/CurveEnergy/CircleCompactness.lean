import DifferentialGeometry.Analysis.Integration.Integral.Subsequence
import DifferentialGeometry.Analysis.Integration.Measure.Polar.Complex
import DifferentialGeometry.Analysis.Integration.PolarAnnulus
import DifferentialGeometry.Analysis.Sobolev.Interval.EnergyCompactness
import DifferentialGeometry.Geometry.Metric.CurveEnergy.Compactness
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.IntrinsicPolar

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem ae_exists_subseq_circle_energy_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ι : X → M)
    (u : ℕ → ℂ → X) (q : ℕ → ℂ → F)
    (huLip : ∀ n, ∃ K : ℝ≥0, ∀ z z',
      riemannianEDistOf g (ι (u n z)) (ι (u n z')) ≤ (K : ℝ≥0∞) * edist z z')
    (hqLip : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (q n))
    {r R B : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (henergy : ∀ n,
      (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, diskMapEnergyDensity g (ι ∘ u n) z) +
        (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ (q n) z‖ ^ 2) ≤ B) :
    ∀ᵐ ρ ∂volume.restrict (Icc r R),
      (∀ n, IntegrableOn (fun t => (riemannianCurveSpeed g
        (fun s => ι (u n (circleMap 0 ρ (2 * Real.pi * s - Real.pi)))) t) ^ 2) (Icc (0 : ℝ) 1)) ∧
      (∀ n, IntegrableOn (fun t =>
        ‖deriv (fun s => q n (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t‖ ^ 2)
          (Icc (0 : ℝ) 1)) ∧
      ∃ (σ : ℕ → ℕ) (C : ℝ), StrictMono σ ∧
        (∀ n, (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
          (fun s => ι (u (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi)))) t) ^ 2) ≤ C) ∧
        (∀ n, (∫ t in Icc (0 : ℝ) 1,
          ‖deriv (fun s => q (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t‖ ^ 2) ≤ C) := by
  choose Ku hKu using huLip
  choose Kq hKq using hqLip
  let c : ℝ → ℝ → ℂ := fun ρ t => circleMap 0 ρ (2 * Real.pi * t - Real.pi)
  have hc (ρ : ℝ) : ∃ K : ℝ≥0, LipschitzWith K (c ρ) := by
    have hθ : LipschitzWith (Real.nnabs (2 * Real.pi))
        (fun t : ℝ => 2 * Real.pi * t - Real.pi) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simp only [Real.dist_eq, sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
        Real.coe_nnabs, le_refl]
    exact ⟨_, (lipschitzWith_circleMap 0 ρ).comp hθ⟩
  have hQint (n : ℕ) (ρ : ℝ) : IntegrableOn (fun t =>
      ‖deriv (fun s => q n (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t‖ ^ 2)
        (Icc (0 : ℝ) 1) := by
    obtain ⟨K, hK⟩ := hc ρ
    let : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    have hLip := (hKq n).comp hK
    exact (MemLp.of_bound (aestronglyMeasurable_deriv (q n ∘ c ρ) _)
      (Kq n * K) (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hLip)).norm.integrable_sq
  let dU : ℕ → ℝ → ℝ := fun n ρ => ∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
    (fun s => ι (u n (circleMap 0 ρ (2 * Real.pi * s - Real.pi)))) t) ^ 2
  let dQ : ℕ → ℝ → ℝ := fun n ρ => ∫ t in Icc (0 : ℝ) 1,
    ‖deriv (fun s => q n (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t‖ ^ 2
  have hdU (n : ℕ) := integrableOn_and_integral_circle_speed_sq_le_disk_energy g
    (K := Ku n) (hKu n) hr hrR
  have hdQ (n : ℕ) := Analysis.integrableOn_integral_norm_sq_deriv_circleMap (hKq n) hr hrR
  have hdU0 (n : ℕ) (ρ : ℝ) : 0 ≤ dU n ρ := integral_nonneg fun _ => sq_nonneg _
  have hdQ0 (n : ℕ) (ρ : ℝ) : 0 ≤ dQ n ρ := integral_nonneg fun _ => sq_nonneg _
  have hUi (n : ℕ) : IntegrableOn (dU n) (Icc r R) := (hdU n).2.1
  have hQi (n : ℕ) : IntegrableOn (dQ n) (Icc r R) := hdQ n
  have hsumint (n : ℕ) : IntegrableOn (fun ρ => dU n ρ + dQ n ρ) (Icc r R) :=
    (hUi n).add (hQi n)
  have hsumbound (n : ℕ) : (∫ ρ in Icc r R, dU n ρ + dQ n ρ) ≤ (4 * Real.pi * R) * B := by
    rw [integral_add (hUi n) (hQi n)]
    have hqupper := Analysis.integral_norm_sq_deriv_circleMap_radial_le (hKq n) hr hrR
    have hqnonneg : 0 ≤ ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ (q n) z‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hR : 0 < R := hr.trans_le hrR
    have hfactor : 2 * Real.pi * R ≤ 4 * Real.pi * R := by
      nlinarith [mul_pos Real.pi_pos hR]
    calc
      _ ≤ (4 * Real.pi * R) *
          (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, diskMapEnergyDensity g (ι ∘ u n) z) +
          (2 * Real.pi * R) *
          (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ (q n) z‖ ^ 2) :=
        add_le_add (hdU n).2.2 hqupper
      _ ≤ (4 * Real.pi * R) *
          ((∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, diskMapEnergyDensity g (ι ∘ u n) z) +
          (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ (q n) z‖ ^ 2)) := by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hfactor hqnonneg)
      _ ≤ _ := mul_le_mul_of_nonneg_left (henergy n) (by positivity)
  rcases lt_or_eq_of_le hrR with hlt | heq
  · let μ := volume.restrict (Icc r R)
    have hμ : μ ≠ 0 := by
      intro h
      have hz := congrArg (fun m : Measure ℝ => m univ) h
      have hp : 0 < volume (Icc r R) := by simp [Real.volume_Icc, hlt]
      exact hp.ne' (by
        simpa only [μ, Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using hz)
    let : NeZero μ := ⟨hμ⟩
    have hb := MeasureTheory.ae_exists_subseq_bounded_of_integral_bound hsumint
      (fun n => Eventually.of_forall fun ρ => add_nonneg (hdU0 n ρ) (hdQ0 n ρ)) hsumbound
    filter_upwards [hb, ae_all_iff.mpr (fun n => (hdU n).1)] with ρ hρ hρU
    obtain ⟨σ, C, hσ, hσb⟩ := hρ
    exact ⟨hρU, fun n => hQint n ρ, σ, C, hσ,
      fun n => (le_add_of_nonneg_right (hdQ0 (σ n) ρ)).trans (hσb n),
      fun n => (le_add_of_nonneg_left (hdU0 (σ n) ρ)).trans (hσb n)⟩
  · subst heq
    rw [MeasureTheory.ae_iff]
    exact measure_mono_null (Set.subset_univ _) (by simp)


theorem exists_radius_subseq_circle_energy_and_uniform_convergence
    [PseudoMetricSpace X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ι : X → M)
    (hι : ∀ x y, edist x y = riemannianEDistOf g (ι x) (ι y))
    (u : ℕ → ℂ → X) (v : ℂ → X) (q : ℕ → ℂ → F) (f : ℂ → F)
    (huLip : ∀ n, ∃ K : ℝ≥0, ∀ z z',
      riemannianEDistOf g (ι (u n z)) (ι (u n z')) ≤ (K : ℝ≥0∞) * edist z z')
    (hqLip : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (q n))
    {r R B : ℝ} (hr : 0 < r) (hrR : r < R)
    (hv : ContinuousOn v {z : ℂ | ‖z‖ ∈ Icc r R})
    (hf : ContinuousOn f {z : ℂ | ‖z‖ ∈ Icc r R})
    (huae : ∀ᵐ z ∂volume.restrict {z : ℂ | ‖z‖ ∈ Icc r R},
      Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (hqae : ∀ᵐ z ∂volume.restrict {z : ℂ | ‖z‖ ∈ Icc r R},
      Tendsto (fun n => q n z) atTop (𝓝 (f z)))
    (henergy : ∀ n,
      (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, diskMapEnergyDensity g (ι ∘ u n) z) +
        (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ (q n) z‖ ^ 2) ≤ B) :
    ∃ ρ ∈ Icc r R, ∃ (σ : ℕ → ℕ) (C : ℝ), StrictMono σ ∧
      (∀ n, IntegrableOn (fun t => (riemannianCurveSpeed g
        (fun s => ι (u (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi)))) t) ^ 2)
          (Icc (0 : ℝ) 1)) ∧
      (∀ n, IntegrableOn (fun t =>
        ‖deriv (fun s => q (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t‖ ^ 2)
          (Icc (0 : ℝ) 1)) ∧
      (∀ n, (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
        (fun s => ι (u (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi)))) t) ^ 2) ≤ C) ∧
      (∀ n, (∫ t in Icc (0 : ℝ) 1,
        ‖deriv (fun s => q (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t‖ ^ 2) ≤ C) ∧
      TendstoUniformlyOn (fun n t => u (σ n) (circleMap 0 ρ (2 * Real.pi * t - Real.pi)))
        (fun t => v (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun n t => q (σ n) (circleMap 0 ρ (2 * Real.pi * t - Real.pi)))
        (fun t => f (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) atTop (Icc 0 1) := by
  choose Ku hKu using huLip
  choose Kq hKq using hqLip
  let c : ℝ → ℝ → ℂ := fun ρ t => circleMap 0 ρ (2 * Real.pi * t - Real.pi)
  have hc (ρ : ℝ) : ∃ K : ℝ≥0, LipschitzWith K (c ρ) := by
    have hθ : LipschitzWith (Real.nnabs (2 * Real.pi))
        (fun t : ℝ => 2 * Real.pi * t - Real.pi) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simp only [Real.dist_eq, sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
        Real.coe_nnabs, le_refl]
    exact ⟨_, (lipschitzWith_circleMap 0 ρ).comp hθ⟩
  let μ := volume.restrict (Icc r R)
  have hμ : μ ≠ 0 := by
    intro h
    have hz := congrArg (fun m : Measure ℝ => m univ) h
    have hp : 0 < volume (Icc r R) := by simp [Real.volume_Icc, hrR]
    exact hp.ne' (by
      simpa only [μ, Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using hz)
  let : NeZero μ := ⟨hμ⟩
  have hb := ae_exists_subseq_circle_energy_bound g ι u q
    (fun n => ⟨Ku n, hKu n⟩) (fun n => ⟨Kq n, hKq n⟩) hr hrR.le henergy
  have hs : MeasurableSet {z : ℂ | ‖z‖ ∈ Icc r R} :=
    measurableSet_Icc.preimage continuous_norm.measurable
  have huconv := Analysis.ae_ae_comp_circleMap_normalized
    ((ae_restrict_iff' hs).mp huae) hr (R := R)
  have hqconv := Analysis.ae_ae_comp_circleMap_normalized
    ((ae_restrict_iff' hs).mp hqae) hr (R := R)
  obtain ⟨ρ, hρ, hρb, hρu, hρq⟩ :=
    (ae_restrict_mem measurableSet_Icc |>.and (hb.and (huconv.and hqconv))).exists
  obtain ⟨hintU, hintQ, σ, C, hσ, hσU, hσQ⟩ := hρb
  have hcloop (t : ℝ) : c ρ t ∈ {z : ℂ | ‖z‖ ∈ Icc r R} := by
    simpa only [mem_ofPred_eq, c, norm_circleMap_zero, abs_of_pos (hr.trans_le hρ.1)] using hρ
  obtain ⟨Kc, hKc⟩ := hc ρ
  have huAE : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      Tendsto (fun n => u (σ n) (c ρ t)) atTop (𝓝 (v (c ρ t))) :=
    hρu.mono fun t ht => (ht (hcloop t)).comp hσ.tendsto_atTop
  have hqAE : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      Tendsto (fun n => q (σ n) (c ρ t)) atTop (𝓝 (f (c ρ t))) :=
    hρq.mono fun t ht => (ht (hcloop t)).comp hσ.tendsto_atTop
  have huCurveLip (n : ℕ) : ∃ K : ℝ≥0, ∀ s t,
      riemannianEDistOf g (ι (u (σ n) (c ρ s))) (ι (u (σ n) (c ρ t))) ≤
        (K : ℝ≥0∞) * edist s t := by
    refine ⟨Ku (σ n) * Kc, fun s t => ?_⟩
    calc
      riemannianEDistOf g (ι (u (σ n) (c ρ s))) (ι (u (σ n) (c ρ t)))
          ≤ (Ku (σ n) : ℝ≥0∞) * edist (c ρ s) (c ρ t) := hKu (σ n) _ _
      _ ≤ (Ku (σ n) : ℝ≥0∞) * ((Kc : ℝ≥0∞) * edist s t) :=
        mul_le_mul_of_nonneg_left (hKc s t) (by positivity)
      _ = ((Ku (σ n) * Kc : ℝ≥0) : ℝ≥0∞) * edist s t := by
        push_cast
        ring
  have hcontV : ContinuousOn (v ∘ c ρ) (Icc (0 : ℝ) 1) :=
    hv.comp hKc.continuous.continuousOn (fun t _ => hcloop t)
  have hcontF : ContinuousOn (f ∘ c ρ) (Icc (0 : ℝ) 1) :=
    hf.comp hKc.continuous.continuousOn (fun t _ => hcloop t)
  refine ⟨ρ, hρ, σ, C, hσ, fun n => hintU (σ n), fun n => hintQ (σ n), hσU, hσQ, ?_, ?_⟩
  · exact tendstoUniformlyOn_of_ae_tendsto_of_intrinsic_curve_energy_bound g ι hι
      (fun n => u (σ n) ∘ c ρ) (v ∘ c ρ) huCurveLip zero_lt_one
      (fun n => hintU (σ n)) hσU hcontV huAE
  · exact Analysis.tendstoUniformlyOn_of_ae_tendsto_of_curve_energy_bound
      (fun n => q (σ n) ∘ c ρ) (f ∘ c ρ)
      (fun n => ⟨_, (hKq (σ n)).comp hKc⟩) zero_lt_one hσQ hcontF hqAE

end DifferentialGeometry.Geometry
