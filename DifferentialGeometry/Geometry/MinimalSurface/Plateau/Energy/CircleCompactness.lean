import DifferentialGeometry.Analysis.Integration.Integral.Subsequence
import DifferentialGeometry.Analysis.Sobolev.Interval.EnergyCompactness
import DifferentialGeometry.Geometry.Metric.CurveEnergy.Compactness
import DifferentialGeometry.Geometry.Metric.CurveEnergy.Composition
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.IntrinsicPolar
import DifferentialGeometry.Topology.LoopSpace.CircleParameter
import DifferentialGeometry.Topology.UniformConvergence
import DifferentialGeometry.Geometry.Metric.CurveEnergy.CircleCompactness

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem ae_exists_subseq_uniform_circle_energy_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℕ → ℂ → M)
    (hLip : ∀ n, ∃ K : ℝ≥0, ∀ z z',
      riemannianEDistOf g (u n z) (u n z') ≤ (K : ℝ≥0∞) * edist z z')
    {r R B : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (henergy : ∀ n, (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, diskMapEnergyDensity g (u n) z) ≤ B) :
    ∀ᵐ ρ ∂volume.restrict (Icc r R),
      (∀ n, IntegrableOn (fun t => (riemannianCurveSpeed g
        (fun s => u n (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t) ^ 2) (Icc (0 : ℝ) 1)) ∧
      ∃ (σ : ℕ → ℕ) (C : ℝ), StrictMono σ ∧ ∀ n,
        (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
          (fun s => u (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t) ^ 2) ≤ C := by
  have h := DifferentialGeometry.Geometry.ae_exists_subseq_circle_energy_bound
    (X := M) (F := ℝ) (B := B) g id u (fun _ _ => (0 : ℝ)) hLip
    (fun _ => ⟨0, LipschitzWith.of_dist_le_mul fun _ _ => by simp⟩) hr hrR ?_
  · filter_upwards [h] with ρ hρ
    obtain ⟨hint, -, σ, C, hσ, hσU, -⟩ := hρ
    exact ⟨hint, σ, C, hσ, hσU⟩
  · intro n
    simpa using henergy n

theorem exists_radius_subseq_circle_energy_bound_and_ae_tendsto
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℕ → ℂ → M) (v : ℂ → M)
    (hLip : ∀ n, ∃ K : ℝ≥0, ∀ z z',
      riemannianEDistOf g (u n z) (u n z') ≤ (K : ℝ≥0∞) * edist z z')
    {r R B : ℝ} (hr : 0 < r) (hrR : r < R)
    (hae : ∀ᵐ z ∂volume.restrict {z : ℂ | ‖z‖ ∈ Icc r R},
      Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (henergy : ∀ n, (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, diskMapEnergyDensity g (u n) z) ≤ B) :
    ∃ ρ ∈ Icc r R, ∃ (σ : ℕ → ℕ) (C : ℝ), StrictMono σ ∧
      (∀ n, IntegrableOn (fun t => (riemannianCurveSpeed g
        (fun s => u (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t) ^ 2) (Icc (0 : ℝ) 1)) ∧
      (∀ n, (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
        (fun s => u (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t) ^ 2) ≤ C) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        Tendsto (fun n => u (σ n) (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) atTop
          (𝓝 (v (circleMap 0 ρ (2 * Real.pi * t - Real.pi))))) := by
  have hb := DifferentialGeometry.Geometry.ae_exists_subseq_circle_energy_bound
    (X := M) (F := ℝ) (B := B) g id u (fun _ _ => (0 : ℝ)) hLip
    (fun _ => ⟨0, LipschitzWith.of_dist_le_mul fun _ _ => by simp⟩) hr hrR.le ?_
  · have hs : MeasurableSet {z : ℂ | ‖z‖ ∈ Icc r R} :=
      measurableSet_Icc.preimage continuous_norm.measurable
    have hc := Analysis.ae_ae_comp_circleMap_normalized
      ((ae_restrict_iff' hs).mp hae) hr (R := R)
    let μ := volume.restrict (Icc r R)
    have hμ : μ ≠ 0 := by
      intro hzero
      have hz := congrArg (fun m : Measure ℝ => m univ) hzero
      have hp : 0 < volume (Icc r R) := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      exact hp.ne' (by
        simpa only [μ, Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using hz)
    let : NeZero μ := ⟨hμ⟩
    obtain ⟨ρ, hρ, hbρ, hcρ⟩ :=
      (ae_restrict_mem measurableSet_Icc |>.and (hb.and hc)).exists
    obtain ⟨hint, -, σ, C, hσ, hσb, -⟩ := hbρ
    refine ⟨ρ, hρ, σ, C, hσ, fun n => hint (σ n), hσb, ?_⟩
    refine hcρ.mono fun t ht => ?_
    have hcloop : circleMap 0 ρ (2 * Real.pi * t - Real.pi) ∈
        {z : ℂ | ‖z‖ ∈ Icc r R} := by
      simpa only [mem_ofPred_eq, norm_circleMap_zero,
        abs_of_pos (hr.trans_le hρ.1)] using hρ
    exact (ht hcloop).comp hσ.tendsto_atTop
  · intro n
    simpa using henergy n

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M] [PseudoMetricSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_radius_subseq_uniform_circle_convergence_of_paired_energy_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ι : X → M) (hι : ∀ x y, edist x y = riemannianEDistOf g (ι x) (ι y))
    (u : ℕ → ℂ → X) (v : ℂ → X) (q : ℕ → ℂ → F) (f : ℂ → F)
    (huLip : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (u n))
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
      (∀ n,
        (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
          (fun s => ι (u (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi)))) t) ^ 2) +
        (∫ t in Icc (0 : ℝ) 1,
          ‖deriv (fun s => q (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t‖ ^ 2) ≤ C) ∧
      TendstoUniformlyOn (fun n t => u (σ n) (circleMap 0 ρ (2 * Real.pi * t - Real.pi)))
        (fun t => v (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) atTop (Icc (0 : ℝ) 1) ∧
      TendstoUniformlyOn (fun n t => q (σ n) (circleMap 0 ρ (2 * Real.pi * t - Real.pi)))
        (fun t => f (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) atTop (Icc (0 : ℝ) 1) := by
  choose Ku hKu using huLip
  obtain ⟨ρ, hρ, σ, C, hσ, hintU, hintQ, hσU, hσQ, huUnif, hqUnif⟩ :=
    DifferentialGeometry.Geometry.exists_radius_subseq_circle_energy_and_uniform_convergence
      (X := X) (F := F) g ι hι u v q f
      (fun n => ⟨Ku n, fun z z' => by rw [← hι]; exact hKu n z z'⟩)
      hqLip hr hrR hv hf huae hqae henergy
  refine ⟨ρ, hρ, σ, 2 * C, hσ, hintU, hintQ, ?_, huUnif, hqUnif⟩
  intro n
  have hu0 : 0 ≤ ∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
      (fun s => ι (u (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi)))) t) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hq0 : 0 ≤ ∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun s => q (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  linarith [hσU n, hσQ n]

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M] [PseudoMetricSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_compact_probe_circle_recovery_data
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ι : X → M) (hι : ∀ x y, edist x y = riemannianEDistOf g (ι x) (ι y))
    {P : M → F} (hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 P) (hPc : HasCompactSupport P)
    (ψ : F → M) {O : Set X} (hO : IsOpen O)
    (hleft : ∀ x ∈ O, ψ (P (ι x)) = ι x)
    (u : ℕ → ℂ → X) (V : ℂ → X) (q : ℕ → ℂ → F)
    (huLip : ∀ n, ∃ L : ℝ≥0, LipschitzWith L (u n))
    (hqLip : ∀ n, ∃ L : ℝ≥0, LipschitzWith L (q n))
    {r R B : ℝ} (hr : 0 < r) (hrR : r < R)
    (hV : ContinuousOn V {z : ℂ | ‖z‖ ∈ Icc r R})
    (hVO : MapsTo V {z : ℂ | ‖z‖ ∈ Icc r R} O)
    {K : Set F} (hVK : MapsTo (fun z => P (ι (V z)))
      {z : ℂ | ‖z‖ ∈ Icc r R} (interior K))
    (huae : ∀ᵐ z ∂volume.restrict {z : ℂ | ‖z‖ ∈ Icc r R},
      Tendsto (fun n => u n z) atTop (𝓝 (V z)))
    (hqae : ∀ᵐ z ∂volume.restrict {z : ℂ | ‖z‖ ∈ Icc r R},
      Tendsto (fun n => q n z) atTop (𝓝 (P (ι (V z)))))
    (henergy : ∀ n,
      (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, diskMapEnergyDensity g (ι ∘ u n) z) +
        (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ (q n) z‖ ^ 2) ≤ B) :
    ∃ ρ ∈ Icc r R, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ Kp : ℕ → ℝ≥0, (∀ n, LipschitzWith (Kp n) (fun z => P (ι (u (σ n) z)))) ∧
      Tendsto (fun n => ∫ t in Icc (0 : ℝ) 1,
        ‖q (σ n) (circleMap 0 ρ (2 * Real.pi * t - Real.pi)) -
          P (ι (u (σ n) (circleMap 0 ρ (2 * Real.pi * t - Real.pi))))‖ ^ 2) atTop (𝓝 0) ∧
      (∃ D : ℝ, ∀ n, (∫ t in Icc (0 : ℝ) 1,
        ‖deriv (fun s => q (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t‖ ^ 2 +
          ‖deriv (fun s => P (ι (u (σ n)
            (circleMap 0 ρ (2 * Real.pi * s - Real.pi))))) t‖ ^ 2) ≤ D) ∧
      (∀ᶠ n in atTop, MapsTo (fun z => P (ι (u (σ n) z))) (sphere (0 : ℂ) ρ) K) ∧
      (∀ᶠ n in atTop, ∀ z ∈ sphere (0 : ℂ) ρ,
        ψ (P (ι (u (σ n) z))) = ι (u (σ n) z)) := by
  classical
  obtain ⟨CP, _, hCP⟩ := exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport g hP hPc
  let Q : X → F := P ∘ ι
  have hQ : LipschitzWith CP Q := by
    intro x y
    exact (hCP (ι x) (ι y)).trans_eq (by rw [← hι])
  choose Cu hCu using huLip
  choose Cq hCq using hqLip
  have hQV : ContinuousOn (Q ∘ V) {z : ℂ | ‖z‖ ∈ Icc r R} :=
    hQ.continuous.comp_continuousOn hV
  obtain ⟨ρ, hρ, σ, C, hσ, huInt, hqInt, hsum, huUnif, hqUnif⟩ :=
    exists_radius_subseq_uniform_circle_convergence_of_paired_energy_bound
      g ι hι u V q (Q ∘ V) (fun n => ⟨Cu n, hCu n⟩) (fun n => ⟨Cq n, hCq n⟩)
      hr hrR hV hQV huae hqae henergy
  let c : ℝ → ℂ := fun t => circleMap 0 ρ (2 * Real.pi * t - Real.pi)
  have hρpos := hr.trans_le hρ.1
  have hc : Continuous c := by fun_prop
  have hcAnn (t : ℝ) : c t ∈ {z : ℂ | ‖z‖ ∈ Icc r R} := by
    simpa only [c, mem_ofPred_eq, norm_circleMap_zero, abs_of_pos hρpos] using hρ
  have hVcurve : ContinuousOn (V ∘ c) (Icc (0 : ℝ) 1) :=
    hV.comp hc.continuousOn (fun t _ => hcAnn t)
  have hQcurve : ContinuousOn (Q ∘ V ∘ c) (Icc (0 : ℝ) 1) :=
    hQ.continuous.comp_continuousOn hVcurve
  have hpUnif : TendstoUniformlyOn (fun n t => Q (u (σ n) (c t)))
      (fun t => Q (V (c t))) atTop (Icc (0 : ℝ) 1) :=
    hQ.uniformContinuous.comp_tendstoUniformlyOn huUnif
  have hpLip (n : ℕ) : LipschitzWith (CP * Cu (σ n)) (Q ∘ u (σ n)) :=
    hQ.comp (hCu (σ n))
  have hgap := Analysis.tendsto_integral_curve_gap_sq_of_uniform_convergence
    (fun n => (hCq (σ n)).continuous.comp hc)
    (fun n => (hpLip n).continuous.comp hc) hqUnif hpUnif
  have hpKcurve := hpUnif.eventually_mapsTo_of_isCompact isCompact_Icc hQcurve isOpen_interior
    (fun t _ => hVK (hcAnn t))
  have huOcurve := huUnif.eventually_mapsTo_of_isCompact isCompact_Icc hVcurve hO
    (fun t _ => hVO (hcAnn t))
  have hpK : ∀ᶠ n in atTop, MapsTo (fun z => P (ι (u (σ n) z))) (sphere (0 : ℂ) ρ) K := by
    filter_upwards [hpKcurve] with n hn z hz
    obtain ⟨t, ht, rfl⟩ := Analysis.exists_circle_parameter_eq_of_mem_sphere hρpos hz
    exact interior_subset (hn ht)
  have hboundary : ∀ᶠ n in atTop, ∀ z ∈ sphere (0 : ℂ) ρ,
      ψ (P (ι (u (σ n) z))) = ι (u (σ n) z) := by
    filter_upwards [huOcurve] with n hn z hz
    obtain ⟨t, ht, rfl⟩ := Analysis.exists_circle_parameter_eq_of_mem_sphere hρpos hz
    exact hleft _ (hn ht)
  obtain ⟨Ccurve, _, hcurve⟩ := exists_curve_energy_bound_of_contMDiff_of_hasCompactSupport g hP hPc
  have hcLip : ∃ L : ℝ≥0, LipschitzWith L c := by
    have hθ : LipschitzWith (Real.nnabs (2 * Real.pi))
        (fun t : ℝ => 2 * Real.pi * t - Real.pi) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simp only [Real.dist_eq, sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
        Real.coe_nnabs, le_refl]
    exact ⟨_, (lipschitzWith_circleMap 0 ρ).comp hθ⟩
  obtain ⟨Lc, hLc⟩ := hcLip
  have hOrigLip (n : ℕ) : ∀ s t,
      riemannianEDistOf g (ι (u (σ n) (c s))) (ι (u (σ n) (c t))) ≤
        (Cu (σ n) * Lc : ℝ≥0∞) * edist s t := by
    intro s t
    rw [← hι]
    exact ((hCu (σ n)).comp hLc) s t
  have hpInt (n : ℕ) := (hcurve (ι ∘ u (σ n) ∘ c) (Cu (σ n) * Lc)
    (hOrigLip n)).2.2 (Icc (0 : ℝ) 1) (huInt n)
  have hbound (n : ℕ) : (∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun s => q (σ n) (c s)) t‖ ^ 2 +
        ‖deriv (fun s => P (ι (u (σ n) (c s)))) t‖ ^ 2) ≤
        (1 + (Ccurve : ℝ) ^ 2) * C := by
    have hu0 : 0 ≤ ∫ t in Icc (0 : ℝ) 1,
        (riemannianCurveSpeed g (ι ∘ u (σ n) ∘ c) t) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hq0 : 0 ≤ ∫ t in Icc (0 : ℝ) 1,
        ‖deriv (fun s => q (σ n) (c s)) t‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hsum' := hsum n
    change (∫ t in Icc (0 : ℝ) 1,
      (riemannianCurveSpeed g (ι ∘ u (σ n) ∘ c) t) ^ 2) +
      (∫ t in Icc (0 : ℝ) 1, ‖deriv (fun s => q (σ n) (c s)) t‖ ^ 2) ≤ C at hsum'
    have huB := (le_add_of_nonneg_right hq0).trans hsum'
    have hqB := (le_add_of_nonneg_left hu0).trans hsum'
    have hqi : IntegrableOn (fun t => ‖deriv (fun s => q (σ n) (c s)) t‖ ^ 2)
        (Icc (0 : ℝ) 1) := hqInt n
    have hpi : IntegrableOn (fun t => ‖deriv (fun s => P (ι (u (σ n) (c s)))) t‖ ^ 2)
        (Icc (0 : ℝ) 1) := (hpInt n).1
    rw [integral_add hqi hpi]
    exact (add_le_add hqB ((hpInt n).2.trans
      (mul_le_mul_of_nonneg_left huB (sq_nonneg _)))).trans_eq (by ring)
  exact ⟨ρ, hρ, σ, hσ, fun n => CP * Cu (σ n), hpLip, hgap,
    ⟨(1 + (Ccurve : ℝ) ^ 2) * C, hbound⟩, hpK, hboundary⟩

end DifferentialGeometry.Geometry

end

end
