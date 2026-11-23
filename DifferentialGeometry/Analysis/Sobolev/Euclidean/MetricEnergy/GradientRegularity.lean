module

public import DifferentialGeometry.Analysis.Asymptotics.PowerDecay
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.Harmonic.Comparison
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.CampanatoGradient
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.MetricEnergy.HolderRegularity
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section

section

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open DifferentialGeometry.Analysis
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_gradient_excess_power_bound_of_harmonic_error_power_bound
    {z : V → F} {R σ A q : ℝ} (hσ : 0 < σ) (hσR : 2 * σ ≤ R)
    (hA : 0 ≤ A) (hq : 0 ≤ q) (hq4 : q < 4)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : V) R))
    (happrox : ∀ c ∈ ball (0 : V) σ, ∀ r : ℝ, 0 < r → r ≤ σ →
      ∃ (h : V → F) (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) (ball c r)),
        (∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (ball c r) φ →
          (∫ x in ball c r, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
        (∑ i, ∫ x in ball c r, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤ A * r ^ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c ∈ ball (0 : V) σ, ∀ r : ℝ, 0 < r → r ≤ σ →
      (∑ i, ∫ x in ball c r,
        ‖(hz i).weakGrad x - ⨍ y in ball c r, (hz i).weakGrad y‖ ^ 2) ≤ K * r ^ q := by
  let M := ∑ i, ∫ x in ball (0 : V) R, ‖(hz i).weakGrad x‖ ^ 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  obtain ⟨K, hK, hpower⟩ := exists_uniform_radius_power_bound_of_decay
    (M := M) (p := 4) (q := q) hσ (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (0 : ℝ) ≤ 16384) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16386) hA) hM hq hq4
  refine ⟨K, hK, ?_⟩
  intro c hc r hr hrσ
  have hball : ball c σ ⊆ ball (0 : V) R := by
    intro x hx
    have hxc := mem_ball.mp hx
    have hc0 := mem_ball_zero_iff.mp hc
    have hn : ‖x‖ ≤ dist x c + ‖c‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - c) c
    exact mem_ball_zero_iff.mpr (by linarith)
  let : IsFiniteMeasure (volume.restrict (ball c σ)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let Ex (s : ℝ) := ∑ i, ∫ x in ball c s,
    ‖(hz i).weakGrad x - ⨍ y in ball c s, (hz i).weakGrad y‖ ^ 2
  have hLp (i : ι) : MemLp (hz i).weakGrad 2 (volume.restrict (ball c σ)) :=
    (hz i).weakGrad_memLp.mono_measure (Measure.restrict_mono_set volume hball)
  have hmono : MonotoneOn Ex (Ioc (0 : ℝ) σ) := by
    intro a ha b hb hab
    exact Finset.sum_le_sum fun i _ =>
      monotoneOn_integral_norm_sub_average_sq_ball (hLp i) ha hb hab
  have hEx : 0 ≤ Ex σ := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have hExM : Ex σ ≤ M := by
    apply Finset.sum_le_sum
    intro i hi
    have h := integral_norm_sub_average_sq_le_integral_norm_sub_sq (hLp i) (0 : V)
    simp only [sub_zero] at h
    exact h.trans (setIntegral_mono_set (hz i).weakGrad_memLp.norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hball))
  apply hpower Ex hmono hEx hExM _ r ⟨hr, hrσ⟩
  intro a ha s hs hsa
  have haR : ball c a ⊆ ball (0 : V) R := (ball_subset_ball ha.2).trans hball
  let hza (i : ι) := (hz i).restrict isOpen_ball haR
  obtain ⟨h, hh, hEuler, herr⟩ := happrox c hc a ha.1 ha.2
  have hexcess := integral_weakGrad_sub_average_sq_le_of_harmonic_comparison
    ha.1 hs.le (by linarith : s ≤ a / 8) hza hh hEuler
  have hratio : 0 ≤ s / a ∧ s / a ≤ 1 :=
    ⟨div_nonneg hs.le ha.1.le, (div_le_one ha.1).mpr (by linarith)⟩
  have hcoef : 2 + 16384 * (s / a) ^ 4 ≤ 16386 := by
    have hp := pow_le_one₀ hratio.1 hratio.2 (n := 4)
    linarith
  have hD0 : 0 ≤ ∑ i, ∫ x in ball c a, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have herror : (2 + 16384 * (s / a) ^ 4) *
      (∑ i, ∫ x in ball c a, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤
      (16386 * A) * a ^ q := by
    exact ((mul_le_mul_of_nonneg_right hcoef hD0).trans
      (mul_le_mul_of_nonneg_left herr (by norm_num))).trans_eq (by ring)
  simpa only [Ex, hza, DeGiorgi.MemW1pWitness.restrict, Real.rpow_ofNat] using
    hexcess.trans (add_le_add le_rfl herror)

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_contDiffOn_one_of_harmonic_error_power_bound
    {z : V → F} {R σ A q : ℝ} (hσ : 0 < σ) (hσR : 2 * σ ≤ R)
    (hA : 0 ≤ A) (hq2 : 2 < q) (hq4 : q < 4)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : V) R))
    (hzc : ContinuousOn z (ball (0 : V) R))
    (happrox : ∀ c ∈ ball (0 : V) σ, ∀ r : ℝ, 0 < r → r ≤ σ →
      ∃ (h : V → F) (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) (ball c r)),
        (∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (ball c r) φ →
          (∫ x in ball c r, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
        (∑ i, ∫ x in ball c r, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤ A * r ^ q) :
    ContDiffOn ℝ 1 z (ball (0 : V) (σ / 2)) ∧
      ∃ (G : ι → V → V) (C : ι → ℝ),
        (∀ i, 0 ≤ C i) ∧
        (∀ i, G i =ᵐ[volume.restrict (ball (0 : V) (σ / 2))] (hz i).weakGrad) ∧
        (∀ i, ∀ x ∈ ball (0 : V) (σ / 2),
          HasFDerivAt (fun y => z y i) (innerSL ℝ (G i x)) x) ∧
        ∀ i, ∀ x ∈ ball (0 : V) (σ / 2), ∀ y ∈ ball (0 : V) (σ / 2),
          ‖G i x - G i y‖ ≤ C i * ‖x - y‖ ^ ((q - 2) / 2) := by
  obtain ⟨K, hK, hpower⟩ := exists_gradient_excess_power_bound_of_harmonic_error_power_bound
    hσ hσR hA (by linarith : 0 ≤ q) hq4 hz happrox
  have hσR' : σ ≤ R := by linarith
  have hball : ball (0 : V) σ ⊆ ball (0 : V) R := ball_subset_ball hσR'
  have hα : 0 < (q - 2) / 2 := by linarith
  have hα1 : (q - 2) / 2 ≤ 1 := by linarith
  obtain ⟨G, C, hC, hGae, hGc, hHolder⟩ := exists_holder_representative_of_gradient_excess_bound
    hσ hα hα1 hK
    (fun i => (hz i).weakGrad_memLp.mono_measure (Measure.restrict_mono_set volume hball))
    (by
      intro b
      have hb := hpower b.center (b.subset_ball (mem_ball_self b.radius_pos))
        b.radius b.radius_pos b.radius_le
      have he : 2 + 2 * ((q - 2) / 2) = q := by ring
      simpa only [he] using hb)
  have hhalf : ball (0 : V) (σ / 2) ⊆ ball (0 : V) σ := ball_subset_ball (by linarith)
  have hhalfR : ball (0 : V) (σ / 2) ⊆ ball (0 : V) R := hhalf.trans hball
  let hzh (i : ι) := (hz i).restrict isOpen_ball hhalfR
  have hG (i : ι) : G i =ᵐ[volume.restrict (ball (0 : V) (σ / 2))] (hzh i).weakGrad :=
    ae_restrict_of_ae_restrict_of_subset hhalf (hGae i)
  have hzi (i : ι) : ContinuousOn (fun x => z x i) (ball (0 : V) (σ / 2)) :=
    (PiLp.continuous_apply 2 _ i).comp_continuousOn (hzc.mono hhalfR)
  have hdiff (i : ι) : ContDiffOn ℝ 1 (fun x => z x i) (ball (0 : V) (σ / 2)) :=
    (hzh i).contDiffOn_one_of_continuousOn_weakGrad isOpen_ball (hzi i) (hGc i) (hG i)
  refine ⟨PiLp.contDiff_toLp.comp_contDiffOn (contDiffOn_pi.mpr hdiff), G, C, hC, hG, ?_, hHolder⟩
  intro i x hx
  exact (hzh i).hasFDerivAt_of_continuousOn_weakGrad isOpen_ball (hzi i) (hGc i) (hG i) hx

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {m : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin m)

theorem exists_contDiffOn_one_of_continuous_metric_minimizer
    {z : V → F} {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : V) R))
    (hzc : ContinuousOn z (ball (0 : V) R)) (hz0 : z 0 = 0)
    (B : F → F →L[ℝ] F →L[ℝ] ℝ) {L : ℝ≥0}
    (hBLip : LipschitzOnWith L B (closedBall (0 : F) a))
    (hsym : ∀ y ∈ closedBall (0 : F) a, ∀ v w, B y v w = B y w v)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoerce : ∀ y ∈ closedBall (0 : F) a, ∀ v, lam * ‖v‖ ^ 2 ≤ B y v v)
    (hmin : ∀ (c : V) (s : ℝ), 0 < s → ‖c‖ + s < R →
      ∀ (q : V → F) (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (ball c s)),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - z x i) (ball c s)) →
      (∀ᵐ x ∂volume.restrict (ball c s), q x ∈ closedBall (0 : F) a) →
      (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball c s, B (z x)
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball c s, B (q x)
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)))) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ContDiffOn ℝ 1 z (ball (0 : V) r) ∧
      ∃ (G : Fin m → V → V) (C : Fin m → ℝ),
        (∀ i, 0 ≤ C i) ∧
        (∀ i, G i =ᵐ[volume.restrict (ball (0 : V) r)] (hz i).weakGrad) ∧
        (∀ i, ∀ x ∈ ball (0 : V) r, HasFDerivAt (fun y => z y i) (innerSL ℝ (G i x)) x) ∧
        ∀ i, ∀ x ∈ ball (0 : V) r, ∀ y ∈ ball (0 : V) r,
          ‖G i x - G i y‖ ≤ C i * ‖x - y‖ ^ ((1 : ℝ) / 8) := by
  have h0 : (0 : F) ∈ closedBall 0 a := mem_closedBall_self ha.le
  obtain ⟨σ₀, K, H, hσ₀, hσ₀R, hK, hH, hpower, hHolder⟩ :=
    exists_energy_and_holder_bounds_of_continuous_metric_minimizer hR ha hz hzc hz0 B
      hBLip.continuousOn (hsym 0 h0) hlam (hcoerce 0 h0) hmin
  obtain ⟨τ, hτ, hbox⟩ :=
    DifferentialGeometry.Analysis.exists_pos_coordinate_box_subset_of_mem_nhds_zero
      (closedBall_mem_nhds (0 : F) ha)
  obtain ⟨r₀, hr₀, hrange⟩ := DifferentialGeometry.Analysis.exists_source_ball_mapsTo_coordinate_box
    (hzc.continuousAt (ball_mem_nhds _ hR)) hz0 hτ
  let σ := min (r₀ / 3) (σ₀ / 5)
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  have hσr₀ : σ ≤ r₀ / 3 := min_le_left _ _
  have hσσ₀ : σ ≤ σ₀ / 5 := min_le_right _ _
  have hσR : 2 * σ ≤ R := by linarith
  let C₀ := 2 * (L : ℝ) * (m + 1) * H / lam
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  let A := C₀ * K
  have hA : 0 ≤ A := mul_nonneg hC₀ hK
  have happ : ∀ c ∈ ball (0 : V) σ, ∀ r : ℝ, 0 < r → r ≤ σ →
      ∃ (h : V → F) (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) (ball c r)),
        (∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (ball c r) φ →
          (∫ x in ball c r, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
        (∑ i, ∫ x in ball c r, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤
          A * r ^ ((9 : ℝ) / 4) := by
    intro c hc r hr hrσ
    have hc0 : ‖c‖ < σ := mem_ball_zero_iff.mp hc
    have hball : ball c r ⊆ ball (0 : V) R := by
      intro x hx
      have hn : ‖x‖ ≤ dist x c + ‖c‖ := by
        simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - c) c
      exact mem_ball_zero_iff.mpr (by have hd := mem_ball.mp hx; linarith)
    have hball₀ : ball c r ⊆ closedBall (0 : V) r₀ := by
      intro x hx
      have hn : ‖x‖ ≤ dist x c + ‖c‖ := by
        simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - c) c
      exact mem_closedBall_zero_iff.mpr (by have hd := mem_ball.mp hx; linarith)
    have hballH : ball c r ⊆ ball (0 : V) (σ₀ / 2) := by
      intro x hx
      have hn : ‖x‖ ≤ dist x c + ‖c‖ := by
        simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - c) c
      exact mem_ball_zero_iff.mpr (by have hd := mem_ball.mp hx; linarith)
    have hcH : c ∈ ball (0 : V) (σ₀ / 2) := mem_ball_zero_iff.mpr (by linarith)
    let hzr (i : Fin m) := (hz i).restrict isOpen_ball hball
    have hzC : ∀ᵐ x ∂volume.restrict (ball c r), ∀ i, |z x i| ≤ τ := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hrange x (hball₀ hx)
    have hzcC : ∀ i, |z c i| ≤ τ := hrange c (hball₀ (mem_ball_self hr))
    obtain ⟨h, hh, hEuler, herr⟩ := exists_holder_harmonic_comparison_of_metric_minimality hr
      (by norm_num : (0 : ℝ) ≤ 3 / 4) hH hzr (fun _ => τ) hzC B
      (hBLip.mono hbox) hzcC (hsym _ (hbox hzcC)) hlam (hcoerce _ (hbox hzcC))
      (fun x hx => hHolder x (hballH hx) c hcH)
      (fun q hq hqz hqC => hmin c r hr (by linarith) q hq hqz
        (hqC.mono fun x hx => hbox hx))
    have hEp : (∑ i, ∫ x in ball c r, ‖(hz i).weakGrad x‖ ^ 2) ≤ K * r ^ ((3 : ℝ) / 2) :=
      hpower c (mem_ball_zero_iff.mpr (by linarith)) r hr (by linarith)
    have herr' : (∑ i, ∫ x in ball c r, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤
        C₀ * r ^ ((3 : ℝ) / 4) * ∑ i, ∫ x in ball c r, ‖(hz i).weakGrad x‖ ^ 2 := by
      simpa only [hzr, DeGiorgi.MemW1pWitness.restrict, Fintype.card_fin, C₀] using herr
    refine ⟨h, hh, hEuler, herr'.trans ?_⟩
    have hp := mul_le_mul_of_nonneg_left hEp
      (mul_nonneg hC₀ (Real.rpow_nonneg hr.le ((3 : ℝ) / 4)))
    have heq : C₀ * r ^ ((3 : ℝ) / 4) * (K * r ^ ((3 : ℝ) / 2)) = A * r ^ ((9 : ℝ) / 4) := by
      rw [show (9 : ℝ) / 4 = 3 / 4 + 3 / 2 by norm_num, Real.rpow_add hr]
      dsimp only [A]
      ring
    exact hp.trans_eq heq
  obtain ⟨hC1, G, C, hC, hG, hD, hHolderG⟩ := exists_contDiffOn_one_of_harmonic_error_power_bound
    hσ hσR hA (by norm_num : (2 : ℝ) < 9 / 4) (by norm_num : (9 / 4 : ℝ) < 4) hz hzc happ
  refine ⟨σ / 2, half_pos hσ, by linarith, hC1, G, C, hC, hG, hD, ?_⟩
  norm_num only [show (((9 : ℝ) / 4) - 2) / 2 = 1 / 8 by norm_num] at hHolderG
  exact hHolderG

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end
