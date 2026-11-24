module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Integration.Lp.QuadraticLowerSemicontinuity
public import DifferentialGeometry.Analysis.LinearAlgebra.BilinearForm.PositiveSemidefinite
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Gradient.Columns

@[expose] public section

section

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {P X : Type*} [MeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem integral_quadratic_sub_eq
    (B : P → X →L[ℝ] X →L[ℝ] ℝ)
    (hB : ∀ x y, AEStronglyMeasurable (fun t => B t x y) μ)
    {C : ℝ} (hC : ∀ᵐ t ∂μ, ‖B t‖ ≤ C) (u v : Lp X 2 μ) :
    (∫ t, B t ((u - v) t) ((u - v) t) ∂μ) =
      (∫ t, B t (u t) (u t) ∂μ) -
        (∫ t, B t (v t) (u t) ∂μ) -
        (∫ t, B t (u t) (v t) ∂μ) +
        (∫ t, B t (v t) (v t) ∂μ) := by
  have hi (a b : Lp X 2 μ) :=
    integrable_bilinear_of_apply_aestronglyMeasurable B hB hC (Lp.memLp a) (Lp.memLp b)
  calc
    _ = ∫ t, B t (u t) (u t) - B t (v t) (u t) -
        B t (u t) (v t) + B t (v t) (v t) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub u v] with t ht
      simp only [ht, Pi.sub_apply, map_sub, sub_apply]
      ring
    _ = _ := by
      have h₁ := integral_sub (hi u u) (hi v u)
      have h₂ := integral_sub ((hi u u).sub (hi v u)) (hi u v)
      have h₃ := integral_add (((hi u u).sub (hi v u)).sub (hi u v)) (hi v v)
      simp only [Pi.sub_apply] at h₂ h₃
      rw [h₃, h₂, h₁]

theorem tendsto_sum_integral_quadratic_sub_of_weak_of_ae_tendsto
    {ι : Type*} [Fintype ι]
    (B : ℕ → P → X →L[ℝ] X →L[ℝ] ℝ) (B₀ : P → X →L[ℝ] X →L[ℝ] ℝ)
    (hB : ∀ n, AEStronglyMeasurable (B n) μ) (C : ℝ)
    (hC : ∀ n, ∀ᵐ t ∂μ, ‖B n t‖ ≤ C)
    (hconv : ∀ᵐ t ∂μ, Tendsto (fun n => B n t) atTop (𝓝 (B₀ t)))
    (u : ι → ℕ → Lp X 2 μ) (u₀ : ι → Lp X 2 μ)
    (hu : ∀ i (F : Lp X 2 μ →L[ℝ] ℝ),
      Tendsto (fun n => F (u i n)) atTop (𝓝 (F (u₀ i))))
    (henergy : Tendsto (fun n => ∑ i : ι, ∫ t, B n t (u i n t) (u i n t) ∂μ)
      atTop (𝓝 (∑ i : ι, ∫ t, B₀ t (u₀ i t) (u₀ i t) ∂μ))) :
    Tendsto (fun n => ∑ i : ι, ∫ t,
      B n t ((u i n - u₀ i) t) ((u i n - u₀ i) t) ∂μ)
      atTop (𝓝 0) := by
  classical
  have hflip : Continuous (fun A : X →L[ℝ] X →L[ℝ] ℝ => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).continuous
  have hleft (i : ι) := tendsto_integral_bilinear_of_weak_of_ae_tendsto
    B B₀ hB C hC hconv (u i) (u₀ i) (u₀ i) (hu i)
  have hright (i : ι) := tendsto_integral_bilinear_of_weak_of_ae_tendsto
    (fun n t => (B n t).flip) (fun t => (B₀ t).flip)
    (fun n => hflip.comp_aestronglyMeasurable (hB n)) C
    (fun n => (hC n).mono fun t ht => by
      simpa only [ContinuousLinearMap.opNorm_flip] using ht)
    (hconv.mono fun t ht => (hflip.tendsto (B₀ t)).comp ht)
    (u i) (u₀ i) (u₀ i) (hu i)
  have hfixed (i : ι) := tendsto_integral_bilinear_of_weak_of_ae_tendsto
    B B₀ hB C hC hconv (fun _ => u₀ i) (u₀ i) (u₀ i)
    (fun _ => tendsto_const_nhds)
  have hL := tendsto_finsetSum Finset.univ fun i _ => hleft i
  have hR := tendsto_finsetSum Finset.univ fun i _ => hright i
  have hF := tendsto_finsetSum Finset.univ fun i _ => hfixed i
  have hlim := ((henergy.sub hL).sub hR).add hF
  have heq (n : ℕ) :
      (∑ i : ι, ∫ t, B n t ((u i n - u₀ i) t) ((u i n - u₀ i) t) ∂μ) =
        (∑ i : ι, ∫ t, B n t (u i n t) (u i n t) ∂μ) -
        (∑ i : ι, ∫ t, B n t (u₀ i t) (u i n t) ∂μ) -
        (∑ i : ι, ∫ t, B n t (u i n t) (u₀ i t) ∂μ) +
        (∑ i : ι, ∫ t, B n t (u₀ i t) (u₀ i t) ∂μ) := by
    simp_rw [integral_quadratic_sub_eq (B n)
      (fun x y => ((hB n).apply_continuousLinearMap x).apply_continuousLinearMap y)
      (hC n)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simpa only [ContinuousLinearMap.flip_apply, ← heq, sub_self, zero_sub, neg_add_cancel] using hlim

end MeasureTheory

end

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis

private theorem abs_integral_weighted_bilinear_sub_le_energy
    {P V : Type*} [MeasurableSpace P] [AddCommGroup V] [Module ℝ V]
    {μ : Measure P} (B : P → LinearMap.BilinForm ℝ V)
    (hB : ∀ᵐ p ∂μ, LinearMap.IsPosSemidef (B p))
    (x₁ x₂ y₁ y₂ : P → V) (c : P → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ᵐ p ∂μ, |c p| ≤ C)
    (hE : Integrable (fun p => B p (x₁ p) (x₁ p) + B p (x₂ p) (x₂ p)) μ)
    (hR : Integrable (fun p => B p (x₁ p - y₁ p) (x₁ p - y₁ p) +
      B p (x₂ p - y₂ p) (x₂ p - y₂ p)) μ)
    {η : ℝ} (hη : 0 < η) :
    |∫ p, c p * (B p (x₁ p) (x₂ p) - B p (y₁ p) (y₂ p)) ∂μ| ≤
      C * (η * (∫ p, B p (x₁ p) (x₁ p) + B p (x₂ p) (x₂ p) ∂μ) +
        (η⁻¹ + 1) * ∫ p, B p (x₁ p - y₁ p) (x₁ p - y₁ p) +
          B p (x₂ p - y₂ p) (x₂ p - y₂ p) ∂μ) := by
  have hi := ((hE.const_mul η).add (hR.const_mul (η⁻¹ + 1))).const_mul C
  calc
    _ ≤ ∫ p, C * (η * (B p (x₁ p) (x₁ p) + B p (x₂ p) (x₂ p)) +
        (η⁻¹ + 1) * (B p (x₁ p - y₁ p) (x₁ p - y₁ p) +
          B p (x₂ p - y₂ p) (x₂ p - y₂ p))) ∂μ := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le hi
      filter_upwards [hB, hc] with p hp hcp
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right hcp (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left
          (hp.abs_apply_sub_apply_le_energy _ _ _ _ hη) hC)
    _ = _ := by
      rw [integral_const_mul, integral_add (hE.const_mul η) (hR.const_mul (η⁻¹ + 1)),
        integral_const_mul, integral_const_mul]

private theorem tendsto_zero_of_energy_residual_bound
    {ι : Type*} {l : Filter ι} {S R E : ι → ℝ} {C K : ℝ}
    (hC : 0 ≤ C) (hR : Tendsto R l (𝓝 0)) (hE : ∀ᶠ n in l, E n ≤ K)
    (hbound : ∀ η : ℝ, 0 < η →
      ∀ᶠ n in l, |S n| ≤ C * (η * E n + (η⁻¹ + 1) * R n)) :
    Tendsto S l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε / (2 * (C + 1) * (|K| + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηsmall : C * η * K < ε / 2 := by
    have hdenom : 0 < 2 * (C + 1) * (|K| + 1) := by positivity
    have hscale : η * (2 * (C + 1) * (|K| + 1)) = ε :=
      div_mul_cancel₀ ε (ne_of_gt hdenom)
    have hdiff : C * K < (C + 1) * (|K| + 1) := by
      have := mul_le_mul_of_nonneg_left (le_abs_self K) hC
      nlinarith [abs_nonneg K]
    nlinarith [mul_lt_mul_of_pos_left hdiff hη]
  have hsmall : Tendsto (fun n => C * (η⁻¹ + 1) * R n) l (𝓝 0) := by
    simpa using hR.const_mul (C * (η⁻¹ + 1))
  filter_upwards [hbound η hη, hE, Metric.tendsto_nhds.mp hsmall (ε / 2) (by positivity)]
    with n hn hnE hnR
  rw [Real.dist_eq, sub_zero] at hnR ⊢
  have hmain : C * η * E n ≤ C * η * K :=
    mul_le_mul_of_nonneg_left hnE (mul_nonneg hC (le_of_lt hη))
  have hrest := (abs_lt.mp hnR).2
  nlinarith only [hn, hmain, hηsmall, hrest]

private theorem tendsto_integral_weighted_bilinear_sub_of_energy_residual
    {P V ι : Type*} [MeasurableSpace P] [AddCommGroup V] [Module ℝ V]
    {μ : Measure P} {l : Filter ι} (B : ι → P → LinearMap.BilinForm ℝ V)
    (hB : ∀ n, ∀ᵐ p ∂μ, LinearMap.IsPosSemidef (B n p))
    (x₁ x₂ y₁ y₂ : ι → P → V) (c : P → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ᵐ p ∂μ, |c p| ≤ C)
    (hE : ∀ n, Integrable (fun p => B n p (x₁ n p) (x₁ n p) +
      B n p (x₂ n p) (x₂ n p)) μ)
    (hR : ∀ n, Integrable (fun p => B n p (x₁ n p - y₁ n p) (x₁ n p - y₁ n p) +
      B n p (x₂ n p - y₂ n p) (x₂ n p - y₂ n p)) μ)
    (hresidual : Tendsto (fun n => ∫ p,
      B n p (x₁ n p - y₁ n p) (x₁ n p - y₁ n p) +
      B n p (x₂ n p - y₂ n p) (x₂ n p - y₂ n p) ∂μ) l (𝓝 0))
    {K : ℝ} (hbound : ∀ᶠ n in l,
      (∫ p, B n p (x₁ n p) (x₁ n p) + B n p (x₂ n p) (x₂ n p) ∂μ) ≤ K) :
    Tendsto (fun n => ∫ p, c p * (B n p (x₁ n p) (x₂ n p) -
      B n p (y₁ n p) (y₂ n p)) ∂μ) l (𝓝 0) := by
  apply tendsto_zero_of_energy_residual_bound hC hresidual hbound
  intro η hη
  exact Eventually.of_forall fun n =>
    abs_integral_weighted_bilinear_sub_le_energy (B n) (hB n)
      (x₁ n) (x₂ n) (y₁ n) (y₂ n) c hC hc (hE n) (hR n) hη

theorem tendsto_sub_integral_weighted_bilinear_of_energy_residual
    {P V ι : Type*} [MeasurableSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure P} {l : Filter ι} (B : ι → P → V →L[ℝ] V →L[ℝ] ℝ)
    (hB : ∀ n, ∀ᵐ p ∂μ, LinearMap.IsPosSemidef (B n p).toBilinForm)
    (hBm : ∀ n v w, AEStronglyMeasurable (fun p => B n p v w) μ)
    {D : ι → ℝ} (hBD : ∀ n, ∀ᵐ p ∂μ, ‖B n p‖ ≤ D n)
    (x₁ x₂ y₁ y₂ : ι → P → V)
    (hx₁ : ∀ n, MemLp (x₁ n) 2 μ) (hx₂ : ∀ n, MemLp (x₂ n) 2 μ)
    (hy₁ : ∀ n, MemLp (y₁ n) 2 μ) (hy₂ : ∀ n, MemLp (y₂ n) 2 μ)
    (c : P → ℝ) (hcm : AEStronglyMeasurable c μ)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ᵐ p ∂μ, |c p| ≤ C)
    (hresidual : Tendsto (fun n => ∫ p,
      B n p (x₁ n p - y₁ n p) (x₁ n p - y₁ n p) +
      B n p (x₂ n p - y₂ n p) (x₂ n p - y₂ n p) ∂μ) l (𝓝 0))
    {K : ℝ} (hbound : ∀ᶠ n in l,
      (∫ p, B n p (x₁ n p) (x₁ n p) + B n p (x₂ n p) (x₂ n p) ∂μ) ≤ K) :
    Tendsto (fun n => (∫ p, c p * B n p (x₁ n p) (x₂ n p) ∂μ) -
      ∫ p, c p * B n p (y₁ n p) (y₂ n p) ∂μ) l (𝓝 0) := by
  have henergy : ∀ n, Integrable (fun p => B n p (x₁ n p) (x₁ n p) +
      B n p (x₂ n p) (x₂ n p)) μ := by
    intro n
    exact (integrable_bilinear_of_apply_aestronglyMeasurable
      (B n) (hBm n) (hBD n) (hx₁ n) (hx₁ n)).add
        (integrable_bilinear_of_apply_aestronglyMeasurable
          (B n) (hBm n) (hBD n) (hx₂ n) (hx₂ n))
  have hres : ∀ n, Integrable (fun p =>
      B n p (x₁ n p - y₁ n p) (x₁ n p - y₁ n p) +
      B n p (x₂ n p - y₂ n p) (x₂ n p - y₂ n p)) μ := by
    intro n
    exact (integrable_bilinear_of_apply_aestronglyMeasurable
      (B n) (hBm n) (hBD n) ((hx₁ n).sub (hy₁ n)) ((hx₁ n).sub (hy₁ n))).add
        (integrable_bilinear_of_apply_aestronglyMeasurable
          (B n) (hBm n) (hBD n) ((hx₂ n).sub (hy₂ n)) ((hx₂ n).sub (hy₂ n)))
  have ht := tendsto_integral_weighted_bilinear_sub_of_energy_residual
    (fun n p => (B n p).toBilinForm) hB x₁ x₂ y₁ y₂ c hC hc
    henergy hres hresidual hbound
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  have hix := (integrable_bilinear_of_apply_aestronglyMeasurable
    (B n) (hBm n) (hBD n) (hx₁ n) (hx₂ n)).bdd_mul hcm
      (by simpa only [Real.norm_eq_abs] using hc)
  have hiy := (integrable_bilinear_of_apply_aestronglyMeasurable
    (B n) (hBm n) (hBD n) (hy₁ n) (hy₂ n)).bdd_mul hcm
      (by simpa only [Real.norm_eq_abs] using hc)
  change (∫ p, c p * (B n p (x₁ n p) (x₂ n p) - B n p (y₁ n p) (y₂ n p)) ∂μ) = _
  simp_rw [mul_sub]
  exact integral_sub hix hiy

end DifferentialGeometry.Analysis

end

noncomputable section

open Filter Set
open DifferentialGeometry.Analysis
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {P X : Type*} [MeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem tendsto_integral_weighted_bilinear_of_weak_of_sum_energy_tendsto
    {ι : Type*} [Fintype ι]
    (B : ℕ → P → X →L[ℝ] X →L[ℝ] ℝ) (B₀ : P → X →L[ℝ] X →L[ℝ] ℝ)
    (hB : ∀ n, AEStronglyMeasurable (B n) μ) (C : ℝ)
    (hC : ∀ n, ∀ᵐ t ∂μ, ‖B n t‖ ≤ C)
    (hconv : ∀ᵐ t ∂μ, Tendsto (fun n => B n t) atTop (𝓝 (B₀ t)))
    (hpos : ∀ n, ∀ᵐ t ∂μ, LinearMap.IsPosSemidef (B n t).toBilinForm)
    (u : ι → ℕ → Lp X 2 μ) (u₀ : ι → Lp X 2 μ)
    (hu : ∀ i (F : Lp X 2 μ →L[ℝ] ℝ),
      Tendsto (fun n => F (u i n)) atTop (𝓝 (F (u₀ i))))
    (henergy : Tendsto (fun n => ∑ i : ι, ∫ t, B n t (u i n t) (u i n t) ∂μ)
      atTop (𝓝 (∑ i : ι, ∫ t, B₀ t (u₀ i t) (u₀ i t) ∂μ)))
    (c : P → ℝ) (hcm : AEStronglyMeasurable c μ) {K : ℝ≥0}
    (hc : ∀ᵐ t ∂μ, |c t| ≤ K) (j k : ι) :
    Tendsto (fun n => ∫ t, c t * B n t (u j n t) (u k n t) ∂μ) atTop
      (𝓝 (∫ t, c t * B₀ t (u₀ j t) (u₀ k t) ∂μ)) := by
  classical
  let E (n : ℕ) := ∑ i : ι, ∫ t, B n t (u i n t) (u i n t) ∂μ
  let R (n : ℕ) := ∑ i : ι, ∫ t,
    B n t ((u i n - u₀ i) t) ((u i n - u₀ i) t) ∂μ
  have hR : Tendsto R atTop (𝓝 0) :=
    tendsto_sum_integral_quadratic_sub_of_weak_of_ae_tendsto B B₀ hB C hC hconv u u₀ hu henergy
  have hb (n : ℕ) (x y : X) :=
    ((hB n).apply_continuousLinearMap x).apply_continuousLinearMap y
  have hi (n : ℕ) (v w : Lp X 2 μ) :=
    integrable_bilinear_of_apply_aestronglyMeasurable (B n) (hb n) (hC n)
      (Lp.memLp v) (Lp.memLp w)
  have hnonneg (n : ℕ) (v : Lp X 2 μ) : 0 ≤ ∫ t, B n t (v t) (v t) ∂μ :=
    integral_nonneg_of_ae ((hpos n).mono fun t ht => ht.nonneg _)
  have hleE (n : ℕ) (i : ι) : (∫ t, B n t (u i n t) (u i n t) ∂μ) ≤ E n :=
    Finset.single_le_sum (fun i _ => hnonneg n (u i n)) (Finset.mem_univ i)
  have hleR (n : ℕ) (i : ι) :
      (∫ t, B n t ((u i n - u₀ i) t) ((u i n - u₀ i) t) ∂μ) ≤ R n :=
    Finset.single_le_sum (fun i _ => hnonneg n (u i n - u₀ i)) (Finset.mem_univ i)
  let Rp (n : ℕ) := ∫ t,
    B n t (u j n t - u₀ j t) (u j n t - u₀ j t) +
      B n t (u k n t - u₀ k t) (u k n t - u₀ k t) ∂μ
  have hRpEq (n : ℕ) : Rp n =
      (∫ t, B n t ((u j n - u₀ j) t) ((u j n - u₀ j) t) ∂μ) +
        (∫ t, B n t ((u k n - u₀ k) t) ((u k n - u₀ k) t) ∂μ) := by
    rw [← integral_add (hi n (u j n - u₀ j) (u j n - u₀ j))
      (hi n (u k n - u₀ k) (u k n - u₀ k))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (u j n) (u₀ j), Lp.coeFn_sub (u k n) (u₀ k)] with t htj htk
    simp only [htj, htk, Pi.sub_apply]
  have hRp : Tendsto Rp atTop (𝓝 0) := by
    apply squeeze_zero (fun n => ?_) (fun n => ?_) (by simpa using hR.const_mul 2)
    · rw [hRpEq]
      exact add_nonneg (hnonneg n _) (hnonneg n _)
    · rw [hRpEq]
      linarith [hleR n j, hleR n k]
  have hEbound : ∀ᶠ n in atTop, E n ≤
      (∑ i : ι, ∫ t, B₀ t (u₀ i t) (u₀ i t) ∂μ) + 1 := by
    exact (henergy.eventually (gt_mem_nhds (lt_add_one _))).mono fun n hn => hn.le
  have hpairBound : ∀ᶠ n in atTop,
      (∫ t, B n t (u j n t) (u j n t) + B n t (u k n t) (u k n t) ∂μ) ≤
        2 * ((∑ i : ι, ∫ t, B₀ t (u₀ i t) (u₀ i t) ∂μ) + 1) := by
    filter_upwards [hEbound] with n hn
    rw [integral_add (hi n (u j n) (u j n)) (hi n (u k n) (u k n))]
    linarith [hleE n j, hleE n k]
  have hdifference := tendsto_sub_integral_weighted_bilinear_of_energy_residual
    B hpos hb hC (fun n t => u j n t) (fun n t => u k n t)
    (fun _ t => u₀ j t) (fun _ t => u₀ k t)
    (fun n => Lp.memLp (u j n)) (fun n => Lp.memLp (u k n))
    (fun _ => Lp.memLp (u₀ j)) (fun _ => Lp.memLp (u₀ k))
    c hcm K.coe_nonneg hc hRp hpairBound
  have hm : ∀ n, AEStronglyMeasurable (fun t => c t • B n t) μ :=
    fun n => hcm.smul (hB n)
  have hnorm : ∀ n, ∀ᵐ t ∂μ, ‖c t • B n t‖ ≤ (K : ℝ) * max 0 C := by
    intro n
    filter_upwards [hc, hC n] with t hct hBt
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hct (hBt.trans (le_max_right 0 C)) (norm_nonneg _) K.coe_nonneg
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun n => c t • B n t) atTop (𝓝 (c t • B₀ t)) :=
    hconv.mono fun t ht => ht.const_smul (c t)
  have hfixed := tendsto_integral_bilinear_of_weak_of_ae_tendsto
    (fun n t => c t • B n t) (fun t => c t • B₀ t) hm ((K : ℝ) * max 0 C)
    hnorm hlim (fun _ => u₀ k) (u₀ k) (u₀ j) (fun _ => tendsto_const_nhds)
  simpa only [smul_apply, smul_eq_mul, sub_add_cancel, zero_add] using hdifference.add hfixed

end MeasureTheory

end
end

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {ι : Type*} [Fintype ι]

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ ι

theorem tendsto_integral_weighted_gradient_pair_of_weak_of_energy_tendsto
    {Ω : Set V} (hΩ : MeasurableSet Ω) (f : ℕ → V → F) (v : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2 (fun x => f n x i) Ω)
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω)
    (L : ℕ → ℝ≥0) (hf : ∀ n, LipschitzWith (L n) (f n))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ (fun y => f n y i) x (EuclideanSpace.single j 1)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict Ω)),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hv i)) z)))
    {K : Set F} (hK : IsCompact K)
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (hA : ContinuousOn A K)
    (hpos : ∀ y ∈ K, LinearMap.IsPosSemidef (A y).toBilinForm)
    (hfK : ∀ n, MapsTo (f n) Ω K)
    (hvK : ∀ᵐ x ∂volume.restrict Ω, v x ∈ K)
    (hlim : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => f n x) atTop (𝓝 (v x)))
    (henergy : Tendsto (fun n => ∑ j : Fin d, ∫ x in Ω,
      A (f n x) (fderiv ℝ (f n) x (EuclideanSpace.single j 1))
        (fderiv ℝ (f n) x (EuclideanSpace.single j 1))) atTop
      (𝓝 (∑ j : Fin d, ∫ x in Ω,
        A (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x j)))))
    (c : V → ℝ) (hcm : AEStronglyMeasurable c (volume.restrict Ω)) {D : ℝ≥0}
    (hc : ∀ᵐ x ∂volume.restrict Ω, |c x| ≤ D) (j k : Fin d) :
    Tendsto (fun n => ∫ x in Ω,
      c x * A (f n x) (fderiv ℝ (f n) x (EuclideanSpace.single j 1))
        (fderiv ℝ (f n) x (EuclideanSpace.single k 1))) atTop
      (𝓝 (∫ x in Ω, c x * A (v x)
        (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hv i).weakGrad x k)))) := by
  classical
  obtain ⟨u, u₀, hu, hu₀, hweak'⟩ :=
    exists_lp_gradient_columns_of_tendsto_inner f v hs hv L hf hrep hweak
  have hm : Measurable (K.piecewise A 0) :=
    hA.measurable_piecewise continuous_zero.continuousOn hK.measurableSet
  have hBm (n : ℕ) : AEStronglyMeasurable (fun x => A (f n x)) (volume.restrict Ω) := by
    have h : AEStronglyMeasurable (K.piecewise A 0 ∘ f n) (volume.restrict Ω) :=
      (hm.comp (hf n).continuous.measurable).aestronglyMeasurable
    apply h.congr
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact Set.piecewise_eq_of_mem K A 0 (hfK n hx)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hA
  have hBC (n : ℕ) : ∀ᵐ x ∂volume.restrict Ω, ‖A (f n x)‖ ≤ C := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact hC _ (hfK n hx)
  have hBpos (n : ℕ) : ∀ᵐ x ∂volume.restrict Ω,
      LinearMap.IsPosSemidef (A (f n x)).toBilinForm := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact hpos _ (hfK n hx)
  have hBlim : ∀ᵐ x ∂volume.restrict Ω,
      Tendsto (fun n => A (f n x)) atTop (𝓝 (A (v x))) := by
    filter_upwards [hlim, hvK, ae_restrict_mem hΩ] with x hx hxK hxΩ
    exact (hA (v x) hxK).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hx, Eventually.of_forall (fun n => hfK n hxΩ)⟩)
  have heq (n : ℕ) (j k : Fin d) (c : V → ℝ) :
      (∫ x in Ω, c x * A (f n x) (u j n x) (u k n x)) =
        ∫ x in Ω, c x * A (f n x)
          (fderiv ℝ (f n) x (EuclideanSpace.single j 1))
          (fderiv ℝ (f n) x (EuclideanSpace.single k 1)) := by
    apply integral_congr_ae
    filter_upwards [hu j n, hu k n] with x hj hk
    rw [hj, hk]
  have heq₀ (j k : Fin d) (c : V → ℝ) :
      (∫ x in Ω, c x * A (v x) (u₀ j x) (u₀ k x)) =
        ∫ x in Ω, c x * A (v x)
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x k)) := by
    apply integral_congr_ae
    filter_upwards [hu₀ j, hu₀ k] with x hj hk
    rw [hj, hk]
  have he (n : ℕ) (j : Fin d) := heq n j j (fun _ => 1)
  have he₀ (j : Fin d) := heq₀ j j (fun _ => 1)
  simp only [one_mul] at he he₀
  have henergy' : Tendsto (fun n => ∑ j : Fin d, ∫ x in Ω,
      A (f n x) (u j n x) (u j n x)) atTop
      (𝓝 (∑ j : Fin d, ∫ x in Ω, A (v x) (u₀ j x) (u₀ j x))) := by
    simpa only [he, he₀] using henergy
  have ht := tendsto_integral_weighted_bilinear_of_weak_of_sum_energy_tendsto
    (fun n x => A (f n x)) (fun x => A (v x)) hBm C hBC hBlim hBpos u u₀ hweak'
    henergy' c hcm hc j k
  simpa only [heq, heq₀] using ht

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
