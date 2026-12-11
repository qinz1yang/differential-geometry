module

public import DifferentialGeometry.Geometry.Metric.CompactSourceEllipticity
public import DifferentialGeometry.Geometry.Measure.MetricComparison
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Metric.Scaling

@[expose] public section

noncomputable section

open Set MeasureTheory Bundle
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ENNReal Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Measure

variable {n : ℕ} [NeZero n]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

attribute [local instance 2000] borel
local instance : BorelSpace 𝔼 := ⟨rfl⟩

@[reducible] private local instance : RiemannianBundle (fun x : 𝔼 => TangentSpace 𝓘(ℝ, 𝔼) x) :=
  ⟨(euclideanMetric : SmoothRiemannianMetric 𝓘(ℝ, 𝔼) 𝔼).toRiemannianMetric⟩
@[reducible] private local instance (x : 𝔼) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, 𝔼) x) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun y : 𝔼 => TangentSpace 𝓘(ℝ, 𝔼) y) x
@[reducible] private local instance (x : 𝔼) : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, 𝔼) x) :=
  Bundle.instInnerProductSpaceReal (E := fun y : 𝔼 => TangentSpace 𝓘(ℝ, 𝔼) y) x

omit [NeZero n] in
private theorem uniform_lower_of_small
    {μ : Measure 𝔼} (B : 𝔼 → ℝ → Set 𝔼)
    (hB : ∀ p {r r'}, r ≤ r' → B p r ⊆ B p r') (K : Set 𝔼)
    {κ ρ ρ' : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρρ' : ρ ≤ ρ')
    (h : ∀ p ∈ K, ∀ r, 0 < r → r ≤ ρ →
      ENNReal.ofReal κ * ENNReal.ofReal r ^ n ≤ μ (B p r)) :
    ∀ p ∈ K, ∀ r, 0 < r → r ≤ ρ' →
      ENNReal.ofReal (κ * (ρ / ρ') ^ n) * ENNReal.ofReal r ^ n ≤ μ (B p r) := by
  intro p hp r hr hrρ'
  have hρ' : 0 < ρ' := hρ.trans_le hρρ'
  have hratio_nonneg : 0 ≤ ρ / ρ' := (div_pos hρ hρ').le
  have hratio_le : ρ / ρ' ≤ 1 := (div_le_one hρ').2 hρρ'
  rcases le_or_gt r ρ with hrρ | hρr
  · have hsmall := h p hp r hr hrρ
    have hpow : (ρ / ρ') ^ n ≤ 1 := pow_le_one₀ hratio_nonneg hratio_le
    have hcoef : κ * (ρ / ρ') ^ n ≤ κ := by
      simpa using mul_le_mul_of_nonneg_left hpow hκ
    have hcoef_nonneg : 0 ≤ κ * (ρ / ρ') ^ n :=
      mul_nonneg hκ (pow_nonneg hratio_nonneg n)
    calc
      ENNReal.ofReal (κ * (ρ / ρ') ^ n) * ENNReal.ofReal r ^ n =
          ENNReal.ofReal ((κ * (ρ / ρ') ^ n) * r ^ n) := by
        rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hcoef_nonneg]
      _ ≤ ENNReal.ofReal (κ * r ^ n) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hr.le n))
      _ = ENNReal.ofReal κ * ENNReal.ofReal r ^ n := by
        rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow hr.le]
      _ ≤ μ (B p r) := hsmall
  · have hlarge := h p hp ρ hρ le_rfl
    have hcoef_mul : κ * (ρ / ρ') ^ n * r ^ n ≤ κ * ρ ^ n := by
      have hbase : ρ / ρ' * r ≤ ρ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hρ']
        nlinarith
      calc
        κ * (ρ / ρ') ^ n * r ^ n = κ * ((ρ / ρ') * r) ^ n := by
          rw [mul_pow]
          ring
        _ ≤ κ * ρ ^ n := by gcongr
    have hcoef_nonneg : 0 ≤ κ * (ρ / ρ') ^ n :=
      mul_nonneg hκ (pow_nonneg hratio_nonneg n)
    calc
      ENNReal.ofReal (κ * (ρ / ρ') ^ n) * ENNReal.ofReal r ^ n =
          ENNReal.ofReal ((κ * (ρ / ρ') ^ n) * r ^ n) := by
        rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hcoef_nonneg]
      _ ≤ ENNReal.ofReal (κ * ρ ^ n) := ENNReal.ofReal_le_ofReal hcoef_mul
      _ = ENNReal.ofReal κ * ENNReal.ofReal ρ ^ n := by
        rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow hρ.le]
      _ ≤ μ (B p ρ) := hlarge
      _ ≤ μ (B p r) := measure_mono (hB p hρr.le)

private theorem exists_uniform_ball_volume_lower_small
    (g : SmoothRiemannianMetric 𝓘(ℝ, 𝔼) 𝔼) (K : Set 𝔼) (hK : IsCompact K) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ p ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal κ * ENNReal.ofReal r ^ n ≤
        riemannianVolumeMeasure 𝓘(ℝ, 𝔼) 𝔼 g (Metric.ball p r) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let _ : Nontrivial 𝔼 :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  let _ : RiemannianBundle (fun x : 𝔼 => TangentSpace 𝓘(ℝ, 𝔼) x) :=
    ⟨(euclideanMetric : SmoothRiemannianMetric 𝓘(ℝ, 𝔼) 𝔼).toRiemannianMetric⟩
  obtain ⟨R, hRK⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : 𝔼)).mp hK.isBounded
  let R' : ℝ := max R 0 + 1
  have hR' : 0 < R' := by positivity
  have hRle : R ≤ max R 0 := le_max_left R 0
  have hK' : IsCompact (Metric.closedBall (0 : 𝔼) R') := isCompact_closedBall _ _
  have hKK' : K ⊆ Metric.closedBall (0 : 𝔼) R' := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hRK hx
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [R']
    linarith
  obtain ⟨m, A, hm, hmA, hb⟩ :=
    exists_compact_source_metric_ellipticity
      (g := g) (f := id) (U := univ) (K := Metric.closedBall (0 : 𝔼) R')
      isOpen_univ contMDiff_id.contMDiffOn hK' (subset_univ _)
      (by intro x hx; simpa using Function.injective_id)
  let c : ℝ := min m 1
  let A' : ℝ := max A 1
  have hc : 0 < c := lt_min hm zero_lt_one
  have hA' : 0 < A' := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  have hc_le_m : c ≤ m := min_le_left m 1
  have hA_le : A ≤ A' := le_max_left A 1
  have h1A : 1 ≤ A' := le_max_right A 1
  have hsqrtA : 1 ≤ Real.sqrt A' := by
    rw [Real.one_le_sqrt]
    exact h1A
  let u : ℝ := (volume (Metric.ball (0 : 𝔼) 1)).toReal
  have hu_pos : 0 < u := by
    dsimp only [u]
    exact ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
      (measure_ball_lt_top (μ := (volume : Measure 𝔼))).ne
  let κ : ℝ := (Real.sqrt c / Real.sqrt A') ^ n * u
  have hκ : 0 < κ := by
    dsimp only [κ]
    exact mul_pos (pow_pos (div_pos (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr hA')) _) hu_pos
  refine ⟨κ, hκ, ?_⟩
  intro p hp r hr hr1
  have hpR : ‖p‖ ≤ max R 0 := by
    have h := hRK hp
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans hRle
  let S : Set 𝔼 := Metric.ball p (r / Real.sqrt A')
  have hrA_nonneg : 0 ≤ r / Real.sqrt A' := by positivity
  have hrA_le_one : r / Real.sqrt A' ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr hA')]
    exact hr1.trans hsqrtA
  have hSK' : S ⊆ Metric.closedBall (0 : 𝔼) R' := by
    intro x hx
    have hxp : dist x p < r / Real.sqrt A' := by
      simpa only [S, Metric.mem_ball] using hx
    have hx0 : dist x 0 ≤ dist x p + dist p 0 := dist_triangle x p 0
    have hp0 : dist p 0 ≤ max R 0 := by
      rw [dist_zero_right]
      exact hpR
    have hxnorm : ‖x‖ ≤ dist x p + max R 0 := by
      have h0 : dist x 0 ≤ dist x p + max R 0 := by
        linarith
      simpa only [dist_zero_right] using h0
    have hlt : dist x p + max R 0 < 1 + max R 0 := by
      have h1 : dist x p < 1 := hxp.trans_le hrA_le_one
      linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [R']
    linarith
  have hcomp : ∀ x ∈ S, ∀ v : TangentSpace 𝓘(ℝ, 𝔼) x,
      (scaleMetric (I := 𝓘(ℝ, 𝔼)) c hc
        (euclideanMetric : SmoothRiemannianMetric 𝓘(ℝ, 𝔼) 𝔼)).inner x v v ≤
        1 * g.inner x v v := by
    intro x hx v
    let w : 𝔼 := v
    rw [scaleMetric_inner, euclideanMetric_inner]
    change c * inner ℝ w w ≤ 1 * g.inner x v v
    have hlow := (hb x (hSK' hx) w).1
    have hid : mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) (@id 𝔼) x w = v := by
      rw [mfderiv_id]
      rfl
    simp only [hid, id_eq] at hlow
    rw [real_inner_self_eq_norm_sq w]
    have hcv : c * ‖w‖ ^ 2 ≤ m * ‖w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hc_le_m (sq_nonneg _)
    nlinarith
  have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hvol := riemannianVolumeMeasure_apply_le_of_inner_le
    (g := g) (h := scaleMetric (I := 𝓘(ℝ, 𝔼)) c hc
      (euclideanMetric : SmoothRiemannianMetric 𝓘(ℝ, 𝔼) 𝔼))
    (C := 1) one_pos hS_meas hcomp
  simp only [one_pow, Real.sqrt_one, ENNReal.ofReal_one, one_mul] at hvol
  have hu_eq : (volume (Metric.ball (0 : 𝔼) 1)) = ENNReal.ofReal u := by
    dsimp only [u]
    exact (ENNReal.ofReal_toReal
      (measure_ball_lt_top (μ := (volume : Measure 𝔼))).ne).symm
  have hvolS :
      riemannianVolumeMeasure 𝓘(ℝ, 𝔼) 𝔼
        (scaleMetric (I := 𝓘(ℝ, 𝔼)) c hc
          (euclideanMetric : SmoothRiemannianMetric 𝓘(ℝ, 𝔼) 𝔼)) S =
      ENNReal.ofReal (Real.sqrt c) ^ n *
        (ENNReal.ofReal ((r / Real.sqrt A') ^ n) *
          ENNReal.ofReal u) := by
    rw [volume_scale_apply, riemannianVolumeMeasure_euclideanMetric]
    rw [MeasureTheory.Measure.addHaar_ball (μ := (volume : Measure 𝔼)) p hrA_nonneg]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [hu_eq]
  have hreal :
      (Real.sqrt c) ^ n *
          ((r / Real.sqrt A') ^ n * u) =
        κ * r ^ n := by
    dsimp only [κ]
    simp only [div_eq_mul_inv, mul_pow]
    ring
  have hκ_eq :
      ENNReal.ofReal κ * ENNReal.ofReal r ^ n =
        ENNReal.ofReal (Real.sqrt c) ^ n *
          (ENNReal.ofReal ((r / Real.sqrt A') ^ n) *
            ENNReal.ofReal u) := by
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_pow (Real.sqrt_nonneg c),
      ← ENNReal.ofReal_mul (le_of_lt hκ)]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (r / Real.sqrt A') ^ n)]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.sqrt c) ^ n)]
    congr 1
    exact hreal.symm
  calc
    ENNReal.ofReal κ * ENNReal.ofReal r ^ n =
        ENNReal.ofReal (Real.sqrt c) ^ n *
          (ENNReal.ofReal ((r / Real.sqrt A') ^ n) *
            ENNReal.ofReal u) := hκ_eq
    _ = riemannianVolumeMeasure 𝓘(ℝ, 𝔼) 𝔼
          (scaleMetric (I := 𝓘(ℝ, 𝔼)) c hc
            (euclideanMetric : SmoothRiemannianMetric 𝓘(ℝ, 𝔼) 𝔼)) S := hvolS.symm
    _ ≤ riemannianVolumeMeasure 𝓘(ℝ, 𝔼) 𝔼 g (Metric.ball p r) := by
      refine hvol.trans (measure_mono ?_)
      exact Metric.ball_subset_ball (by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hA')]
        nlinarith [Real.sqrt_nonneg A', hsqrtA])

theorem exists_uniform_ball_volume_lower
    (g : SmoothRiemannianMetric 𝓘(ℝ, 𝔼) 𝔼) (K : Set 𝔼) (hK : IsCompact K)
    {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ p ∈ K, ∀ r : ℝ, 0 < r → r ≤ r0 →
      ENNReal.ofReal ν * ENNReal.ofReal r ^ n ≤
        riemannianVolumeMeasure 𝓘(ℝ, 𝔼) 𝔼 g (Metric.ball p r) := by
  obtain ⟨κ, hκ, hsmall⟩ := exists_uniform_ball_volume_lower_small g K hK
  let ρ : ℝ := min 1 r0
  have hρ : 0 < ρ := lt_min zero_lt_one hr0
  have hρρ' : ρ ≤ r0 := min_le_right 1 r0
  have hρ1 : ρ ≤ 1 := min_le_left 1 r0
  have hsmallρ : ∀ p ∈ K, ∀ r : ℝ, 0 < r → r ≤ ρ →
      ENNReal.ofReal κ * ENNReal.ofReal r ^ n ≤
        riemannianVolumeMeasure 𝓘(ℝ, 𝔼) 𝔼 g (Metric.ball p r) := by
    intro p hp r hr hrρ
    exact hsmall p hp r hr (hrρ.trans hρ1)
  have hmain := uniform_lower_of_small
    (μ := riemannianVolumeMeasure 𝓘(ℝ, 𝔼) 𝔼 g)
    (B := fun p r => Metric.ball p r)
    (hB := fun p {r r'} hrr' => Metric.ball_subset_ball hrr')
    (K := K) (κ := κ) (ρ := ρ) (ρ' := r0) hκ.le hρ hρρ' hsmallρ
  refine ⟨κ * (ρ / r0) ^ n, ?_, hmain⟩
  positivity

end DifferentialGeometry.Geometry.Measure
