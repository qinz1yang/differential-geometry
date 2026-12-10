module

public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Geometry.Measure.BallComparison

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem volume_ball_scaleMetric_ge_of_local_volume_test
    (g : SmoothRiemannianMetric I M) {x y : M} {κ σ Q r a : ℝ}
    (hQ : 0 < Q) (ha : 0 < a) (hr : r < σ * Real.sqrt Q)
    (haσ : a ≤ σ * Real.sqrt Q)
    (hloc : ∀ z : M, riemannianEDistOf g x z < ENNReal.ofReal σ → ∀ b : ℝ, 0 < b → b ≤ σ →
      ENNReal.ofReal κ * ENNReal.ofReal b ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure I M g (riemannianBallOf g z b))
    (hy : y ∈ riemannianClosedBallOf (scaleMetric Q hQ g) x r) :
    ENNReal.ofReal κ * ENNReal.ofReal a ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure I M (scaleMetric Q hQ g)
        (riemannianBallOf (scaleMetric Q hQ g) y a) := by
  have hsq : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hyd : riemannianEDistOf g x y < ENNReal.ofReal σ := by
    have hy' : riemannianEDistOf (scaleMetric Q hQ g) x y ≤ ENNReal.ofReal r := hy
    rw [DifferentialGeometry.edistOf_scale] at hy'
    have hr0 : r / Real.sqrt Q < σ := (div_lt_iff₀ hsq).mpr hr
    have hle : riemannianEDistOf g x y ≤ ENNReal.ofReal (r / Real.sqrt Q) := by
      have hmul : ENNReal.ofReal (Real.sqrt Q) * riemannianEDistOf g x y ≤
          ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal (r / Real.sqrt Q) := by
        rw [← ENNReal.ofReal_mul hsq.le, mul_div_cancel₀ _ hsq.ne']
        exact hy'
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hsq).ne'
        ENNReal.ofReal_ne_top).mp hmul
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (pos_of_mul_pos_left (lt_of_lt_of_le ha haσ) hsq.le)).mpr hr0)
  have hb : 0 < a / Real.sqrt Q := div_pos ha hsq
  have hbσ : a / Real.sqrt Q ≤ σ := (div_le_iff₀ hsq).mpr haσ
  have hv := hloc y hyd (a / Real.sqrt Q) hb hbσ
  have hscaled :=
    (riemannianVolumeMeasure_ball_ge_scaleMetric_iff g Q hQ y (a / Real.sqrt Q)
      (ENNReal.ofReal κ)).mpr hv
  have hscale : Real.sqrt Q * (a / Real.sqrt Q) = a := mul_div_cancel₀ _ hsq.ne'
  rwa [hscale] at hscaled

end DifferentialGeometry.Geometry.Measure

namespace DifferentialGeometry.Geometry.Measure

universe u

theorem volume_ball_scaleMetric_ge_of_local_volume_test_of_finrank_three {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) (x y : M) {Q σ κ r a : ℝ} (hQ : 0 < Q)
    (ha : 0 < a) (hrσ : r < σ * Real.sqrt Q) (haσ : a ≤ σ * Real.sqrt Q)
    (hy : y ∈ riemannianClosedBallOf (scaleMetric Q hQ g) x r)
    (hloc : ∀ z : M, riemannianEDistOf g x z < ENNReal.ofReal σ → ∀ b : ℝ, 0 < b → b ≤ σ →
      ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
        riemannianVolumeMeasure ThreeModel M g (riemannianBallOf g z b)) :
    ENNReal.ofReal (κ * a ^ 3) ≤
      riemannianVolumeMeasure ThreeModel M (scaleMetric Q hQ g)
        (riemannianBallOf (scaleMetric Q hQ g) y a) := by
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hloc' : ∀ z : M, riemannianEDistOf g x z < ENNReal.ofReal σ →
      ∀ b : ℝ, 0 < b → b ≤ σ →
        ENNReal.ofReal κ * ENNReal.ofReal b ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≤
          riemannianVolumeMeasure ThreeModel M g (riemannianBallOf g z b) := by
    intro z hz b hb hbσ
    rw [hdim]
    exact hloc z hz b hb hbσ
  have h := DifferentialGeometry.Geometry.Measure.volume_ball_scaleMetric_ge_of_local_volume_test
    (I := ThreeModel) (M := M) g (x := x) (y := y) (κ := κ) (σ := σ) (Q := Q)
    (r := r) (a := a) hQ ha hrσ haσ hloc' hy
  rw [hdim] at h
  rcases le_or_gt κ 0 with hκ | hκ
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hκ (by positivity))]
    exact bot_le
  · simpa only [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow ha.le] using h

theorem exists_normalized_inner_ball_volume_of_local {M : ℕ → Type u} [∀ n, TopologicalSpace (M n)]
    [∀ n, ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (M n)] [∀ n, IsManifold ThreeModel ∞ (M n)]
    [∀ n, T2Space (M n)] [∀ n, SigmaCompactSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric ThreeModel (M n)) (x : ∀ n, M n) (Q : ℕ → ℝ)
    (hQ : ∀ n, 1 ≤ Q n) {κ : ℝ} (hκ : 0 < κ) (σ : ℕ → ℝ)
    (hσ : Tendsto (fun n => σ n * Real.sqrt (Q n)) atTop atTop)
    (hloc : ∀ᶠ n in atTop, ∀ z : M n, riemannianEDistOf (g n) (x n) z < ENNReal.ofReal (σ n) →
      ∀ b : ℝ, 0 < b → b ≤ σ n →
        ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
          riemannianVolumeMeasure ThreeModel (M n) (g n) (riemannianBallOf (g n) z b)) :
    ∀ r R : ℝ, 0 < r → r < R → ∀ J : ℝ, 0 ≤ J →
      ∃ a κ' : ℝ, 0 < a ∧ 0 < κ' ∧ r + a ≤ R ∧ a ^ 4 * J ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ y ∈ riemannianClosedBallOf
        (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (g n)) (x n) r,
        ENNReal.ofReal (κ' * a ^ 3) ≤ riemannianVolumeMeasure ThreeModel (M n)
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (g n))
          (riemannianBallOf (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (g n)) y a) := by
  intro r R hr hrR J hJ
  let a := min (R - r) (min 1 (1 / (J + 1)))
  have ha : 0 < a := lt_min (sub_pos.mpr hrR) (lt_min one_pos (by positivity))
  have haR : a ≤ R - r := min_le_left _ _
  have ha1 : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have haJ' : a ≤ 1 / (J + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have haJ : a * (J + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp haJ'
  have hasmall : a ^ 4 * J ^ 2 ≤ 1 := by
    have h1 : a ^ 2 ≤ a := by nlinarith
    have h2 : a ^ 2 * J ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 hJ).trans (by nlinarith)
    have hh := pow_le_pow_left₀ (mul_nonneg (sq_nonneg a) hJ) h2 2
    nlinarith only [hh]
  refine ⟨a, κ, ha, hκ, by linarith, hasmall, ?_⟩
  filter_upwards [hσ.eventually_gt_atTop R, hloc] with n hn hlocn y hy
  exact DifferentialGeometry.Geometry.Measure.volume_ball_scaleMetric_ge_of_local_volume_test_of_finrank_three (g n) (x n) y (zero_lt_one.trans_le (hQ n)) ha
    (hrR.trans hn) (by linarith) hy hlocn

end DifferentialGeometry.Geometry.Measure
