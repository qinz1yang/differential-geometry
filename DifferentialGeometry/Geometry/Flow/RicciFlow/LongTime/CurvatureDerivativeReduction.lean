module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CurvatureOperatorSectionalBounds
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.SliceLocalCompactness
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled

public section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}


theorem localCurvatureDerivativeBounds_of_sliceShi (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hShi : ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      0 ≤ ρ → ρ ≤ A →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      1 / 4 ≤ ρ →
      (∀ r : ℝ, 0 < r → r < ρ - (Real.sqrt 2)⁻¹ / 4 → ∃ v : ℝ, 0 < v ∧
        ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ min 1 (ρ - (Real.sqrt 2)⁻¹ / 4 - r) → ∀ᶠ n in atTop,
          ∀ p ∈ riemannianBallOf (s n).metric (y n) (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
            ENNReal.ofReal (v * (ℓ / Real.sqrt (metricScalarAt (s n).metric (y n))) ^ 3) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (s n).stage.Carrier (s n).metric
                (riemannianBallOf (s n).metric p (ℓ / Real.sqrt (metricScalarAt (s n).metric (y n))))) →
      ∀ hpos : ∀ n, 0 < metricScalarAt (s n).metric (y n),
      ∀ R : ℝ, 0 < R → R < ρ - (Real.sqrt 2)⁻¹ / 4 → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        ∀ w : (s n).stage.Carrier,
          riemannianEDistOf (scaleMetric (metricScalarAt (s n).metric (y n)) (hpos n) (s n).metric)
              (y n) w ≤ ENNReal.ofReal R →
            curvDerivNorm p (scaleMetric (metricScalarAt (s n).metric (y n)) (hpos n) (s n).metric) w ≤
              C) :
    ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      0 ≤ ρ → ρ ≤ A →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      1 / 4 ≤ ρ →
      (∀ r : ℝ, 0 < r → r < ρ - (Real.sqrt 2)⁻¹ / 4 → ∃ v : ℝ, 0 < v ∧
        ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ min 1 (ρ - (Real.sqrt 2)⁻¹ / 4 - r) → ∀ᶠ n in atTop,
          ∀ p ∈ riemannianBallOf (s n).metric (y n) (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
            ENNReal.ofReal (v * (ℓ / Real.sqrt (metricScalarAt (s n).metric (y n))) ^ 3) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (s n).stage.Carrier (s n).metric
                (riemannianBallOf (s n).metric p (ℓ / Real.sqrt (metricScalarAt (s n).metric (y n))))) →
      (∃ (LM : Type u) (_ : TopologicalSpace LM) (_ : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace LM)
          (_ : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ LM) (_ : T2Space LM)
          (_ : SigmaCompactSpace LM) (gL : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel LM) (x₀ : LM) (f : ℕ → ℕ), StrictMono f ∧
        ∃ φ : ∀ k, LM → (s (f k)).stage.Carrier,
          (∃ src : ℕ → Set LM, (∀ k, IsOpen (src k)) ∧ (∀ K : Set LM, IsCompact K → ∀ᶠ k in atTop, K ⊆ src k) ∧
            (∀ k, x₀ ∈ src k) ∧ (∀ k, ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (φ k) (src k))) ∧
          (∀ k, φ k x₀ = y (f k)) ∧
          (∀ x : LM, riemannianEDistOf gL x₀ x < ENNReal.ofReal (ρ - (Real.sqrt 2)⁻¹ / 4)) ∧
          (∀ r : ℝ, r < ρ - (Real.sqrt 2)⁻¹ / 4 → IsCompact (riemannianClosedBallOf gL x₀ r)) ∧
          (∀ K : Set LM, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
            |metricScalarAt (s (f k)).metric (φ k x) / metricScalarAt (s (f k)).metric (y (f k)) - metricScalarAt gL x| < ε ∧
            |Real.sqrt (metricScalarAt (s (f k)).metric (y (f k))) *
                (riemannianEDistOf (s (f k)).metric (y (f k)) (φ k x)).toReal -
              (riemannianEDistOf gL x₀ x).toReal| < ε) ∧
          (∀ K : Set LM, IsCompact K →
            (∀ x ∈ K, riemannianEDistOf gL x₀ x < ENNReal.ofReal ((ρ - (Real.sqrt 2)⁻¹ / 4) / 3)) →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K, ∀ x' ∈ K,
              |Real.sqrt (metricScalarAt (s (f k)).metric (y (f k))) *
                  (riemannianEDistOf (s (f k)).metric (φ k x) (φ k x')).toReal -
                (riemannianEDistOf gL x x').toReal| < ε) ∧
          (∀ x : LM, SectionalBoundedBelowAt gL x 0) ∧
          (∀ r : ℝ, r < ρ - (Real.sqrt 2)⁻¹ / 4 → ∃ C : ℝ, ∀ x : LM,
            riemannianEDistOf gL x₀ x < ENNReal.ofReal r → metricScalarAt gL x ≤ C)) := by
  intro A hA s y ρ h1 h2 h3 h5 h6 h9 h11 a1
  have hpos : ∀ n, 0 < metricScalarAt (s n).metric (y n) := fun n =>
    lt_of_lt_of_le (inv_pos.mpr (pow_pos
      (Hp.parameters.neckRadius_pos _ (s n).positive.le) 2)) (h2 n)
  have hRb : 0 < ρ - (Real.sqrt 2)⁻¹ / 4 := by
    have h1 : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith only [h11, h2]
  have hs2 : 0 < (Real.sqrt 2)⁻¹ / 4 := by positivity
  have hcompact : ∀ R : ℝ, 0 < R → R < ρ - (Real.sqrt 2)⁻¹ / 4 → ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf
        (scaleMetric (metricScalarAt (s n).metric (y n)) (hpos n) (s n).metric) (y n) R) :=
    fun _ _ _ => Filter.Eventually.of_forall fun _ =>
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
  have hvol : ∀ r R : ℝ, 0 < r → r < R → R < ρ - (Real.sqrt 2)⁻¹ / 4 → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf
          (scaleMetric (metricScalarAt (s n).metric (y n)) (hpos n) (s n).metric) (y n) r,
        ENNReal.ofReal (κ * a ^ 3) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (s n).stage.Carrier
            (scaleMetric (metricScalarAt (s n).metric (y n)) (hpos n) (s n).metric)
            (riemannianBallOf (scaleMetric (metricScalarAt (s n).metric (y n)) (hpos n)
              (s n).metric) x a) := by
    intro r R hr hrR hRRb C hC
    obtain ⟨v, hv, hvℓ⟩ := a1 ((r + R) / 2)
      (by linarith only [hr, hrR]) (by linarith only [hrR, hRRb])
    set a := min (min 1 ((R - r) / 2)) (1 / (C + 1)) with ha_def
    have ha1 : a ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have ha2 : a ≤ (R - r) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have ha3 : a ≤ 1 / (C + 1) := min_le_right _ _
    have hapos : 0 < a := lt_min (lt_min one_pos (by linarith only [hrR]))
      (one_div_pos.mpr (by linarith only [hC]))
    refine ⟨a, v, hapos, hv, by linarith only [ha2, hrR], ?_, ?_⟩
    · have haC : a * C ≤ 1 := by
        rw [le_div_iff₀ (by linarith only [hC])] at ha3
        nlinarith only [ha3, hapos]
      have hac0 : 0 ≤ a * C := mul_nonneg hapos.le hC
      have h4 : a ^ 4 * C ^ 2 = a ^ 2 * (a * C) ^ 2 := by ring
      rw [h4]
      have hA : a ^ 2 ≤ 1 := by nlinarith only [ha1, hapos]
      have hB : (a * C) ^ 2 ≤ 1 := by nlinarith only [haC, hac0]
      calc a ^ 2 * (a * C) ^ 2 ≤ 1 * 1 :=
            mul_le_mul hA hB (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · filter_upwards [hvℓ a hapos (le_min ha1 (by linarith only [ha2, hRRb]))] with n hn x hx
      set Q := metricScalarAt (s n).metric (y n) with hQ_def
      have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr (hpos n)
      have e1 : Real.sqrt Q * ((r + R) / 2 / Real.sqrt Q) = (r + R) / 2 := by
        rw [mul_comm, div_mul_cancel₀ _ hsQ.ne']
      have e2 : Real.sqrt Q * (a / Real.sqrt Q) = a := by
        rw [mul_comm, div_mul_cancel₀ _ hsQ.ne']
      have hx' : x ∈ riemannianBallOf (s n).metric (y n) ((r + R) / 2 / Real.sqrt Q) := by
        rw [← riemannianBallOf_scaleMetric Q (hpos n) (s n).metric (y n), e1]
        change riemannianEDistOf _ (y n) x < _
        exact lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff
          (by linarith only [hr, hrR])).mpr (by linarith only [hrR]))
      have h := hn x hx'
      have h' : ENNReal.ofReal v * ENNReal.ofReal (a / Real.sqrt Q) ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (s n).stage.Carrier (s n).metric
            (riemannianBallOf (s n).metric x (a / Real.sqrt Q)) := by
        rw [← ENNReal.ofReal_pow (div_pos hapos hsQ).le, ← ENNReal.ofReal_mul hv.le]
        exact h
      have hiff := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_ball_ge_scaleMetric_iff
        (s n).metric Q (hpos n) x (a / Real.sqrt Q) (ENNReal.ofReal v)
      simp only [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, finrank_euclideanSpace, Fintype.card_fin, e2] at hiff
      rw [ENNReal.ofReal_mul hv.le, ENNReal.ofReal_pow hapos.le]
      exact hiff.mpr h'
  have hsec : ∀ r : ℝ, r < ρ - (Real.sqrt 2)⁻¹ / 4 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ w : (s n).stage.Carrier,
        riemannianEDistOf (scaleMetric (metricScalarAt (s n).metric (y n)) (hpos n) (s n).metric)
            (y n) w < ENNReal.ofReal r →
          SectionalBoundedBelowAt
            (scaleMetric (metricScalarAt (s n).metric (y n)) (hpos n) (s n).metric) w (-ε) := by
    intro r hr ε hε
    filter_upwards [sectional_almost_nonneg_on_ball Hp s y ρ h3 h9 r
      (by linarith only [hr, hs2]) ε hε]
      with n hn w hw
    have hsQ : 0 < Real.sqrt (metricScalarAt (s n).metric (y n)) := Real.sqrt_pos.mpr (hpos n)
    have e1 : Real.sqrt (metricScalarAt (s n).metric (y n)) *
        (r / Real.sqrt (metricScalarAt (s n).metric (y n))) = r := by
      rw [mul_comm, div_mul_cancel₀ _ hsQ.ne']
    have hw' : w ∈ riemannianBallOf (s n).metric (y n)
        (r / Real.sqrt (metricScalarAt (s n).metric (y n))) := by
      rw [← riemannianBallOf_scaleMetric _ (hpos n) (s n).metric (y n), e1]
      exact hw
    have hεQ : -(ε * metricScalarAt (s n).metric (y n)) /
        metricScalarAt (s n).metric (y n) = -ε := by
      rw [neg_div, neg_inj]
      exact mul_div_cancel_right₀ ε (ne_of_gt (hpos n))
    simpa only [hεQ] using
      (DifferentialGeometry.Geometry.Metric.sectionalBoundedBelowAt_scaleMetric
        (g := (s n).metric)
        (Ksec := -(ε * metricScalarAt (s n).metric (y n))) (x := w)
        (hn w hw') (metricScalarAt (s n).metric (y n)) (hpos n))
  obtain ⟨LM, i1, i2, i3, i4, i5, gL, x₀, f, hf, φ, src, hPHI, hbase, hrad0, hcl, -, -, hscal,
      hradial, hpair, hsecL, hscb⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.sliceLocalCompactness (fun n => (s n).stage.Carrier) (fun n => (s n).metric) y
      (fun n => metricScalarAt (s n).metric (y n)) hpos hRb hcompact
      (hShi A hA s y ρ h1 h2 h3 h5 h6 h9 h11 a1 hpos) hvol hsec
  have hconv : ∀ k (a b : (s (f k)).stage.Carrier),
      (riemannianEDistOf (scaleMetric (metricScalarAt (s (f k)).metric (y (f k))) (hpos (f k))
          (s (f k)).metric) a b).toReal =
        Real.sqrt (metricScalarAt (s (f k)).metric (y (f k))) *
          (riemannianEDistOf (s (f k)).metric a b).toReal := by
    intro k a b
    rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  refine ⟨LM, i1, i2, i3, i4, i5, gL, x₀, f, hf, φ, ⟨src, hPHI⟩, hbase, hrad0, hcl, ?_, ?_,
    hsecL, hscb⟩
  · intro K hK ε hε
    filter_upwards [hscal K hK ε hε, hradial K hK ε hε] with k hk1 hk2 x hx
    refine ⟨hk1 x hx, ?_⟩
    rw [← hconv]
    exact hk2 x hx
  · intro K hK hK3 ε hε
    filter_upwards [hpair K hK hK3 ε hε] with k hk x hx x' hx'
    rw [← hconv]
    exact hk x hx x' hx'

end DifferentialGeometry.RicciFlow.LongTime

end
