module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalSphericalBarrier
public import DifferentialGeometry.Topology.EMetricSpace.FiniteDistanceLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalNeckGeometry
public import DifferentialGeometry.Geometry.Metric.Distance.SublevelMinimizer
public import DifferentialGeometry.Analysis.Real.EscapeRadius

public section

noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood (CanonicalWitness)
open scoped _root_.Manifold ContDiff NNReal

universe u

private theorem tendsto_radius_of_inner_bounds_of_escape
    {M : ℕ → Type*} (d : ∀ n, M n → ℝ≥0∞) (f : ∀ n, M n → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hinner : ∀ r : ℝ, 0 < r → r < R → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ y, d n y < ENNReal.ofReal r → f n y ≤ C)
    (z y : ∀ n, M n) (hfinite : ∀ n, d n (z n) ≠ ⊤)
    (hupper : ∀ n, d n (y n) ≤ d n (z n))
    (hdist : Tendsto (fun n => (d n (z n)).toReal) atTop (𝓝 R))
    (hscalar : Tendsto (fun n => f n (y n)) atTop atTop) :
    (∀ n, d n (y n) ≠ ⊤) ∧ Tendsto (fun n => (d n (y n)).toReal) atTop (𝓝 R) := by
  have hfin (n) : d n (y n) ≠ ⊤ := ne_top_of_le_ne_top (hfinite n) (hupper n)
  refine ⟨hfin, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    obtain ⟨r, hrlo, hrhi⟩ := exists_between (max_lt (by linarith : (0 : ℝ) < R) ha)
    have hr : 0 < r := (le_max_left _ _).trans_lt hrlo
    have har : a < r := (le_max_right _ _).trans_lt hrlo
    obtain ⟨C, hC⟩ := hinner r hr hrhi
    filter_upwards [hC, hscalar.eventually_gt_atTop C] with n hn hhigh
    have hnot : ¬ d n (y n) < ENNReal.ofReal r := fun h => (not_lt_of_ge (hn _ h)) hhigh
    have hlow : r ≤ (d n (y n)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (hfin n)).mp (le_of_not_gt hnot)
    exact har.trans_le hlow
  · intro b hb
    filter_upwards [hdist.eventually_lt_const hb] with n hn
    exact (ENNReal.toReal_mono (hfinite n) (hupper n)).trans_lt hn

theorem exists_terminal_scalar_escape_radius_of_derivative_bounds
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (x : ∀ n, (G n).terminalRegularOpen)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    (C : ℝ≥0) (q : ℕ → ℝ) (hqQ : ∀ n, q n ≤ Q n)
    (hgradient : ∀ n, ∀ y : (P n).Carrier, ∀ t ∈ Ioo (a n) (s n),
      q n < (G n).flow.scalar t y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |Evolution.Curvature.scalarDifferential (G n).flow t y v| ≤ C * (G n).flow.scalar t y *
          Real.sqrt ((G n).flow.scalar t y) * Real.sqrt (((G n).flow.metric t).inner y v v))
    (D : ℕ → ℝ≥0)
    (htime : ∀ n, ∀ y : (P n).Carrier, ∀ t ∈ Ioo (a n) (s n),
      q n < (G n).flow.scalar t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ D n * (G n).flow.scalar t y ^ 2)
    (hx : ∀ n, metricScalarAt (L n).metric (x n) ≤ Q n)
    (hfail : ∃ r : ℝ, 0 < r ∧ ¬ ∃ A : ℝ,
      ∀ᶠ n in atTop, ∀ y : (G n).terminalRegularOpen,
        riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (x n) y < ENNReal.ofReal r →
          metricScalarAt (L n).metric y / Q n ≤ A) :
    ∃ (R : ℝ) (ind : ℕ → ℕ), 0 < R ∧ StrictMono ind ∧
      (∀ r : ℝ, 0 < r → r < R → ∃ A : ℝ,
        ∀ᶠ n in atTop,
          IsCompact (riemannianClosedBallOf
            (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r) ∧
          ∀ y : (G n).terminalRegularOpen,
            y ∈ riemannianClosedBallOf
              (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r →
              metricScalarAt (L n).metric y / Q n ≤ A) ∧
      ∃ y : ∀ n, (G (ind n)).terminalRegularOpen,
        (∀ n, riemannianEDistOf
          (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (x (ind n)) (y n) ≠ ⊤) ∧
        Tendsto (fun n => (riemannianEDistOf
          (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (x (ind n)) (y n)).toReal)
          atTop (𝓝 R) ∧
        Tendsto (fun n => metricScalarAt (L (ind n)).metric (y n) / Q (ind n)) atTop atTop := by
  let d := fun n (y : (G n).terminalRegularOpen) =>
    riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (x n) y
  let f := fun n (y : (G n).terminalRegularOpen) => metricScalarAt (L n).metric y / Q n
  let r₀ := localPropagationRadius C / (2 * Real.sqrt 2)
  have hr₀ : 0 < r₀ := div_pos (localPropagationRadius_pos C.coe_nonneg) (by positivity)
  have hsmall : ∃ A : ℝ, ∀ᶠ n in atTop, ∀ y, d n y < ENNReal.ofReal r₀ → f n y ≤ A := by
    refine ⟨6, Eventually.of_forall fun n y hy => ?_⟩
    have hball : y ∈ riemannianClosedBallOf (L n).metric (x n)
        (localPropagationRadius C / (2 * Real.sqrt (2 * Q n))) := by
      have heq : r₀ = Real.sqrt (Q n) *
          (localPropagationRadius C / (2 * Real.sqrt (2 * Q n))) := by
        dsimp [r₀]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr (hQ n))]
      have hclosed : y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r₀ := hy.le
      rw [heq, DifferentialGeometry.riemannianClosedBallOf_scaleMetric] at hclosed
      exact hclosed
    exact (div_le_iff₀ (hQ n)).mpr
      ((L n).scalar_le_on_small_ball_of_gradient_bound C (hQ n) (hqQ n) (hgradient n) (x n) (hx n) y hball)
  obtain ⟨R, ind, hR, hind, hinner, y, hfinite, hdist, hscalar⟩ :=
    DifferentialGeometry.Analysis.Real.exists_strictMono_subsequence_escape d f hsmall hfail
  refine ⟨R, ind, hr₀.trans_le hR, hind, ?_, y, hfinite, hdist, hscalar⟩
  intro r hr hrR
  obtain ⟨A, hA⟩ := hinner ((r + R) / 2) (by linarith)
  refine ⟨A, hA.mono fun n hn => ?_⟩
  have hbound : ∀ y : (G n).terminalRegularOpen,
      y ∈ riemannianClosedBallOf (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r →
        metricScalarAt (L n).metric y / Q n ≤ A := by
    intro y hy
    exact hn y (hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)))
  refine ⟨?_, hbound⟩
  have hderiv : ∀ y : (P n).Carrier, ∀ t ∈ Ioo (a n) (s n), Q n < (G n).flow.scalar t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ D n * (G n).flow.scalar t y ^ 2 := by
    intro y t ht hy
    exact htime n y t ht ((hqQ n).trans_lt hy)
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      (G n).lt (G n).flow (G n).equation (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  apply ((L n).isCompact_scalar_sublevel_of_time_derivative_bound
    (hQ n) hderiv hPhi hpinch (A * Q n)).of_isClosed_subset
  · exact isClosed_le (by
      unfold riemannianEDistOf
      exact DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist _ (x n))
      continuous_const
  · intro y hy
    exact (div_le_iff₀ (hQ n)).mp (hbound y hy)

theorem exists_terminal_scalar_escape_radius
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (x : ∀ n, (G n).terminalRegularOpen)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    {eps C1 : ℝ} (C : ℝ≥0) (q : ℕ → ℝ) (hqQ : ∀ n, q n ≤ Q n)
    (hcanonical : ∀ n, ∀ y : (P n).Carrier, ∀ t ∈ Ioo (a n) (s n),
      q n < (G n).flow.scalar t y →
      Nonempty (CanonicalWitness (G n).flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ (G n).lt) eps C1 C y t))
    (hx : ∀ n, metricScalarAt (L n).metric (x n) ≤ Q n)
    (hfail : ∃ r : ℝ, 0 < r ∧ ¬ ∃ A : ℝ,
      ∀ᶠ n in atTop, ∀ y : (G n).terminalRegularOpen,
        riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (x n) y < ENNReal.ofReal r →
          metricScalarAt (L n).metric y / Q n ≤ A) :
    ∃ (R : ℝ) (ind : ℕ → ℕ), 0 < R ∧ StrictMono ind ∧
      (∀ r : ℝ, 0 < r → r < R → ∃ A : ℝ,
        ∀ᶠ n in atTop,
          IsCompact (riemannianClosedBallOf
            (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r) ∧
          ∀ y : (G n).terminalRegularOpen,
            y ∈ riemannianClosedBallOf
              (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r →
              metricScalarAt (L n).metric y / Q n ≤ A) ∧
      ∃ y : ∀ n, (G (ind n)).terminalRegularOpen,
        (∀ n, riemannianEDistOf
          (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (x (ind n)) (y n) ≠ ⊤) ∧
        Tendsto (fun n => (riemannianEDistOf
          (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (x (ind n)) (y n)).toReal)
          atTop (𝓝 R) ∧
        Tendsto (fun n => metricScalarAt (L (ind n)).metric (y n) / Q (ind n)) atTop atTop := by
  exact exists_terminal_scalar_escape_radius_of_derivative_bounds P a s G L x Q hQ C q hqQ
    (fun n z t ht hz v => (hcanonical n z t ht hz).some.gradient v) (fun _ => C)
    (fun n z t ht hz => (hcanonical n z t ht hz).some.time_derivative) hx hfail

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem terminal_level_sublevel_isCompact
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}
    (L : G.TerminalLimitMetric) {q : ℝ} (hq : 0 < q) (D : ℝ≥0)
    (htime : ∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ D * G.flow.scalar t x ^ 2)
    (A : ℝ) : IsCompact {x : G.terminalRegularOpen | metricScalarAt L.metric x ≤ A} := by
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  exact L.isCompact_scalar_sublevel_of_time_derivative_bound hq htime hPhi hpinch A

private theorem exists_terminal_scalar_level_minimizers
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (p z : ∀ n, (G n).terminalRegularOpen)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    (D : ℕ → ℝ≥0)
    (htime : ∀ n, ∀ x : (P n).Carrier, ∀ t ∈ Ioo (a n) (s n), Q n < (G n).flow.scalar t x →
      |derivWithin (fun v => (G n).flow.scalar v x) (Iic t) t| ≤ D n * (G n).flow.scalar t x ^ 2)
    (hp : ∀ n, metricScalarAt (L n).metric (p n) ≤ Q n)
    (hhigh : ∀ n, 2 ≤ metricScalarAt (L n).metric (z n) / Q n)
    (hfinite : ∀ n, riemannianEDistOf (L n).metric (p n) (z n) ≠ ⊤) :
    ∃ (A : ℕ → ℝ) (y : ∀ n, (G n).terminalRegularOpen)
      (gamma : ∀ n, ℝ → (G n).terminalRegularOpen),
      (∀ n, A n = min ((n : ℝ) + 2) (metricScalarAt (L n).metric (z n) / Q n)) ∧
      (∀ n, metricScalarAt (L n).metric (y n) / Q n = A n) ∧
      (∀ n, riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (y n) ≠ ⊤) ∧
      (∀ n, riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (y n) ≤
        riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (z n)) ∧
      ∀ n,
        let ell := (riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (y n)).toReal
        gamma n 0 = p n ∧ gamma n ell = y n ∧
        ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (gamma n) (Icc 0 ell) ∧
        (∀ t ∈ Ico 0 ell, metricScalarAt (L n).metric (gamma n t) / Q n < A n) ∧
        (∀ t ∈ Icc 0 ell, metricScalarAt (L n).metric (gamma n t) / Q n ≤ A n) ∧
        ∀ t ∈ Icc 0 ell, ∀ u ∈ Icc 0 ell,
          riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (gamma n t) (gamma n u) =
            ENNReal.ofReal |t - u| := by
  classical
  let A : ℕ → ℝ := fun n => min ((n : ℝ) + 2) (metricScalarAt (L n).metric (z n) / Q n)
  have hA (n) : 2 ≤ A n :=
    le_min (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)) (hhigh n)
  let g := fun n => scaleMetric (Q n) (hQ n) (L n).metric
  let f := fun n (x : (G n).terminalRegularOpen) => metricScalarAt (L n).metric x / Q n
  have hf (n) : Continuous (f n) := (metricScalar_smooth (L n).metric).continuous.div_const _
  have hK (n) : IsCompact {x : (G n).terminalRegularOpen | f n x ≤ A n} := by
    convert terminal_level_sublevel_isCompact (L n) (hQ n) (D n) (htime n) (A n * Q n) using 1
    ext x
    exact div_le_iff₀ (hQ n)
  have hpA (n) : f n (p n) < A n := by
    have hbase : f n (p n) ≤ 1 := (div_le_one (hQ n)).mpr (hp n)
    exact hbase.trans_lt ((by norm_num : (1 : ℝ) < 2).trans_le (hA n))
  have hzA (n) : A n ≤ f n (z n) := min_le_right _ _
  have hfin (n) : riemannianEDistOf (g n) (p n) (z n) ≠ ⊤ := by
    rw [DifferentialGeometry.edistOf_scale]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinite n)
  choose y gamma hlevel hfiniteY hle hzero hend hsmooth hbelow hbound hdist using
    fun n => Geometry.exists_minimizing_segment_to_level_of_isCompact_sublevel
      (g n) (f n) (hf n) (hK n) (p n) (z n) (hpA n) (hzA n) (hfin n)
  exact ⟨A, y, gamma, fun _ => rfl, hlevel, hfiniteY, hle,
    fun n => ⟨hzero n, hend n, hsmooth n, hbelow n, hbound n, hdist n⟩⟩

theorem exists_terminal_minimizing_segments_at_scalar_escape_radius
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (p z : ∀ n, (G n).terminalRegularOpen)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    (D : ℕ → ℝ≥0)
    (htime : ∀ n, ∀ x : (P n).Carrier, ∀ t ∈ Ioo (a n) (s n), Q n < (G n).flow.scalar t x →
      |derivWithin (fun v => (G n).flow.scalar v x) (Iic t) t| ≤ D n * (G n).flow.scalar t x ^ 2)
    (hp : ∀ n, metricScalarAt (L n).metric (p n) ≤ Q n)
    (hfinite : ∀ n, riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (z n) ≠ ⊤)
    {R : ℝ} (hR : 0 < R)
    (hdist : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (z n)).toReal) atTop (𝓝 R))
    (hhigh : Tendsto (fun n => metricScalarAt (L n).metric (z n) / Q n) atTop atTop)
    (hinner : ∀ r : ℝ, 0 < r → r < R → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ y : (G n).terminalRegularOpen,
        riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) y < ENNReal.ofReal r →
          metricScalarAt (L n).metric y / Q n ≤ C) :
    ∃ (ind : ℕ → ℕ), StrictMono ind ∧
      ∃ (A ell : ℕ → ℝ) (y : ∀ n, (G (ind n)).terminalRegularOpen)
        (gamma : ∀ n, ℝ → (G (ind n)).terminalRegularOpen),
        (∀ n, A n = min ((n : ℝ) + 2) (metricScalarAt (L (ind n)).metric (z (ind n)) / Q (ind n))) ∧
        Tendsto A atTop atTop ∧ Tendsto ell atTop (𝓝 R) ∧
        (∀ n, 0 < ell n) ∧
        (∀ n, metricScalarAt (L (ind n)).metric (y n) / Q (ind n) = A n) ∧
        (∀ n, riemannianEDistOf (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric)
          (p (ind n)) (y n) = ENNReal.ofReal (ell n)) ∧
        (∀ n, ENNReal.ofReal (ell n) ≤ riemannianEDistOf
          (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) (z (ind n))) ∧
        (∀ n, gamma n 0 = p (ind n) ∧ gamma n (ell n) = y n) ∧
        (∀ n, ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (gamma n) (Icc 0 (ell n))) ∧
        (∀ n, ∀ t ∈ Ico 0 (ell n), metricScalarAt (L (ind n)).metric (gamma n t) / Q (ind n) < A n) ∧
        (∀ n, ∀ t ∈ Icc 0 (ell n), metricScalarAt (L (ind n)).metric (gamma n t) / Q (ind n) ≤ A n) ∧
        ∀ n, ∀ t ∈ Icc 0 (ell n), ∀ u ∈ Icc 0 (ell n),
          riemannianEDistOf (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric)
            (gamma n t) (gamma n u) = ENNReal.ofReal |t - u| := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hhigh.eventually_ge_atTop 2)
  let ind : ℕ → ℕ := fun n => n + N
  have hind : StrictMono ind := fun _ _ h => Nat.add_lt_add_right h N
  have hfinOriginal (n) : riemannianEDistOf (L (ind n)).metric (p (ind n)) (z (ind n)) ≠ ⊤ := by
    have hh := hfinite (ind n)
    rw [DifferentialGeometry.edistOf_scale] at hh
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr (hQ (ind n))))] at hh
    exact hh rfl
  obtain ⟨A, y, gamma, hA, hlevel, hfiny, hle, hsegments⟩ :=
    exists_terminal_scalar_level_minimizers (P ∘ ind) (a ∘ ind) (s ∘ ind)
      (fun n => G (ind n)) (fun n => L (ind n)) (fun n => p (ind n)) (fun n => z (ind n))
      (Q ∘ ind) (fun n => hQ (ind n)) (D ∘ ind) (fun n => htime (ind n))
      (fun n => hp (ind n)) (fun n => hN (ind n) (Nat.le_add_left N n)) hfinOriginal
  dsimp only [Function.comp_apply] at hA hlevel hfiny hle hsegments
  let ell := fun n => (riemannianEDistOf
    (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) (y n)).toReal
  let scalar := fun n (x : (G (ind n)).terminalRegularOpen) =>
    metricScalarAt (L (ind n)).metric x / Q (ind n)
  have hAhigh : Tendsto A atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop B,
      (hhigh.comp hind.tendsto_atTop).eventually_ge_atTop B] with n hn hzn
    rw [hA n]
    exact le_min (hn.trans (le_add_of_nonneg_right (by norm_num))) hzn
  have hinner' : ∀ r : ℝ, 0 < r → r < R → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ x : (G (ind n)).terminalRegularOpen,
        riemannianEDistOf (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) x <
          ENNReal.ofReal r → scalar n x ≤ C := by
    intro r hr hrR
    obtain ⟨C, hC⟩ := hinner r hr hrR
    exact ⟨C, hind.tendsto_atTop.eventually hC⟩
  have hYhigh : Tendsto (fun n => scalar n (y n)) atTop atTop :=
    hAhigh.congr' (Eventually.of_forall fun n => (hlevel n).symm)
  have hell := (tendsto_radius_of_inner_bounds_of_escape
    (fun n x => riemannianEDistOf (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) x)
    scalar hR hinner'
    (fun n => z (ind n)) y (fun n => hfinite (ind n)) hle
    (hdist.comp hind.tendsto_atTop) hYhigh).2
  have hellpos (n) : 0 < ell n := by
    have hA2 : 2 ≤ A n := by
      rw [hA n]
      exact le_min (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n))
        (hN (ind n) (Nat.le_add_left N n))
    have hne : (p (ind n)) ≠ y n := by
      intro h
      have hbase := (div_le_one (hQ (ind n))).mpr (hp (ind n))
      have hybase : scalar n (y n) ≤ 1 := (congrArg (scalar n) h).symm.le.trans hbase
      have hAone : A n ≤ 1 := (hlevel n).symm.le.trans hybase
      exact (by norm_num : ¬ (2 : ℝ) ≤ 1) (hA2.trans hAone)
    have hdne : riemannianEDistOf
        (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) (y n) ≠ 0 := by
      intro hzero
      have hend : gamma n (ell n) = y n := (hsegments n).2.1
      have hellzero : ell n = 0 := congrArg ENNReal.toReal hzero
      exact hne ((hsegments n).1.symm.trans (hellzero ▸ hend))
    exact ENNReal.toReal_pos hdne (hfiny n)
  have heqd (n) : riemannianEDistOf
      (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) (y n) = ENNReal.ofReal (ell n) :=
    (ENNReal.ofReal_toReal (hfiny n)).symm
  refine ⟨ind, hind, A, ell, y, gamma, hA, hAhigh, hell, hellpos, hlevel, heqd,
    (fun n => (heqd n).symm.le.trans (hle n)), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n => ⟨(hsegments n).1, (hsegments n).2.1⟩
  · exact fun n => (hsegments n).2.2.1
  · exact fun n => (hsegments n).2.2.2.1
  · exact fun n => (hsegments n).2.2.2.2.1
  · exact fun n => (hsegments n).2.2.2.2.2

private theorem same_component_of_finite_terminal_distance
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen)
    (x y : G.terminalRegularOpen) (hfinite : riemannianEDistOf g x y ≠ ⊤) :
    x.val ∈ connectedComponent y.val := by
  obtain ⟨γ, hγ0, hγ1, hγ, _⟩ := DifferentialGeometry.exists_lt_of_edistOf_lt g
    (lt_top_iff_ne_top.mpr hfinite)
  have hconn := isPreconnected_Icc.image γ hγ.continuousOn
  have hy : y ∈ connectedComponent x := hconn.subset_connectedComponent
    ⟨0, by norm_num, hγ0⟩ ⟨1, by norm_num, hγ1⟩
  have hxy : x ∈ connectedComponent y := (connectedComponent_eq hy) ▸ mem_connectedComponent
  exact continuous_subtype_val.mapsTo_connectedComponent y hxy

theorem exists_terminal_scalar_escape_spatial_necks
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (x : ∀ n, (G n).terminalRegularOpen)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    {eps δ C1 : ℝ} (C : ℝ≥0) (hδ : 0 < δ) (hδsmall : δ < 1 / 20000)
    (hepsδ : eps < δ) (hfit : δ⁻¹ + 1 ≤ eps⁻¹)
    (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (hqQ : ∀ n, q n ≤ Q n)
    (hcanonical : ∀ n, ∀ y : (P n).Carrier, ∀ t ∈ Ioo (a n) (s n),
      q n < (G n).flow.scalar t y →
      ∃ W : CanonicalWitness (G n).flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ (G n).lt) eps C1 C y t, W.capTubeHasNeckChart eps)
    (hx : ∀ n, metricScalarAt (L n).metric (x n) ≤ Q n)
    (hfail : ∃ r : ℝ, 0 < r ∧ ¬ ∃ A : ℝ,
      ∀ᶠ n in atTop, ∀ y : (G n).terminalRegularOpen,
        riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (x n) y < ENNReal.ofReal r →
          metricScalarAt (L n).metric y / Q n ≤ A) :
    ∃ (R : ℝ) (ind : ℕ → ℕ), 0 < R ∧ StrictMono ind ∧
      (∀ r : ℝ, 0 < r → r < R → ∃ A : ℝ,
        ∀ᶠ n in atTop,
          IsCompact (riemannianClosedBallOf
            (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r) ∧
          ∀ y : (G n).terminalRegularOpen,
            y ∈ riemannianClosedBallOf
              (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r →
              metricScalarAt (L n).metric y / Q n ≤ A) ∧
      ∃ v : ∀ n, (G (ind n)).terminalRegularOpen,
        (∀ n, Nonempty (Geometry.Neck.SpatialNeck (L (ind n)).metric δ (v n))) ∧
        (∀ n, riemannianEDistOf
          (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (x (ind n)) (v n) ≠ ⊤) ∧
        Tendsto (fun n => (riemannianEDistOf
          (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (x (ind n)) (v n)).toReal)
          atTop (𝓝 R) ∧
        Tendsto (fun n => metricScalarAt (L (ind n)).metric (v n) / Q (ind n)) atTop atTop := by
  classical
  obtain ⟨R, ind, hR, hind, hinner, y, hfinite, hdist, hlarge⟩ :=
    exists_terminal_scalar_escape_radius P a s G L x Q hQ C q hqQ
      (fun n y t ht hy => ⟨(hcanonical n y t ht hy).choose⟩) hx hfail
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlarge.eventually_gt_atTop (max (1 : ℝ) C))
  let f : ℕ → ℕ := fun n => ind (n + N)
  have hf : StrictMono f := hind.comp (fun _ _ h => Nat.add_lt_add_right h N)
  have hratio (n) : max (1 : ℝ) C < metricScalarAt (L (f n)).metric (y (n + N)) / Q (f n) :=
    hN (n + N) (Nat.le_add_left N n)
  have hhigh (n) : q (f n) < metricScalarAt (L (f n)).metric (y (n + N)) := by
    have h := (lt_div_iff₀ (hQ (f n))).mp ((le_max_left 1 (C : ℝ)).trans_lt (hratio n))
    exact (hqQ (f n)).trans_lt (by simpa only [one_mul] using h)
  have hgap (n) : (C : ℝ) * metricScalarAt (L (f n)).metric (x (f n)) <
      metricScalarAt (L (f n)).metric (y (n + N)) := by
    have h := (lt_div_iff₀ (hQ (f n))).mp ((le_max_right 1 (C : ℝ)).trans_lt (hratio n))
    exact (mul_le_mul_of_nonneg_left (hx (f n)) C.coe_nonneg).trans_lt h
  have hcomp (n) : (x (f n)).val ∈ connectedComponent (y (n + N)).val :=
    same_component_of_finite_terminal_distance
      (scaleMetric (Q (f n)) (hQ (f n)) (L (f n)).metric)
      (x (f n)) (y (n + N)) (hfinite (n + N))
  obtain ⟨v, nk, _, hblow, hfinite', hdist'⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_spatial_neck_centers_at_escape_radius
      (fun n => P (f n)) (fun n => a (f n)) (fun n => s (f n))
      (fun n => G (f n)) (fun n => L (f n)) (fun n => y (n + N)) (fun n => x (f n))
      hδ hδsmall hepsδ hfit (fun n => q (f n)) (fun n => Q (f n))
      (fun n => hq (f n)) (fun n => hQ (f n))
      (fun n t ht hy => hcanonical (f n) (y (n + N)).val t ht hy)
      hhigh hcomp hgap (hlarge.comp (tendsto_add_atTop_nat N))
      (fun n => x (f n)) (fun n => hfinite (n + N)) (hdist.comp (tendsto_add_atTop_nat N))
  exact ⟨R, f, hR, hf, hinner, v, fun n => ⟨nk n⟩, hfinite', hdist', hblow⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
