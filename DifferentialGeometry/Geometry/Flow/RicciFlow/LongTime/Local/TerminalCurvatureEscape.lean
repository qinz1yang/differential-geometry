module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.TerminalScalarBall
public import DifferentialGeometry.Geometry.Metric.Distance.SublevelMinimizer
public import DifferentialGeometry.Analysis.Asymptotics.RadiusEscape

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime.Local
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood (CanonicalWitness)
open scoped _root_.Manifold ContDiff NNReal

universe u

theorem exists_terminal_scalar_escape_radius_of_gradient_bound_on_region
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (x : ∀ n, (G n).terminalRegularOpen)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    (C : ℝ≥0) (q : ℕ → ℝ) (hqQ : ∀ n, q n ≤ Q n)
    (U : ∀ n, Set (P n).Carrier)
    (hgradient : ∀ n, ∀ y ∈ U n, ∀ t ∈ Ioo (a n) (s n),
      q n < (G n).flow.scalar t y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |Evolution.Curvature.scalarDifferential (G n).flow t y v| ≤ C * (G n).flow.scalar t y *
          Real.sqrt ((G n).flow.scalar t y) *
            Real.sqrt (((G n).flow.metric t).inner y v v))
    (hU : ∀ n, ∀ᶠ t in 𝓝[<] s n, riemannianBallOf ((G n).flow.metric t) (x n).val
      (2 * (localPropagationRadius C / Real.sqrt (2 * Q n))) ⊆ U n)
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
      ((L n).scalar_le_on_small_ball_of_gradient_bound_local C (hQ n) (hqQ n) (U n)
        (hgradient n) (x n) (hU n) (hx n) y hball)
  obtain ⟨R, ind, hR, hind, hinner, y, hfinite, hdist, hscalar⟩ :=
    DifferentialGeometry.Analysis.exists_subsequence_radius_escape d f hr₀ hsmall hfail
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
  apply ((L n).isCompact_scalar_sublevel (A * Q n)).of_isClosed_subset
  · exact isClosed_le (by
      unfold riemannianEDistOf
      exact DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist _ (x n))
      continuous_const
  · intro y hy
    exact (div_le_iff₀ (hQ n)).mp (hbound y hy)

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem exists_terminal_scalar_level_minimizers
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (p z : ∀ n, (G n).terminalRegularOpen)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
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
  have hA (n) : 2 ≤ A n := le_min (by linarith [Nat.cast_nonneg (α := ℝ) n]) (hhigh n)
  let g := fun n => scaleMetric (Q n) (hQ n) (L n).metric
  let f := fun n (x : (G n).terminalRegularOpen) => metricScalarAt (L n).metric x / Q n
  have hf (n) : Continuous (f n) := (metricScalar_smooth (L n).metric).continuous.div_const _
  have hK (n) : IsCompact {x : (G n).terminalRegularOpen | f n x ≤ A n} := by
    have heq : {x : (G n).terminalRegularOpen | f n x ≤ A n} =
        {x : (G n).terminalRegularOpen | metricScalarAt (L n).metric x ≤ A n * Q n} := by
      ext x
      exact div_le_iff₀ (hQ n)
    rw [heq]
    exact (L n).isCompact_scalar_sublevel (A n * Q n)
  have hpA (n) : f n (p n) < A n := by
    have hbase : f n (p n) ≤ 1 := (div_le_one (hQ n)).mpr (hp n)
    linarith [hA n]
  have hzA (n) : A n ≤ f n (z n) := min_le_right _ _
  have hfin (n) : riemannianEDistOf (g n) (p n) (z n) ≠ ⊤ := by
    rw [DifferentialGeometry.edistOf_scale]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinite n)
  choose y gamma hlevel hfiniteY hle hzero hend hsmooth hbelow hbound hdist using
    fun n => Geometry.exists_minimizing_segment_to_level_of_isCompact_sublevel
      (g n) (f n) (hf n) (hK n) (p n) (z n) (hpA n) (hzA n) (hfin n)
  exact ⟨A, y, gamma, fun _ => rfl, hlevel, hfiniteY, hle,
    fun n => ⟨hzero n, hend n, hsmooth n, hbelow n, hbound n, hdist n⟩⟩

theorem exists_terminal_minimizing_segments_at_scalar_escape_radius_of_distance_limit
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (p z : ∀ n, (G n).terminalRegularOpen)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    (hp : ∀ n, metricScalarAt (L n).metric (p n) ≤ Q n)
    (hfinite : ∀ n, riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (z n) ≠ ⊤)
    {R : ℝ}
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
        (∀ n, ∀ t ∈ Ico 0 (ell n),
          metricScalarAt (L (ind n)).metric (gamma n t) / Q (ind n) < A n) ∧
        (∀ n, ∀ t ∈ Icc 0 (ell n),
          metricScalarAt (L (ind n)).metric (gamma n t) / Q (ind n) ≤ A n) ∧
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
    rw [htop, ENNReal.mul_top
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr (hQ (ind n))))] at hh
    exact hh rfl
  obtain ⟨A, y, gamma, hA, hlevel, hfiny, hle, hsegments⟩ :=
    exists_terminal_scalar_level_minimizers (P ∘ ind) (a ∘ ind) (s ∘ ind)
      (fun n => G (ind n)) (fun n => L (ind n)) (fun n => p (ind n)) (fun n => z (ind n))
      (Q ∘ ind) (fun n => hQ (ind n))
      (fun n => hp (ind n)) (fun n => hN (ind n) (Nat.le_add_left N n)) hfinOriginal
  simp only [Function.comp_apply] at hA hlevel hfiny hle hsegments
  let ell := fun n => (riemannianEDistOf
    (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) (y n)).toReal
  have hAhigh : Tendsto A atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop B,
      (hhigh.comp hind.tendsto_atTop).eventually_ge_atTop B] with n hn hzn
    rw [hA n]
    exact le_min (by linarith) hzn
  have hinner' : ∀ r : ℝ, 0 < r → r < R → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ x : (G (ind n)).terminalRegularOpen,
        riemannianEDistOf (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) x <
          ENNReal.ofReal r → metricScalarAt (L (ind n)).metric x / Q (ind n) ≤ C := by
    intro r hr hrR
    obtain ⟨C, hC⟩ := hinner r hr hrR
    exact ⟨C, hind.tendsto_atTop.eventually hC⟩
  have hYhigh :
      Tendsto (fun n => metricScalarAt (L (ind n)).metric (y n) / Q (ind n)) atTop atTop := by
    simpa only [hlevel] using hAhigh
  have hell := (DifferentialGeometry.Analysis.tendsto_radius_of_inner_bounds_of_escape
    (fun n x => riemannianEDistOf (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric)
      (p (ind n)) x)
    (fun n x => metricScalarAt (L (ind n)).metric x / Q (ind n)) hinner'
    (fun n => z (ind n)) y (fun n => hfinite (ind n)) hle
    (hdist.comp hind.tendsto_atTop) hYhigh).2
  have hellpos (n) : 0 < ell n := by
    have hA2 : 2 ≤ A n := by
      rw [hA n]
      exact le_min (by linarith [Nat.cast_nonneg (α := ℝ) n]) (hN (ind n) (Nat.le_add_left N n))
    have hne : (p (ind n)) ≠ y n := by
      intro h
      have hbase := (div_le_one (hQ (ind n))).mpr (hp (ind n))
      rw [h, hlevel n] at hbase
      linarith
    have hdne : riemannianEDistOf
        (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) (y n) ≠ 0 := by
      intro hzero
      have hseg := (hsegments n).1
      have hend := (hsegments n).2.1
      rw [hzero, ENNReal.toReal_zero, hseg] at hend
      exact hne hend
    exact ENNReal.toReal_pos hdne (hfiny n)
  have heqd (n) : riemannianEDistOf
      (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) (y n) =
        ENNReal.ofReal (ell n) :=
    (ENNReal.ofReal_toReal (hfiny n)).symm
  refine ⟨ind, hind, A, ell, y, gamma, hA, hAhigh, hell, hellpos, hlevel, heqd,
    (fun n => (heqd n).symm ▸ hle n), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n => ⟨(hsegments n).1, (hsegments n).2.1⟩
  · exact fun n => (hsegments n).2.2.1
  · exact fun n => (hsegments n).2.2.2.1
  · exact fun n => (hsegments n).2.2.2.2.1
  · exact fun n => (hsegments n).2.2.2.2.2

end DifferentialGeometry.RicciFlow.LongTime.Local
