module

public import DifferentialGeometry.Analysis.Calculus.LeftBadLocalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PostCoverLeftShift
import all Mathlib.Algebra.Algebra.Rat
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Rat
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.Rat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Instances.Rat
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v

theorem localized_left_bad_sequence {T : ℕ → Type u} {X : ∀ n, T n → Type v}
    {time : ∀ n, T n → ℝ} {Bad : ∀ n t, X n t → Prop}
    {scalar : ∀ n t, X n t → ℝ} {seedDistance : ∀ n t, X n t → ℝ≥0∞}
    {a σ R L : ℕ → ℝ} {D0 : ℕ → ℝ≥0∞}
    (h : ∀ n, LeftLocalizedBadAt (time n) (Bad n) (scalar n) (seedDistance n)
      (σ n) (R n) (L n) (D0 n))
    (ha : ∀ n, a n < σ n) (hR : ∀ n, 0 < R n) (hL : ∀ n, 0 < L n) :
    ∃ (t : ∀ n, T n) (z : ∀ n, X n (t n)),
      (∀ n, a n < time n (t n) ∧ time n (t n) < σ n ∧ Bad n (t n) (z n) ∧
        R n / 2 ≤ scalar n (t n) (z n) ∧
        σ n - time n (t n) ≤ L n ^ 2 / (2 * R n) ∧
        seedDistance n (t n) (z n) ≤
          D0 n + ENNReal.ofReal (L n / (4 * Real.sqrt (R n)))) ∧
      Tendsto (fun n => R n * (σ n - time n (t n))) atTop (𝓝 0) ∧
      Tendsto (fun n => scalar n (t n) (z n) / R n) atTop (𝓝 1) := by
  let Extra : ∀ n (t : T n), X n t → Prop := fun n t z =>
    R n / 2 ≤ scalar n t z ∧
    σ n - time n t ≤ L n ^ 2 / (2 * R n) ∧
    seedDistance n t z ≤ D0 n + ENNReal.ofReal (L n / (4 * Real.sqrt (R n))) ∧
    R n * (σ n - time n t) ≤ 1 / ((n : ℝ) + 1) ∧
    |scalar n t z / R n - 1| ≤ 1 / ((n : ℝ) + 1)
  have hExtra : ∀ n, ∀ ε > 0,
      ∃ (t : T n) (z : X n t), σ n - ε < time n t ∧ time n t < σ n ∧
        Bad n t z ∧ Extra n t z := by
    intro n ε hε
    have hr := hR n
    have hl := hL n
    let δ := min ε (min (σ n - a n)
      (min (L n ^ 2 / (2 * R n)) ((1 / ((n : ℝ) + 1)) / R n)))
    have hδ : 0 < δ :=
      lt_min hε (lt_min (sub_pos.mpr (ha n)) (lt_min (by positivity) (by positivity)))
    have hε' : 0 < min (1 / 2 : ℝ) (1 / ((n : ℝ) + 1)) :=
      lt_min (by norm_num) (by positivity)
    obtain ⟨t, z, ht, hs, hb, hq, hd⟩ := h n δ hδ _ hε'
    have hδε : δ ≤ ε := min_le_left _ _
    have hd1 : δ ≤ σ n - a n := (min_le_right _ _).trans (min_le_left _ _)
    have hdY : δ ≤ min (L n ^ 2 / (2 * R n)) ((1 / ((n : ℝ) + 1)) / R n) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hd2 : δ ≤ L n ^ 2 / (2 * R n) := hdY.trans (min_le_left _ _)
    have hd3 : δ ≤ (1 / ((n : ℝ) + 1)) / R n := hdY.trans (min_le_right _ _)
    have hq1 := hq.trans_le (min_le_left _ _)
    have hq2 := hq.le.trans (min_le_right _ _)
    have hhalf : (1 / 2 : ℝ) < scalar n t z / R n := by
      have := (abs_lt.mp hq1).1
      linarith
    have hh := (lt_div_iff₀ hr).mp hhalf
    have hgap : σ n - time n t < (1 / ((n : ℝ) + 1)) / R n := by linarith
    have hbudget := (lt_div_iff₀ hr).mp hgap
    have hlow : a n < time n t := by linarith
    exact ⟨t, z, by linarith, hs, hb, by linarith, by linarith, hd, by nlinarith, hq2⟩
  obtain ⟨t, z, hmain, hlim⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_seq_tendsto_mul_sub_of_left_accumulation_with_extra
      (Extra := Extra) hExtra ha hR
  have hratio_abs : ∀ n, |scalar n (t n) (z n) / R n - 1| ≤ 1 / ((n : ℝ) + 1) :=
    fun n => (hmain n).2.2.2.2.2.2.2
  refine ⟨t, z, fun n => ⟨(hmain n).1, (hmain n).2.1, (hmain n).2.2.1,
    (hmain n).2.2.2.1, (hmain n).2.2.2.2.1, (hmain n).2.2.2.2.2.1⟩, hlim, ?_⟩
  have habs := squeeze_zero (fun n => abs_nonneg _) hratio_abs
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply Metric.tendsto_nhds.mpr
  intro ε₀ hε₀
  filter_upwards [habs.eventually (eventually_lt_nhds hε₀)] with n hn
  rwa [Real.dist_eq]

namespace ObservedHistory

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)

theorem scaled_left_bad_of_stage_class {Kh : ℕ → ObservedHistory.{u}}
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0} {i : ∀ n, Fin (Kh n).eventCount} {pp : ℕ → CutoffParameters}
    (R : ∀ n, GeometricCutoffRecord (Kh n) (i n) (pp n))
    (hcapW : ∀ n (b : ((Kh n).event (i n)).RetainedBoundaryIndex) (x : Topology.Manifold.ThreeBall),
      ∃ W : SpatialCanonicalWitness ((Kh n).event (i n)).outputMetric eps C1 C2
        (((R n).static b).inclusion (((R n).static b).witness.cap x)), W.capTubeHasNeckChart eps)
    (hstab : ∀ n (p' : ((Kh n).stage (i n).castSucc).Carrier)
      (q : ((Kh n).stage (i n).succ).Carrier), ((Kh n).event (i n)).RegularCrossing p' q →
      (∃ δ : ℝ, 0 < δ ∧ ∀ v : Icc (0 : ℝ) (Kh n).horizon, (Kh n).time (i n).succ - δ < v →
        (v : ℝ) < (Kh n).time (i n).succ → ∀ z : ((Kh n).stageAt v).Carrier,
          (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z) →
      ∃ W : SpatialCanonicalWitness ((Kh n).event (i n)).outputMetric eps C1 C2 q,
        W.capTubeHasNeckChart eps)
    (y : ∀ n, ((Kh n).stageAt ((Kh n).stageTime (i n).succ)).Carrier)
    (hsel : ∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime
      ((Kh n).stageTime (i n).succ) (y n)) {Q : ℕ → ℝ} (hQ : ∀ n, 0 < Q n) :
    ∃ (v : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (z : ∀ n, ((Kh n).stageAt (v n)).Carrier),
      (∀ n, (Kh n).time (i n).castSucc < (v n : ℝ) ∧
        (v n : ℝ) < (Kh n).time (i n).succ ∧
        ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime (v n) (z n)) ∧
      Tendsto (fun n => Q n * ((Kh n).time (i n).succ - (v n : ℝ))) atTop (𝓝 0) := by
  have h (n : ℕ) : LeftBadAt (fun v : Icc (0 : ℝ) (Kh n).horizon => (v : ℝ))
      (fun v z => ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z)
      ((Kh n).time (i n).succ) := by
    intro δ hδ
    obtain ⟨v, h1, h2, z, hz⟩ :=
      (R n).stage_class_left_bad (hcapW n) (hstab n) (hsel n) δ hδ
    exact ⟨v, z, h1, h2, hz⟩
  exact scaled_left_bad_sequence h
    (fun n => (Kh n).time_strictMono (Fin.castSucc_lt_succ (i := i n))) hQ

theorem localized_bad_rerun_geometry {H : ObservedHistory.{u}}
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0} {a σ : Icc (0 : ℝ) H.horizon}
    (seed : ∀ t : Icc (0 : ℝ) H.horizon, (H.stageAt t).Carrier)
    (y : (H.stageAt σ).Carrier) {R L : ℝ} (ha : a < σ) (hR : 0 < R) (hL : 0 < L)
    (h : LeftLocalizedBadAt (fun t : Icc (0 : ℝ) H.horizon => (t : ℝ))
      (fun t z => ¬ H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime t z)
      (fun t z => metricScalarAt (H.stageMetric (H.activeStage t) t) z)
      (fun t z => riemannianEDistOf (H.stageMetric (H.activeStage t) t) (seed t) z)
      σ R L (riemannianEDistOf (H.stageMetric (H.activeStage σ) σ) (seed σ) y)) :
    ∃ (t : Icc (0 : ℝ) H.horizon) (z : (H.stageAt t).Carrier), a < t ∧ t < σ ∧
      ¬ H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime t z ∧
      R / 2 ≤ metricScalarAt (H.stageMetric (H.activeStage t) t) z ∧
      (σ : ℝ) - t ≤ L ^ 2 / (2 * R) ∧
      4 * R ≤ 8 * metricScalarAt (H.stageMetric (H.activeStage t) t) z ∧
      (σ : ℝ) - L ^ 2 / R ≤
        (t : ℝ) - (L / 2) ^ 2 / metricScalarAt (H.stageMetric (H.activeStage t) t) z ∧
      ∀ d : ℝ≥0∞,
        d ≤ riemannianEDistOf (H.stageMetric (H.activeStage t) t) (seed t) z +
          ENNReal.ofReal ((L / 2) /
            Real.sqrt (metricScalarAt (H.stageMetric (H.activeStage t) t) z)) →
        d ≤ riemannianEDistOf (H.stageMetric (H.activeStage σ) σ) (seed σ) y +
          ENNReal.ofReal (L / Real.sqrt R) := by
  obtain ⟨t, z, ht, hs, hb, hh, hwin, hd⟩ :=
    h.exists_rerun_parameters (a := (a : ℝ)) ha hR hL
  obtain ⟨hfour, hwindow, -⟩ := leftShift_params hR hh hL.le hwin
  exact ⟨t, z, ht, hs, hb, hh, hwin, hfour, hwindow,
    fun d hdist => rerun_dist_le hR hL.le hh hd hdist⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
