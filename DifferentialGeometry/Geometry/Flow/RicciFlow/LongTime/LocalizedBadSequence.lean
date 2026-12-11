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
import all Mathlib.Basic.FunLike.Basic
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

public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

theorem scaled_left_bad_of_stage_class {Kh : ℕ → ObservedHistory.{u}}
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0} {i : ∀ n, Fin (Kh n).eventCount} {pp : ℕ → Surgery.Topology.CutoffParameters}
    (R : ∀ n, Surgery.Topology.GeometricCutoffRecord (Kh n) (i n) (pp n))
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



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
