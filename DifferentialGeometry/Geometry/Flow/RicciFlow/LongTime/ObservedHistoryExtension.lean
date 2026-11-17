module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Neck (SpatialCanonicalWitness)

namespace ObservedHistory

section Congr

theorem scalar_congr_heq {P Q : OrientedThreeStage.{u}} (hPQ : P = Q) {g : P.Metric}
    {g' : Q.Metric} (hg : HEq g g') {x : P.Carrier} {x' : Q.Carrier} (hx : HEq x x') :
    metricScalarAt g x = metricScalarAt g' x' := by
  subst hPQ
  cases eq_of_heq hg
  cases eq_of_heq hx
  rfl

theorem spatial_iff_heq {P Q : OrientedThreeStage.{u}} (hPQ : P = Q) {g : P.Metric}
    {g' : Q.Metric} (hg : HEq g g') {x : P.Carrier} {x' : Q.Carrier} (hx : HEq x x')
    {eps C1 C2 : ℝ} :
    (∃ W : SpatialCanonicalWitness g eps C1 C2 x, W.capTubeHasNeckChart eps) ↔
      ∃ W : SpatialCanonicalWitness g' eps C1 C2 x', W.capTubeHasNeckChart eps := by
  subst hPQ
  cases eq_of_heq hg
  cases eq_of_heq hx
  exact Iff.rfl

end Congr

section Ident

variable {K K' : ObservedHistory.{u}} {a : Icc (0 : ℝ) K'.horizon}

theorem mem_stageDomain_of_le (H : ObservedHistory.{u}) (k : Fin (H.eventCount + 1))
    {τ v : ℝ} (hv : v ∈ H.stageDomain k) (h1 : H.time k ≤ τ) (h2 : τ ≤ v) :
    τ ∈ H.stageDomain k := by
  cases k using Fin.lastCases with
  | last =>
    simp only [stageDomain, Fin.lastCases_last, Set.mem_Icc] at hv ⊢
    exact ⟨h1, h2.trans hv.2⟩
  | cast i =>
    simp only [stageDomain, Fin.lastCases_castSucc, Set.mem_Ico] at hv ⊢
    exact ⟨h1, h2.trans_lt hv.2⟩

theorem stageMetric_heq_of_idx (H : ObservedHistory.{u}) {i i' : Fin (H.eventCount + 1)}
    (h : i = i') (τ : ℝ) : HEq (H.stageMetric i τ) (H.stageMetric i' τ) := by
  subst h
  rfl

theorem scalar_eq_of_heq (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    {σ : Icc (0 : ℝ) H.horizon} (hσ : (σ : ℝ) = H.time i.succ) {y : (H.stageAt σ).Carrier}
    {q : (H.stage i.succ).Carrier} (hq : HEq y q) :
    metricScalarAt (H.stageMetric (H.activeStage σ) σ) y =
      metricScalarAt (H.event i).outputMetric q := by
  obtain rfl : σ = H.stageTime i.succ := Subtype.ext hσ
  have hP : H.stageAt (H.stageTime i.succ) = H.stage i.succ :=
    congrArg H.stage (H.activeStage_stageTime i.succ)
  have hg : HEq (H.stageMetric (H.activeStage (H.stageTime i.succ)) (H.stageTime i.succ))
      (H.event i).outputMetric :=
    (ObservedHistory.stageMetric_heq_of_idx H (H.activeStage_stageTime i.succ) _).trans
      (heq_of_eq ((H.stageMetric_initial i.succ).trans (H.event_output i).symm))
  exact ObservedHistory.scalar_congr_heq hP hg hq

theorem ext_activeStage_val (R : (K'.restrict a).SamePresentation K)
    (v : Icc (0 : ℝ) K.horizon) (v' : Icc (0 : ℝ) K'.horizon) (hvv : (v' : ℝ) = v) :
    (K'.activeStage v').val = (K.activeStage v).val := by
  let t : Icc (0 : ℝ) (K'.restrict a).horizon := ⟨v, v.2.1, v.2.2.trans R.horizon_eq.symm.le⟩
  have h1 := congrArg Fin.val (activeStage_restrict_eq_castLE (a := a) t v' hvv.symm)
  have h2 := congrArg Fin.val (activeStage_restrict_eq R v t rfl)
  exact h1.symm.trans h2

theorem ext_lt_horizon (R : (K'.restrict a).SamePresentation K) (hext : (a : ℝ) < K'.horizon)
    (v : Icc (0 : ℝ) K.horizon) (v' : Icc (0 : ℝ) K'.horizon) (hvv : (v' : ℝ) = v) :
    (v' : ℝ) < K'.horizon := by
  rw [hvv]
  exact v.2.2.trans_lt (R.horizon_eq.symm.le.trans_lt hext)

theorem ext_good_ext_of_good_lt (R : (K'.restrict a).SamePresentation K)
    (v : Icc (0 : ℝ) K.horizon) (v' : Icc (0 : ℝ) K'.horizon) (hvv : (v' : ℝ) = v)
    (hlt : (v : ℝ) < K.horizon)
    {z : (K.stageAt v).Carrier} {z' : (K'.stageAt v').Carrier} (hz : HEq z z')
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0}
    (h : K.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z) :
    K'.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v' z' :=
  (hasSpatialCanonicalTimeControl_restrict_iff R hvv hz hlt).mp h

theorem ext_not_good_of_not_spatial (R : (K'.restrict a).SamePresentation K)
    (v : Icc (0 : ℝ) K.horizon) (v' : Icc (0 : ℝ) K'.horizon) (hvv : (v' : ℝ) = v)
    {z : (K.stageAt v).Carrier} {z' : (K'.stageAt v').Carrier} (hz : HEq z z')
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hbad : ¬ ∃ W : SpatialCanonicalWitness (K.stageMetric (K.activeStage v) v) eps C1 C2 z,
        W.capTubeHasNeckChart eps) :
    ¬ K'.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v' z' :=
  fun h => hbad (hasSpatialCanonicalTimeControl_of_samePresentation_restrict R hvv hz h).1

theorem ext_exists_point (R : (K'.restrict a).SamePresentation K)
    (v : Icc (0 : ℝ) K.horizon) (v' : Icc (0 : ℝ) K'.horizon) (hvv : (v' : ℝ) = v)
    (z : (K.stageAt v).Carrier) : ∃ z' : (K'.stageAt v').Carrier, HEq z z' :=
  ⟨cast (congrArg OrientedThreeStage.Carrier (stageAt_restrict_eq R v v' hvv)) z,
    (cast_heq _ _).symm⟩

theorem ext_not_good_ext_of_not_good (R : (K'.restrict a).SamePresentation K)
    (v : Icc (0 : ℝ) K.horizon) (v' : Icc (0 : ℝ) K'.horizon) (hvv : (v' : ℝ) = v)
    {z : (K.stageAt v).Carrier} {z' : (K'.stageAt v').Carrier} (hz : HEq z z')
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hbad : ¬ K.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z) :
    ¬ K'.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v' z' :=
  fun h => hbad (hasSpatialCanonicalTimeControl_of_samePresentation_restrict R hvv hz h)

theorem ext_good_of_good_interior (R : (K'.restrict a).SamePresentation K)
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hint : ∀ (v' : Icc (0 : ℝ) K'.horizon), (v' : ℝ) ≤ K.horizon → ∀ z' : (K'.stageAt v').Carrier,
      K'.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v' z')
    (v : Icc (0 : ℝ) K.horizon) (z : (K.stageAt v).Carrier) :
    K.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z := by
  let v' : Icc (0 : ℝ) K'.horizon := ⟨v, v.2.1, v.2.2.trans (horizon_le_of_samePresentation_restrict R)⟩
  obtain ⟨z', hz⟩ := ext_exists_point R v v' rfl z
  exact hasSpatialCanonicalTimeControl_of_samePresentation_restrict R rfl hz (hint v' v.2.2 z')

end Ident

section Tower

variable {P : OrientedThreeStage.{u}} {g : P.Metric} (T : RetainedCoreObservationTower P g)

theorem tower_ext_lt_horizon (n : ℕ) :
    (n : ℝ) < (T.history (n + 1)).toHistory.horizon := by
  change (n : ℝ) < (T.history (n + 1)).horizon
  rw [T.horizon_eq]
  push_cast
  linarith

theorem tower_good_of_good_succ (n : ℕ) {eps C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hint : ∀ (v' : Icc (0 : ℝ) (T.history (n + 1)).toHistory.horizon), (v' : ℝ) ≤ n →
      ∀ z' : ((T.history (n + 1)).toHistory.stageAt v').Carrier,
      (T.history (n + 1)).toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v' z')
    (v : Icc (0 : ℝ) (T.history n).toHistory.horizon)
    (z : ((T.history n).toHistory.stageAt v).Carrier) :
    (T.history n).toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z := by
  have hbase : (T.history n).toHistory.horizon ≤ (n : ℝ) := by
    simpa only [RetainedCoreHistory.toHistory] using (T.horizon_eq n).le
  have hvle : (v : ℝ) ≤ (T.history (n + 1)).toHistory.horizon :=
    v.2.2.trans (hbase.trans (tower_ext_lt_horizon T n).le)
  let v' : Icc (0 : ℝ) (T.history (n + 1)).toHistory.horizon := ⟨v, v.2.1, hvle⟩
  obtain ⟨z', hz⟩ := ext_exists_point (T.successor n) v v' rfl z
  exact hasSpatialCanonicalTimeControl_of_samePresentation_restrict (T.successor n) rfl hz
    (hint v' (by simpa only [RetainedCoreHistory.toHistory, T.horizon_eq] using v.2.2) z')

end Tower

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
