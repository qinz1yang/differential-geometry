module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BoundaryTimeControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ObservedHistoryExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PostCover
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Module.Convex
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Push
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

theorem post_cover_event (hold : E.old = E.transition.trace.retainedCore) (q : Q.Carrier) :
    (∃ (b : E.transition.trace.tubes.Boundary) (x : ThreeBall),
        E.transition.trace.presentation (E.transition.trace.capping.cap b x) = Sum.inl q) ∨
      ∃ p : P.Carrier, E.RegularCrossing p q :=
  E.cap_image_or_regularCrossing hold q

theorem retainedBoundary_of_cap {b : E.transition.trace.tubes.Boundary} {x : ThreeBall}
    {q : Q.Carrier}
    (h : E.transition.trace.presentation (E.transition.trace.capping.cap b x) = Sum.inl q) :
    E.RetainedBoundary b := by
  intro y
  let T := E.transition.trace
  have hpc : PreconnectedSpace ThreeBall :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ThreeSpace) 1).isPreconnected
  have hconn : IsPreconnected (range fun z : ThreeBall =>
      T.presentation (T.capping.cap b z)) :=
    isPreconnected_range (T.presentation.continuous.comp (T.capping.cap b).continuous)
  have hbd := T.capping.boundary_eq b ((T.capping.attaching b).symm y)
  rw [Homeomorph.apply_symm_apply] at hbd
  have hmem : T.presentation (T.capping.coreInclusion (T.tubes.coreBoundarySphere b y)) ∈
      connectedComponent (Sum.inl q : Q.Carrier ⊕ E.discarded.Carrier) := by
    have h1 : (Sum.inl q : Q.Carrier ⊕ E.discarded.Carrier) ∈
        range fun z : ThreeBall => T.presentation (T.capping.cap b z) := ⟨x, h⟩
    have h2 : T.presentation (T.capping.coreInclusion (T.tubes.coreBoundarySphere b y)) ∈
        range fun z : ThreeBall => T.presentation (T.capping.cap b z) :=
      ⟨sphereToThreeBall ((T.capping.attaching b).symm y), congrArg T.presentation hbd⟩
    exact hconn.subset_connectedComponent h1 h2
  obtain ⟨q', hq'⟩ := isClopen_range_inl.connectedComponent_subset (mem_range_self q) hmem
  exact ⟨q', hq'.symm⟩

end MetricCutCapEvent

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}

theorem postCover (R : GeometricCutoffRecord H i p) (q : (H.stage i.succ).Carrier) :
    (∃ (b : (H.event i).RetainedBoundaryIndex) (x : ThreeBall),
        q = (R.static b).inclusion ((R.static b).witness.cap x)) ∨
      ∃ p' : (H.stage i.castSucc).Carrier, (H.event i).RegularCrossing p' q := by
  rcases (H.event i).cap_image_or_regularCrossing R.old_eq_retained q with ⟨b, x, h⟩ | h
  · left
    have hb := (H.event i).retainedBoundary_of_cap h
    refine ⟨⟨b, hb⟩, x, ?_⟩
    exact Sum.inl_injective (h.symm.trans ((R.static ⟨b, hb⟩).cap_eq x))
  · exact Or.inr h

end GeometricCutoffRecord

theorem left_dichotomy (B : ℝ → Prop) (σ : ℝ) :
    (∀ δ : ℝ, 0 < δ → ∃ v : ℝ, σ - δ < v ∧ v < σ ∧ B v) ∨
      ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ, σ - δ < v → v < σ → ¬ B v := by
  by_cases h : ∀ δ : ℝ, 0 < δ → ∃ v : ℝ, σ - δ < v ∧ v < σ ∧ B v
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨δ, hδ, h⟩ := h
    exact ⟨δ, hδ, h⟩

namespace ObservedHistory

theorem left_dichotomy_good (H : ObservedHistory.{u}) {eps C1 C2 : ℝ} {Ctime : ℝ≥0}
    (σ : ℝ) :
    (∀ δ : ℝ, 0 < δ → ∃ v : Icc (0 : ℝ) H.horizon, σ - δ < v ∧ (v : ℝ) < σ ∧
      ∃ z : (H.stageAt v).Carrier, ¬ H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z) ∨
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Icc (0 : ℝ) H.horizon, σ - δ < v → (v : ℝ) < σ →
      ∀ z : (H.stageAt v).Carrier, H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z := by
  rcases left_dichotomy (fun v => ∃ hv : 0 ≤ v ∧ v ≤ H.horizon,
      ∃ z : (H.stageAt ⟨v, hv⟩).Carrier,
        ¬ H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime ⟨v, hv⟩ z) σ with h | ⟨δ, hδ, h⟩
  · refine Or.inl fun δ hδ => ?_
    obtain ⟨v, h1, h2, hv, z, hz⟩ := h δ hδ
    exact ⟨⟨v, hv⟩, h1, h2, z, hz⟩
  · refine Or.inr ⟨δ, hδ, fun v h1 h2 z => ?_⟩
    by_contra hz
    exact h v h1 h2 ⟨⟨v.2.1, v.2.2⟩, z, hz⟩

end ObservedHistory

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}

theorem spatial_of_post_cap (R : GeometricCutoffRecord H i p) {eps C1 C2 : ℝ}
    (hcapW : ∀ (b : (H.event i).RetainedBoundaryIndex) (x : ThreeBall),
      ∃ W : SpatialCanonicalWitness (H.event i).outputMetric eps C1 C2
        ((R.static b).inclusion ((R.static b).witness.cap x)), W.capTubeHasNeckChart eps)
    (b : (H.event i).RetainedBoundaryIndex) (x : ThreeBall)
    {y : (H.stageAt (H.stageTime i.succ)).Carrier}
    (hy : HEq y ((R.static b).inclusion ((R.static b).witness.cap x))) :
    ∃ W : SpatialCanonicalWitness
      (H.stageMetric (H.activeStage (H.stageTime i.succ)) (H.stageTime i.succ)) eps C1 C2 y,
        W.capTubeHasNeckChart eps := by
  have hP : H.stageAt (H.stageTime i.succ) = H.stage i.succ :=
    congrArg H.stage (H.activeStage_stageTime i.succ)
  have hg : HEq (H.stageMetric (H.activeStage (H.stageTime i.succ)) (H.stageTime i.succ))
      (H.event i).outputMetric :=
    (ObservedHistory.stageMetric_heq_of_idx H (H.activeStage_stageTime i.succ) _).trans
      (heq_of_eq ((H.stageMetric_initial i.succ).trans (H.event_output i).symm))
  exact (ObservedHistory.spatial_iff_heq hP hg hy).mpr (hcapW b x)

theorem false_of_stage_cap (R : GeometricCutoffRecord H i p) {eps C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hcapW : ∀ (b : (H.event i).RetainedBoundaryIndex) (x : ThreeBall),
      ∃ W : SpatialCanonicalWitness (H.event i).outputMetric eps C1 C2
        ((R.static b).inclusion ((R.static b).witness.cap x)), W.capTubeHasNeckChart eps)
    (b : (H.event i).RetainedBoundaryIndex) (x : ThreeBall)
    {y : (H.stageAt (H.stageTime i.succ)).Carrier}
    (hy : HEq y ((R.static b).inclusion ((R.static b).witness.cap x)))
    (hsel : ¬ H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime (H.stageTime i.succ) y) :
    False :=
  hsel ((ObservedHistory.hasSpatialCanonicalTimeControl_iff_of_boundary
    (Or.inl (H.boundary_of_stageTime i.succ))).mpr
      (R.spatial_of_post_cap hcapW b x hy))

theorem stage_class_left_bad (R : GeometricCutoffRecord H i p) {eps C1 C2 : ℝ}
    {Ctime : ℝ≥0}
    (hcapW : ∀ (b : (H.event i).RetainedBoundaryIndex) (x : ThreeBall),
      ∃ W : SpatialCanonicalWitness (H.event i).outputMetric eps C1 C2
        ((R.static b).inclusion ((R.static b).witness.cap x)), W.capTubeHasNeckChart eps)
    (hstab : ∀ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier),
      (H.event i).RegularCrossing p' q →
      (∃ δ : ℝ, 0 < δ ∧ ∀ v : Icc (0 : ℝ) H.horizon, H.time i.succ - δ < v →
        (v : ℝ) < H.time i.succ → ∀ z : (H.stageAt v).Carrier,
          H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z) →
      ∃ W : SpatialCanonicalWitness (H.event i).outputMetric eps C1 C2 q,
        W.capTubeHasNeckChart eps)
    {y : (H.stageAt (H.stageTime i.succ)).Carrier}
    (hsel : ¬ H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime (H.stageTime i.succ) y) :
    ∀ δ : ℝ, 0 < δ → ∃ v : Icc (0 : ℝ) H.horizon, H.time i.succ - δ < v ∧
      (v : ℝ) < H.time i.succ ∧
      ∃ z : (H.stageAt v).Carrier, ¬ H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z := by
  have hP : H.stageAt (H.stageTime i.succ) = H.stage i.succ :=
    congrArg H.stage (H.activeStage_stageTime i.succ)
  obtain ⟨q, hq⟩ : ∃ q : (H.stage i.succ).Carrier, HEq y q :=
    ⟨cast (congrArg OrientedThreeStage.Carrier hP) y, (cast_heq _ _).symm⟩
  have hg : HEq (H.stageMetric (H.activeStage (H.stageTime i.succ)) (H.stageTime i.succ))
      (H.event i).outputMetric :=
    (ObservedHistory.stageMetric_heq_of_idx H (H.activeStage_stageTime i.succ) _).trans
      (heq_of_eq ((H.stageMetric_initial i.succ).trans (H.event_output i).symm))
  rcases R.postCover q with ⟨b, x, hbx⟩ | ⟨p', hcross⟩
  · exact (R.false_of_stage_cap hcapW b x (hq.trans (heq_of_eq hbx)) hsel).elim
  · rcases ObservedHistory.left_dichotomy_good H (eps := eps) (C1 := C1) (C2 := C2)
        (Ctime := Ctime) (H.time i.succ) with h | h
    · exact h
    · exact (hsel ((ObservedHistory.hasSpatialCanonicalTimeControl_iff_of_boundary
        (Or.inl (H.boundary_of_stageTime i.succ))).mpr
          ((ObservedHistory.spatial_iff_heq hP hg hq).mpr (hstab p' q hcross h)))).elim

end GeometricCutoffRecord

namespace ObservedHistory

theorem leftShift_params {R R' L σ σ' : ℝ} (hR : 0 < R) (hRR' : R / 2 ≤ R') (hL : 0 ≤ L)
    (hshift : σ - σ' ≤ L ^ 2 / (2 * R)) :
    4 * R ≤ 8 * R' ∧ σ - L ^ 2 / R ≤ σ' - (L / 2) ^ 2 / R' ∧
      (L / 2) / Real.sqrt R' ≤ (3 / 4) * (L / Real.sqrt R) := by
  have hR' : 0 < R' := lt_of_lt_of_le (by positivity) hRR'
  have h1 : 4 * R ≤ 8 * R' := by linarith
  have h2 : (L / 2) ^ 2 / R' ≤ L ^ 2 / (2 * R) := by
    rw [div_le_div_iff₀ hR' (by positivity)]
    nlinarith [sq_nonneg L]
  have h3 : L ^ 2 / R = L ^ 2 / (2 * R) + L ^ 2 / (2 * R) := by
    field_simp
    ring
  have ha : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hb : 0 < Real.sqrt R' := Real.sqrt_pos.mpr hR'
  have hb' : (2 / 3) * Real.sqrt R ≤ Real.sqrt R' := by
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt hb.le (two_ne_zero)
    rw [Real.sq_sqrt hR'.le, mul_pow, Real.sq_sqrt hR.le] at this
    nlinarith
  have h4 : (2 / 3 : ℝ) ≤ Real.sqrt R' / Real.sqrt R := (le_div_iff₀ ha).mpr hb'
  refine ⟨h1, by linarith, ?_⟩
  rw [div_le_iff₀ hb]
  have : (3 / 4) * (L / Real.sqrt R) * Real.sqrt R' =
      (3 / 4) * L * (Real.sqrt R' / Real.sqrt R) := by
    field_simp
  rw [this]
  nlinarith

theorem eventually_half_le {R R' : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (h : Tendsto (fun n => R' n / R n) atTop (𝓝 1)) : ∀ᶠ n in atTop, R n / 2 ≤ R' n := by
  filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
  have := (lt_div_iff₀ (hR n)).1 hn
  linarith

theorem rerun_dist_le {R R' L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (hRR' : R / 2 ≤ R')
    {D0 D1 d : ℝ≥0∞} (hcen : D1 ≤ D0 + ENNReal.ofReal (L / (4 * Real.sqrt R)))
    (hd : d ≤ D1 + ENNReal.ofReal ((L / 2) / Real.sqrt R')) :
    d ≤ D0 + ENNReal.ofReal (L / Real.sqrt R) := by
  obtain ⟨-, -, h3⟩ := leftShift_params (σ := 0) (σ' := 0) hR hRR' hL
    (by simp only [sub_self]; positivity)
  have ha : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  refine hd.trans ((add_le_add hcen le_rfl).trans ?_)
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have : L / (4 * Real.sqrt R) = (1 / 4) * (L / Real.sqrt R) := by field_simp
  rw [this]
  linarith

theorem leftShift_rerun {H : ObservedHistory.{u}} {eps C1 C2 : ℝ} {Ctime : ℝ≥0}
    {T aSeed σ σ' : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ T) (hsT : σ ≤ T) (has : aSeed ≤ σ)
    (hσσ : σ' ≤ σ) (has' : aSeed ≤ σ') {pT : (H.stageAt T).Carrier}
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) pT)
    (y : (H.stageAt σ).Carrier) (y' : (H.stageAt σ').Carrier) {R R' L : ℝ}
    (hR : 0 < R) (hRR' : R / 2 ≤ R') (hL : 0 ≤ L)
    (hshift : (σ : ℝ) - σ' ≤ L ^ 2 / (2 * R))
    (hcen : riemannianEDistOf (H.stageMetric (H.activeStage σ') σ')
        (seedTrace.point (H.activeStage σ') (H.activeStage_mono has')
          (H.activeStage_mono (hσσ.trans hsT))) y' ≤
      riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
        (seedTrace.point (H.activeStage σ) (H.activeStage_mono has) (H.activeStage_mono hsT)) y +
        ENNReal.ofReal (L / (4 * Real.sqrt R)))
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        4 * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ'),
      (σ' : ℝ) - (L / 2) ^ 2 / R' ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans (hσσ.trans hsT)))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ') σ')
              (seedTrace.point (H.activeStage σ') (H.activeStage_mono has')
                (H.activeStage_mono (hσσ.trans hsT))) y' +
            ENNReal.ofReal ((L / 2) / Real.sqrt R') →
        8 * R' ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z := by
  intro v hav hvs hwin z hd hq
  obtain ⟨h4, hw, -⟩ := leftShift_params (σ := (σ : ℝ)) (σ' := (σ' : ℝ)) hR hRR' hL hshift
  exact hgood v hav (hvs.trans hσσ) (hw.trans hwin) z
    (rerun_dist_le hR hL hRR' hcen hd) (h4.trans hq)

theorem left_bad_sequence_of_stage_class {Kh : ℕ → ObservedHistory.{u}}
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0} {i : ∀ n, Fin (Kh n).eventCount} {pp : ℕ → CutoffParameters}
    (R : ∀ n, GeometricCutoffRecord (Kh n) (i n) (pp n))
    (hcapW : ∀ n (b : ((Kh n).event (i n)).RetainedBoundaryIndex) (x : ThreeBall),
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
      ((Kh n).stageTime (i n).succ) (y n)) :
    ∃ (v : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (z : ∀ n, ((Kh n).stageAt (v n)).Carrier),
      (∀ n, (Kh n).time (i n).castSucc < (v n : ℝ) ∧ (v n : ℝ) < (Kh n).time (i n).succ ∧
        (Kh n).time (i n).succ - (v n : ℝ) < 1 / ((n : ℝ) + 1)) ∧
      ∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime (v n) (z n) := by
  have key : ∀ n, ∃ (v : Icc (0 : ℝ) (Kh n).horizon) (z : ((Kh n).stageAt v).Carrier),
      ((Kh n).time (i n).castSucc < (v : ℝ) ∧ (v : ℝ) < (Kh n).time (i n).succ ∧
        (Kh n).time (i n).succ - (v : ℝ) < 1 / ((n : ℝ) + 1)) ∧
      ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z := by
    intro n
    have hlt : (Kh n).time (i n).castSucc < (Kh n).time (i n).succ :=
      (Kh n).time_strictMono (Fin.castSucc_lt_succ (i := i n))
    have hδ : 0 < min (1 / ((n : ℝ) + 1)) ((Kh n).time (i n).succ - (Kh n).time (i n).castSucc) :=
      lt_min (by positivity) (sub_pos.mpr hlt)
    obtain ⟨v, h1, h2, z, hz⟩ := (R n).stage_class_left_bad (hcapW n) (hstab n)
      (hsel n) _ hδ
    have hm1 := min_le_left (1 / ((n : ℝ) + 1))
      ((Kh n).time (i n).succ - (Kh n).time (i n).castSucc)
    have hm2 := min_le_right (1 / ((n : ℝ) + 1))
      ((Kh n).time (i n).succ - (Kh n).time (i n).castSucc)
    exact ⟨v, z, ⟨by linarith, h2, by linarith⟩, hz⟩
  choose v z hvz hbad using key
  exact ⟨v, z, hvz, hbad⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
