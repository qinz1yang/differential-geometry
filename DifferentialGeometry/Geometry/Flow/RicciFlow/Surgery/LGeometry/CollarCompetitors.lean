module

public import Mathlib.Algebra.BigOperators.Fin
public import DifferentialGeometry.Analysis.Calculus.Manifold.CurveGluing
public import DifferentialGeometry.Analysis.Combinatorics.FiniteChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.AbsoluteContinuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.WithTop
public import DifferentialGeometry.Analysis.Parabolic.PhysicalClock
public import DifferentialGeometry.Analysis.Integration.Integral.DominatedConvergenceQuadraticWeight
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic

public section

section CollarCompetitorsSource

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Set Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators Interval

universe u

theorem exists_three_piece_stage_curve
    (H : ObservedHistory.{u}) (j : Fin (H.eventCount + 1)) (T : ℝ)
    (alpha beta gamma : ℝ → (H.stage j).Carrier) {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ha : Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel alpha a b)
    (hb : Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel beta b c)
    (hc : Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel gamma c d)
    (hia : IntervalIntegrable (H.stageRegularizedLagrangian j T alpha) volume a b)
    (hib : IntervalIntegrable (H.stageRegularizedLagrangian j T beta) volume b c)
    (hic : IntervalIntegrable (H.stageRegularizedLagrangian j T gamma) volume c d)
    (habc : alpha b = beta b) (hbcd : beta c = gamma c) :
    ∃ delta : ℝ → (H.stage j).Carrier,
      Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel delta a d ∧
      IntervalIntegrable (H.stageRegularizedLagrangian j T delta) volume a d ∧
      EqOn delta alpha (Icc a b) ∧ EqOn delta beta (Icc b c) ∧
      EqOn delta gamma (Icc c d) ∧
      H.stageRegularizedAction j T delta a d =
        H.stageRegularizedAction j T alpha a b +
        H.stageRegularizedAction j T beta b c + H.stageRegularizedAction j T gamma c d := by
  classical
  let L : ℝ → (ℝ → (H.stage j).Carrier) → ℝ :=
    fun t gamma => H.stageRegularizedLagrangian j T gamma t
  have hL : ∀ t, ∀ f g : ℝ → (H.stage j).Carrier, f =ᶠ[𝓝 t] g → L t f = L t g := by
    intro t f g hfg
    have hder := hfg.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    have hval := hfg.self_of_nhds
    unfold L stageRegularizedLagrangian DifferentialGeometry.Geometry.Metric.Defs.lVelocity
    rw [hder, hval]
    rfl
  let a4 : Fin 4 → ℝ := ![a, b, c, d]
  let γs : Fin 3 → ℝ → (H.stage j).Carrier := ![alpha, beta, gamma]
  have ha4 : Monotone a4 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a4] <;> linarith
  have hγ : ∀ i : Fin 3,
      Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (γs i) (a4 i.castSucc) (a4 i.succ) := by
    intro i
    fin_cases i <;> simp [a4, γs, ha, hb, hc]
  have hjoin : ∀ i j : Fin 3, j.val = i.val + 1 →
      γs i (a4 i.succ) = γs j (a4 j.castSucc) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a4, γs]
  have hint : ∀ i : Fin 3,
      IntervalIntegrable (fun t => L t (γs i)) volume (a4 i.castSucc) (a4 i.succ) := by
    intro i
    fin_cases i
    · simpa [L, a4, γs] using hia
    · simpa [L, a4, γs] using hib
    · simpa [L, a4, γs] using hic
  obtain ⟨delta, hAC, hInt, hEq, hSum⟩ :=
    Manifold.exists_absolutelyContinuousOnInterval_piecewise_of_monotone
      (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage j).Carrier) (a := a4) ha4 L hL (alpha a) γs hγ hjoin hint
  refine ⟨delta, hAC, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [L, a4] using hInt
  · simpa [a4, γs] using hEq 0
  · simpa [a4, γs] using hEq 1
  · simpa [a4, γs] using hEq 2
  · simpa [L, a4, γs, stageRegularizedAction, Fin.sum_univ_three] using hSum

theorem sum_stage_parts_eq_endpoints_add_events
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (L M R : H.StageInterval first last → ℝ) :
    (∑ j : H.StageInterval first last, (L j + M j + R j)) =
      L ⟨last, hle, le_rfl⟩ + (∑ j, M j) +
      (∑ i : {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ last},
        (R ⟨i.val.succ, i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩ +
          L ⟨i.val.castSucc, i.property.1, i.val.castSucc_le_succ.trans i.property.2⟩)) +
      R ⟨first, le_rfl, hle⟩ := by
  classical
  let N := last.val - first.val
  have hN : N = last.val - first.val := rfl
  let toFin (j : H.StageInterval first last) : Fin (N + 1) :=
    ⟨j.val.val - first.val, by
      have hj : j.val.val ≤ last.val := j.property.2
      omega⟩
  let ofFin (k : Fin (N + 1)) : H.StageInterval first last := by
    have hle : first.val + k.val ≤ last.val := by
      have hk := k.isLt
      omega
    have hlt : first.val + k.val < H.eventCount + 1 := by
      have hk := k.isLt
      have hl := last.isLt
      omega
    refine ⟨⟨first.val + k.val, hlt⟩, ?_⟩
    constructor
    · exact Fin.le_iff_val_le_val.mpr (Nat.le_add_right _ _)
    · exact Fin.le_iff_val_le_val.mpr hle
  have hof_to (j : H.StageInterval first last) : ofFin (toFin j) = j := by
    apply Subtype.ext
    apply Fin.ext
    change first.val + (j.val.val - first.val) = j.val.val
    omega
  have hto_of (k : Fin (N + 1)) : toFin (ofFin k) = k := by
    apply Fin.ext
    change first.val + k.val - first.val = k.val
    omega
  let e : H.StageInterval first last ≃ Fin (N + 1) :=
    { toFun := toFin
      invFun := ofFin
      left_inv := hof_to
      right_inv := hto_of }
  let E := {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ last}
  let toFinE (i : E) : Fin N :=
    ⟨i.val.val - first.val, by
      have hi1 : first.val ≤ i.val.val := i.property.1
      have hi2 : i.val.val + 1 ≤ last.val := i.property.2
      omega⟩
  let ofFinE (k : Fin N) : E := by
    have hle : first.val + k.val ≤ last.val := by
      have hk := k.isLt
      omega
    have hlt : first.val + k.val < H.eventCount := by
      have hk := k.isLt
      have hl := last.isLt
      omega
    have hltLast : first.val + k.val < last.val := by
      have hk := k.isLt
      omega
    refine ⟨⟨first.val + k.val, hlt⟩, ?_⟩
    constructor
    · exact Fin.le_iff_val_le_val.mpr
        (by simpa only [Fin.val_castSucc] using Nat.le_add_right first.val k.val)
    · exact Fin.le_iff_val_le_val.mpr
        (by simpa only [Fin.val_succ] using Nat.succ_le_of_lt hltLast)
  have hof_toE (i : E) : ofFinE (toFinE i) = i := by
    apply Subtype.ext
    apply Fin.ext
    change first.val + (i.val.val - first.val) = i.val.val
    have hi1 : first.val ≤ i.val.val := i.property.1
    omega
  have hto_ofE (k : Fin N) : toFinE (ofFinE k) = k := by
    apply Fin.ext
    change first.val + k.val - first.val = k.val
    omega
  let eE : E ≃ Fin N :=
    { toFun := toFinE
      invFun := ofFinE
      left_inv := hof_toE
      right_inv := hto_ofE }
  let L' : Fin (N + 1) → ℝ := fun k => L (ofFin k)
  let M' : Fin (N + 1) → ℝ := fun k => M (ofFin k)
  let R' : Fin (N + 1) → ℝ := fun k => R (ofFin k)
  have hmain := FiniteChain.sum_fin_add_add_eq_endpoints_add_adjacent L' M' R'
  have hsum : (∑ j : H.StageInterval first last, (L j + M j + R j)) =
      ∑ k : Fin (N + 1), (L' k + M' k + R' k) := by
    exact Fintype.sum_equiv e (fun j => L j + M j + R j)
      (fun k => L' k + M' k + R' k) (fun j => by
        change L j + M j + R j =
          L (ofFin (toFin j)) + M (ofFin (toFin j)) + R (ofFin (toFin j))
        rw [hof_to j])
  have hM : (∑ j : H.StageInterval first last, M j) = ∑ k : Fin (N + 1), M' k := by
    exact Fintype.sum_equiv e M M' (fun j => by
      change M j = M (ofFin (toFin j))
      rw [hof_to j])
  have hAdj : (∑ i : E,
      (R ⟨i.val.succ, i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩ +
        L ⟨i.val.castSucc, i.property.1, i.val.castSucc_le_succ.trans i.property.2⟩)) =
      ∑ k : Fin N, (R' k.succ + L' k.castSucc) := by
    exact Fintype.sum_equiv eE
      (fun i : E =>
        R ⟨i.val.succ, i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩ +
          L ⟨i.val.castSucc, i.property.1, i.val.castSucc_le_succ.trans i.property.2⟩)
      (fun k : Fin N => R' k.succ + L' k.castSucc) (fun i => by
        change R ⟨i.val.succ, i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩ +
            L ⟨i.val.castSucc, i.property.1, i.val.castSucc_le_succ.trans i.property.2⟩ =
          R' (toFinE i).succ + L' (toFinE i).castSucc
        simp only [R', L', ofFin, toFinE]
        congr 2
        · apply Subtype.ext
          apply Fin.ext
          simp only [Fin.val_succ]
          have hi1 : first.val ≤ i.val.val := i.property.1
          omega
        · apply Subtype.ext
          apply Fin.ext
          simp only [Fin.val_castSucc]
          have hi1 : first.val ≤ i.val.val := i.property.1
          omega)
  rw [hsum, hmain]
  have hLlast : L' (Fin.last N) = L ⟨last, hle, le_rfl⟩ := by
    simp only [L']
    congr 1
    apply Subtype.ext
    apply Fin.ext
    change first.val + N = last.val
    omega
  have hRfirst : R' 0 = R ⟨first, le_rfl, hle⟩ := by
    simp only [R']
    congr 1
  rw [hLlast, hRfirst, ← hM, ← hAdj]
theorem exists_stage_family_of_collar_pieces
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T v : ℝ} (hv : 0 ≤ v)
    (hupper : T ∈ Icc (H.time last) (H.stageEndTime last))
    (hpast : T - v ^ 2 ∈ H.stageDomain first) :
    let J := H.StageInterval first last;
    let E := {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ last};
    let jo (i : E) : J := ⟨i.val.castSucc, i.property.1,
      i.val.castSucc_le_succ.trans i.property.2⟩;
    let jn (i : E) : J := ⟨i.val.succ,
      i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩;
    ∀ (lo hi : J → ℝ) (left middle right : (j : J) → ℝ → (H.stage j.val).Carrier),
      (∀ j, H.regularizedStageStart T 0 j.val ≤ lo j ∧ lo j ≤ hi j ∧
        hi j ≤ H.regularizedStageEnd T v j.val) →
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (left j)
        (H.regularizedStageStart T 0 j.val) (lo j)) →
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (middle j) (lo j) (hi j)) →
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (right j)
        (hi j) (H.regularizedStageEnd T v j.val)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (left j)) volume
        (H.regularizedStageStart T 0 j.val) (lo j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (middle j)) volume
        (lo j) (hi j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (right j)) volume
        (hi j) (H.regularizedStageEnd T v j.val)) →
      (∀ j, left j (lo j) = middle j (lo j)) →
      (∀ j, middle j (hi j) = right j (hi j)) →
    ∀ (W : (i : E) → TopologicalSpace.Opens (H.event i.val).incoming.terminalRegularOpen)
      (F : (i : E) → PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.event i.val).incoming.terminalRegularOpen (H.stage i.val.succ).Carrier ∞)
      (S : (i : E) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W i))
      (eta : (i : E) → ℝ → W i),
      (∀ i z, (H.event i.val).RegularCrossing (z : W i).val.val (F i z.val)) →
      (∀ i, left (jo i) (Real.sqrt (T - H.time i.val.succ)) =
        (eta i (Real.sqrt (T - H.time i.val.succ))).val.val) →
      (∀ i, right (jn i) (Real.sqrt (T - H.time i.val.succ)) =
        F i (eta i (Real.sqrt (T - H.time i.val.succ))).val) →
      (∀ i, lRegularizedAction (S i) T (eta i) (hi (jn i)) (lo (jo i)) =
        H.stageRegularizedAction i.val.succ T (right (jn i)) (hi (jn i))
          (Real.sqrt (T - H.time i.val.succ)) +
        H.stageRegularizedAction i.val.castSucc T (left (jo i))
          (Real.sqrt (T - H.time i.val.succ)) (lo (jo i))) →
    ∃ delta : (j : J) → ℝ → (H.stage j.val).Carrier,
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (delta j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (delta j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) ∧
      (∀ j, EqOn (delta j) (left j) (Icc (H.regularizedStageStart T 0 j.val) (lo j)) ∧
        EqOn (delta j) (middle j) (Icc (lo j) (hi j)) ∧
        EqOn (delta j) (right j) (Icc (hi j) (H.regularizedStageEnd T v j.val))) ∧
      EqOn (delta ⟨last, hle, le_rfl⟩) (left ⟨last, hle, le_rfl⟩)
        (Icc 0 (lo ⟨last, hle, le_rfl⟩)) ∧
      delta ⟨last, hle, le_rfl⟩ 0 = left ⟨last, hle, le_rfl⟩ 0 ∧
      delta ⟨first, le_rfl, hle⟩ v = right ⟨first, le_rfl, hle⟩ v ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = delta ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
            (Real.sqrt (T - H.time i.succ)) ∧
          (H.event i).oldOutput z =
            delta ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
              (Real.sqrt (T - H.time i.succ))) ∧
      (∑ j : J, H.stageRegularizedAction j.val T (delta j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) =
        H.stageRegularizedAction last T (left ⟨last, hle, le_rfl⟩)
          0 (lo ⟨last, hle, le_rfl⟩) +
        (∑ j : J, H.stageRegularizedAction j.val T (middle j) (lo j) (hi j)) +
        (∑ i : E, lRegularizedAction (S i) T (eta i) (hi (jn i)) (lo (jo i))) +
        H.stageRegularizedAction first T (right ⟨first, le_rfl, hle⟩)
          (hi ⟨first, le_rfl, hle⟩) v := by
  classical
  intro J E jo jn lo hi left middle right hbounds hleftAC hmidAC hrightAC
    hleftInt hmidInt hrightInt hmatchL hmatchR W F S eta hcross hnodeL hnodeR hseam
  have hpieces (j : J) := H.exists_three_piece_stage_curve j.val T
    (left j) (middle j) (right j) (hbounds j).1 (hbounds j).2.1 (hbounds j).2.2
    (hleftAC j) (hmidAC j) (hrightAC j) (hleftInt j) (hmidInt j) (hrightInt j)
    (hmatchL j) (hmatchR j)
  choose delta hAC hint hleft hmid hright haction using hpieces
  have hupper0 : T - (0 : ℝ) ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    simpa only [zero_pow two_ne_zero, sub_zero] using hupper
  have hstart : H.regularizedStageStart T 0 last = 0 :=
    H.regularizedStageStart_eq_of_mem_Icc (show (0 : ℝ) ≤ 0 from le_rfl) hupper0
  have hend : H.regularizedStageEnd T v first = v :=
    H.regularizedStageEnd_eq_of_mem_stageDomain hv hpast
  have ho (i : E) : H.regularizedStageStart T 0 i.val.castSucc =
      Real.sqrt (T - H.time i.val.succ) :=
    H.regularizedStageStart_castSucc_eq_event_clock hupper0 i.val i.property.2
  have hn (i : E) : H.regularizedStageEnd T v i.val.succ =
      Real.sqrt (T - H.time i.val.succ) :=
    H.regularizedStageEnd_succ_eq_event_clock hpast i.val i.property.1
  have hprefix : EqOn (delta ⟨last, hle, le_rfl⟩) (left ⟨last, hle, le_rfl⟩)
      (Icc 0 (lo ⟨last, hle, le_rfl⟩)) := by
    simpa only [hstart] using hleft ⟨last, hle, le_rfl⟩
  refine ⟨delta, hAC, hint, fun j => ⟨hleft j, hmid j, hright j⟩, hprefix,
    hprefix ⟨le_rfl, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [hstart] using (hbounds ⟨last, hle, le_rfl⟩).1
  · apply hright ⟨first, le_rfl, hle⟩
    constructor
    · simpa only [hend] using (hbounds ⟨first, le_rfl, hle⟩).2.2
    · exact hend.ge
  · intro i hf hl
    let k : E := ⟨i, hf, hl⟩
    have hoEq : delta (jo k) (Real.sqrt (T - H.time i.succ)) =
        (eta k (Real.sqrt (T - H.time i.succ))).val.val := by
      rw [← hnodeL k]
      apply hleft (jo k)
      constructor
      · exact (ho k).le
      · simpa only [jo, ho k] using (hbounds (jo k)).1
    have hnEq : delta (jn k) (Real.sqrt (T - H.time i.succ)) =
        F k (eta k (Real.sqrt (T - H.time i.succ))).val := by
      rw [← hnodeR k]
      apply hright (jn k)
      constructor
      · simpa only [jn, hn k] using (hbounds (jn k)).2.2
      · exact (hn k).ge
    obtain ⟨z, _, hzOld, hzNew⟩ := hcross k (eta k (Real.sqrt (T - H.time i.succ)))
    exact ⟨z, hzOld.trans hoEq.symm, hzNew.trans hnEq.symm⟩
  · calc
      _ = ∑ j : J, (H.stageRegularizedAction j.val T (left j)
          (H.regularizedStageStart T 0 j.val) (lo j) +
          H.stageRegularizedAction j.val T (middle j) (lo j) (hi j) +
          H.stageRegularizedAction j.val T (right j)
            (hi j) (H.regularizedStageEnd T v j.val)) :=
        Finset.sum_congr rfl (fun j _ => haction j)
      _ = _ := by
        rw [H.sum_stage_parts_eq_endpoints_add_events first last hle]
        simp only [hstart, hend]
        congr 2
        apply Finset.sum_congr rfl
        intro i _
        change H.stageRegularizedAction i.val.succ T (right (jn i))
          (hi (jn i)) (H.regularizedStageEnd T v i.val.succ) +
          H.stageRegularizedAction i.val.castSucc T (left (jo i))
            (H.regularizedStageStart T 0 i.val.castSucc) (lo (jo i)) = _
        rw [ho, hn]
        exact (hseam i).symm

theorem extend_stage_family_by_zero_pole_stage
    (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1)) (i : Fin H.eventCount)
    (hf : first ≤ i.castSucc) (v : ℝ)
    (gamma : (j : H.StageInterval first i.succ) → ℝ → (H.stage j.val).Carrier)
    (delta : (j : H.StageInterval first i.castSucc) → ℝ → (H.stage j.val).Carrier)
    (hAC : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (delta j)
      (H.regularizedStageStart (H.time i.succ) 0 j.val)
      (H.regularizedStageEnd (H.time i.succ) v j.val))
    (hint : ∀ j, IntervalIntegrable
      (H.stageRegularizedLagrangian j.val (H.time i.succ) (delta j)) volume
      (H.regularizedStageStart (H.time i.succ) 0 j.val)
      (H.regularizedStageEnd (H.time i.succ) v j.val))
    (hnodes : ∀ (k : Fin H.eventCount) (hkf : first ≤ k.castSucc) (hkl : k.succ ≤ i.castSucc),
      ∃ z : (H.event k).old,
        z.val.val = delta ⟨k.castSucc, hkf, k.castSucc_le_succ.trans hkl⟩
          (Real.sqrt (H.time i.succ - H.time k.succ)) ∧
        (H.event k).oldOutput z = delta ⟨k.succ, hkf.trans k.castSucc_le_succ, hkl⟩
          (Real.sqrt (H.time i.succ - H.time k.succ)))
    (hstart : delta ⟨i.castSucc, hf, le_rfl⟩ 0 =
      gamma ⟨i.castSucc, hf, i.castSucc_le_succ⟩ 0)
    (hpole : ∃ z : (H.event i).old,
      z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ⟩ 0 ∧
      (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ 0) :
    ∃ beta : (j : H.StageInterval first i.succ) → ℝ → (H.stage j.val).Carrier,
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (beta j)
        (H.regularizedStageStart (H.time i.succ) 0 j.val)
        (H.regularizedStageEnd (H.time i.succ) v j.val)) ∧
      (∀ j, IntervalIntegrable
        (H.stageRegularizedLagrangian j.val (H.time i.succ) (beta j)) volume
        (H.regularizedStageStart (H.time i.succ) 0 j.val)
        (H.regularizedStageEnd (H.time i.succ) v j.val)) ∧
      (∀ j : H.StageInterval first i.castSucc,
        beta ⟨j.val, j.property.1, j.property.2.trans i.castSucc_le_succ⟩ = delta j) ∧
      beta ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ =
        gamma ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ ∧
      (∀ (k : Fin H.eventCount) (hkf : first ≤ k.castSucc) (hkl : k.succ ≤ i.succ),
        ∃ z : (H.event k).old,
          z.val.val = beta ⟨k.castSucc, hkf, k.castSucc_le_succ.trans hkl⟩
            (Real.sqrt (H.time i.succ - H.time k.succ)) ∧
          (H.event k).oldOutput z = beta ⟨k.succ, hkf.trans k.castSucc_le_succ, hkl⟩
            (Real.sqrt (H.time i.succ - H.time k.succ))) ∧
      (∑ j : H.StageInterval first i.succ,
        H.stageRegularizedAction j.val (H.time i.succ) (beta j)
          (H.regularizedStageStart (H.time i.succ) 0 j.val)
          (H.regularizedStageEnd (H.time i.succ) v j.val)) =
        ∑ j : H.StageInterval first i.castSucc,
          H.stageRegularizedAction j.val (H.time i.succ) (delta j)
            (H.regularizedStageStart (H.time i.succ) 0 j.val)
            (H.regularizedStageEnd (H.time i.succ) v j.val) := by
  classical
  let beta (j : H.StageInterval first i.succ) : ℝ → (H.stage j.val).Carrier :=
    if hj : j.val ≤ i.castSucc then delta ⟨j.val, j.property.1, hj⟩ else gamma j
  have hbetaOld (j : H.StageInterval first i.castSucc) :
      beta ⟨j.val, j.property.1, j.property.2.trans i.castSucc_le_succ⟩ = delta j := by
    simp only [beta, dite_eq_left j.property.2]
  have hbetaLast : beta ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ =
      gamma ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ := by
    simp only [beta, dite_eq_right (not_le_of_gt i.castSucc_lt_succ)]
  have hs : H.regularizedStageStart (H.time i.succ) 0 i.succ = 0 := by
    apply H.regularizedStageStart_eq_of_mem_Icc le_rfl
    simpa only [zero_pow two_ne_zero, sub_zero] using
      (show H.time i.succ ∈ Icc (H.time i.succ) (H.stageEndTime i.succ) from
        ⟨le_rfl, H.time_le_stageEndTime i.succ⟩)
  have he : H.regularizedStageEnd (H.time i.succ) v i.succ = 0 := by
    simp only [regularizedStageEnd, max_eq_right (sub_le_self _ (sq_nonneg v)),
      sub_self, Real.sqrt_zero]
  have hjLast (j : H.StageInterval first i.succ) (hj : ¬j.val ≤ i.castSucc) :
      j = ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ := by
    apply Subtype.ext
    apply Fin.ext
    have hh := j.property.2
    change j.val.val ≤ i.val + 1 at hh
    change ¬j.val.val ≤ i.val at hj
    change j.val.val = i.val + 1
    omega
  have hbetaAC (j : H.StageInterval first i.succ) :
      Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (beta j)
        (H.regularizedStageStart (H.time i.succ) 0 j.val)
        (H.regularizedStageEnd (H.time i.succ) v j.val) := by
    by_cases hj : j.val ≤ i.castSucc
    · simpa only [beta, dite_eq_left hj] using hAC ⟨j.val, j.property.1, hj⟩
    · rw [hjLast j hj, hs, he]
      apply Manifold.absolutelyContinuousOnInterval_of_contMDiffOn
      apply (contMDiffOn_const (c := beta ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ 0)).congr
      intro r hr
      have hr0 : r = 0 := by simpa only [uIcc_self, mem_singleton_iff] using hr
      simp only [hr0]
  have hbetaInt (j : H.StageInterval first i.succ) :
      IntervalIntegrable (H.stageRegularizedLagrangian j.val (H.time i.succ) (beta j)) volume
        (H.regularizedStageStart (H.time i.succ) 0 j.val)
        (H.regularizedStageEnd (H.time i.succ) v j.val) := by
    by_cases hj : j.val ≤ i.castSucc
    · simpa only [beta, dite_eq_left hj] using hint ⟨j.val, j.property.1, hj⟩
    · rw [hjLast j hj, hs, he]
  refine ⟨beta, hbetaAC, hbetaInt, hbetaOld, hbetaLast, ?_, ?_⟩
  · intro k hkf hkl
    by_cases hki : k = i
    · subst k
      obtain ⟨z, hzOld, hzNew⟩ := hpole
      simp only [sub_self, Real.sqrt_zero]
      refine ⟨z, ?_, ?_⟩
      · rw [hbetaOld ⟨i.castSucc, hf, le_rfl⟩]
        exact hzOld.trans hstart.symm
      · rw [hbetaLast]
        exact hzNew
    · have hkOld : k.succ ≤ i.castSucc := by
        have hval : k.val ≠ i.val := fun h => hki (Fin.ext h)
        change k.val + 1 ≤ i.val
        change k.val + 1 ≤ i.val + 1 at hkl
        omega
      obtain ⟨z, hzOld, hzNew⟩ := hnodes k hkf hkOld
      refine ⟨z, ?_, ?_⟩
      · rw [hbetaOld ⟨k.castSucc, hkf, k.castSucc_le_succ.trans hkOld⟩]
        exact hzOld
      · rw [hbetaOld ⟨k.succ, hkf.trans k.castSucc_le_succ, hkOld⟩]
        exact hzNew
  · let jl : H.StageInterval first i.succ := ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩
    let action (j : H.StageInterval first i.succ) :=
      H.stageRegularizedAction j.val (H.time i.succ) (beta j)
        (H.regularizedStageStart (H.time i.succ) 0 j.val)
        (H.regularizedStageEnd (H.time i.succ) v j.val)
    have hzero : action jl = 0 := by
      dsimp only [action, jl]
      rw [hs, he]
      exact intervalIntegral.integral_same
    let e : {j : H.StageInterval first i.succ // j ≠ jl} ≃
        H.StageInterval first i.castSucc :=
      { toFun := fun j => ⟨j.val.val, j.val.property.1, by
          by_contra hj
          exact j.property (hjLast j.val hj)⟩
        invFun := fun j => ⟨⟨j.val, j.property.1, j.property.2.trans i.castSucc_le_succ⟩, by
          intro h
          have hv := congrArg (fun j : H.StageInterval first i.succ => j.val.val) h
          have hj := j.property.2
          change j.val.val ≤ i.val at hj
          change j.val.val = i.val + 1 at hv
          omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    change (∑ j, action j) = _
    rw [Fintype.sum_eq_add_sum_subtype_ne action jl, hzero, zero_add]
    exact Fintype.sum_equiv e (fun j => action j.val) _ (fun j => by
      have hbj := hbetaOld (e j)
      change beta j.val = delta (e j) at hbj
      dsimp only [action]
      rw [hbj]
      rfl)

private theorem regularizedCost_le_sum_action_of_ac_stage_family
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T v : ℝ} (hv : 0 ≤ v)
    (hupper : T ∈ Icc (H.time last) (H.stageEndTime last))
    (hpast : T - v ^ 2 ∈ H.stageDomain first) (B : ℝ)
    (hscalar : ∀ j (t : ℝ), t ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j t) x)
    (delta : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hAC : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (delta j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    (hint : ∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (delta j)) volume
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    (hnodes : ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = delta ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = delta ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
          (Real.sqrt (T - H.time i.succ))) :
    H.regularizedCost first last hle T B 0 v
      (delta ⟨last, hle, le_rfl⟩ 0) (delta ⟨first, le_rfl, hle⟩ v) ≤
        ((∑ j : H.StageInterval first last,
          H.stageRegularizedAction j.val T (delta j)
            (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val) : ℝ) :
          WithTop ℝ) := by
  have hupper0 : T - (0 : ℝ) ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    simpa only [zero_pow two_ne_zero, sub_zero] using hupper
  have hmember : H.regularizedExtendedAction first last T B 0 v delta ∈
      H.regularizedActionValues first last hle T B 0 v
        (delta ⟨last, hle, le_rfl⟩ 0) (delta ⟨first, le_rfl, hle⟩ v) :=
    ⟨le_rfl, hv, hupper0, hpast, delta, hAC, rfl, rfl, hnodes, rfl⟩
  have hfull := H.regularizedExtendedAction_eq_sum_action first last le_rfl hv
    hupper0 hpast delta hint (fun j => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hscalar j.val (T - r ^ 2) (H.mapsTo_regularizedStage_Ioo T 0 v j.val hr)
        (delta j r))
  exact (H.regularizedCost_le_of_competitor first last hle T B 0 v _ _ hmember).trans_eq hfull

theorem regularizedCost_le_collar_piece_action
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T v : ℝ} (hv : 0 ≤ v)
    (hupper : T ∈ Icc (H.time last) (H.stageEndTime last))
    (hpast : T - v ^ 2 ∈ H.stageDomain first) (B : ℝ)
    (hscalar : ∀ j (t : ℝ), t ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j t) x) :
    let J := H.StageInterval first last;
    let E := {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ last};
    let jo (i : E) : J := ⟨i.val.castSucc, i.property.1,
      i.val.castSucc_le_succ.trans i.property.2⟩;
    let jn (i : E) : J := ⟨i.val.succ,
      i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩;
    ∀ (lo hi : J → ℝ) (left middle right : (j : J) → ℝ → (H.stage j.val).Carrier),
      (∀ j, H.regularizedStageStart T 0 j.val ≤ lo j ∧ lo j ≤ hi j ∧
        hi j ≤ H.regularizedStageEnd T v j.val) →
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (left j)
        (H.regularizedStageStart T 0 j.val) (lo j)) →
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (middle j) (lo j) (hi j)) →
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (right j)
        (hi j) (H.regularizedStageEnd T v j.val)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (left j)) volume
        (H.regularizedStageStart T 0 j.val) (lo j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (middle j)) volume
        (lo j) (hi j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (right j)) volume
        (hi j) (H.regularizedStageEnd T v j.val)) →
      (∀ j, left j (lo j) = middle j (lo j)) →
      (∀ j, middle j (hi j) = right j (hi j)) →
    ∀ (W : (i : E) → TopologicalSpace.Opens (H.event i.val).incoming.terminalRegularOpen)
      (F : (i : E) → PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.event i.val).incoming.terminalRegularOpen (H.stage i.val.succ).Carrier ∞)
      (S : (i : E) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W i))
      (eta : (i : E) → ℝ → W i),
      (∀ i z, (H.event i.val).RegularCrossing (z : W i).val.val (F i z.val)) →
      (∀ i, left (jo i) (Real.sqrt (T - H.time i.val.succ)) =
        (eta i (Real.sqrt (T - H.time i.val.succ))).val.val) →
      (∀ i, right (jn i) (Real.sqrt (T - H.time i.val.succ)) =
        F i (eta i (Real.sqrt (T - H.time i.val.succ))).val) →
      (∀ i, lRegularizedAction (S i) T (eta i) (hi (jn i)) (lo (jo i)) =
        H.stageRegularizedAction i.val.succ T (right (jn i)) (hi (jn i))
          (Real.sqrt (T - H.time i.val.succ)) +
        H.stageRegularizedAction i.val.castSucc T (left (jo i))
          (Real.sqrt (T - H.time i.val.succ)) (lo (jo i))) →
    H.regularizedCost first last hle T B 0 v
      (left ⟨last, hle, le_rfl⟩ 0) (right ⟨first, le_rfl, hle⟩ v) ≤
        ((H.stageRegularizedAction last T (left ⟨last, hle, le_rfl⟩)
            0 (lo ⟨last, hle, le_rfl⟩) +
          (∑ j : J, H.stageRegularizedAction j.val T (middle j) (lo j) (hi j)) +
          (∑ i : E, lRegularizedAction (S i) T (eta i) (hi (jn i)) (lo (jo i))) +
          H.stageRegularizedAction first T (right ⟨first, le_rfl, hle⟩)
            (hi ⟨first, le_rfl, hle⟩) v : ℝ) : WithTop ℝ) := by
  classical
  intro J E jo jn lo hi left middle right hbounds hleftAC hmidAC hrightAC
    hleftInt hmidInt hrightInt hmatchL hmatchR W F S eta hcross hnodeL hnodeR hseam
  obtain ⟨delta, hAC, hint, _hpieces, _hprefix, hstart, hend, hnodes, haction⟩ :=
    H.exists_stage_family_of_collar_pieces first last hle hv hupper hpast
      lo hi left middle right hbounds hleftAC hmidAC hrightAC
      hleftInt hmidInt hrightInt hmatchL hmatchR W F S eta hcross hnodeL hnodeR hseam
  have hcost := H.regularizedCost_le_sum_action_of_ac_stage_family first last hle
    hv hupper hpast B hscalar delta hAC hint hnodes
  rw [hstart, hend] at hcost
  exact hcost.trans_eq (congrArg (fun A : ℝ => (A : WithTop ℝ)) haction)

theorem regularizedCost_le_of_zero_pole_stage_extension
    (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1)) (i : Fin H.eventCount)
    (hf : first ≤ i.castSucc) (v : ℝ) (hv : 0 ≤ v)
    (hpast : H.time i.succ - v ^ 2 ∈ H.stageDomain first) (B : ℝ)
    (hscalar : ∀ j (t : ℝ), t ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j t) x)
    (gamma : (j : H.StageInterval first i.succ) → ℝ → (H.stage j.val).Carrier)
    (delta : (j : H.StageInterval first i.castSucc) → ℝ → (H.stage j.val).Carrier)
    (hAC : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (delta j)
      (H.regularizedStageStart (H.time i.succ) 0 j.val)
      (H.regularizedStageEnd (H.time i.succ) v j.val))
    (hint : ∀ j, IntervalIntegrable
      (H.stageRegularizedLagrangian j.val (H.time i.succ) (delta j)) volume
      (H.regularizedStageStart (H.time i.succ) 0 j.val)
      (H.regularizedStageEnd (H.time i.succ) v j.val))
    (hnodes : ∀ (k : Fin H.eventCount) (hkf : first ≤ k.castSucc) (hkl : k.succ ≤ i.castSucc),
      ∃ z : (H.event k).old,
        z.val.val = delta ⟨k.castSucc, hkf, k.castSucc_le_succ.trans hkl⟩
          (Real.sqrt (H.time i.succ - H.time k.succ)) ∧
        (H.event k).oldOutput z = delta ⟨k.succ, hkf.trans k.castSucc_le_succ, hkl⟩
          (Real.sqrt (H.time i.succ - H.time k.succ)))
    (hstart : delta ⟨i.castSucc, hf, le_rfl⟩ 0 =
      gamma ⟨i.castSucc, hf, i.castSucc_le_succ⟩ 0)
    (hpole : ∃ z : (H.event i).old,
      z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ⟩ 0 ∧
      (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ 0) :
    H.regularizedCost first i.succ (hf.trans i.castSucc_le_succ) (H.time i.succ) B 0 v
      (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ 0)
      (delta ⟨first, le_rfl, hf⟩ v) ≤
        ((∑ j : H.StageInterval first i.castSucc,
          H.stageRegularizedAction j.val (H.time i.succ) (delta j)
            (H.regularizedStageStart (H.time i.succ) 0 j.val)
            (H.regularizedStageEnd (H.time i.succ) v j.val) : ℝ) : WithTop ℝ) := by
  obtain ⟨beta, hbetaAC, hbetaInt, hbetaOld, hbetaLast, hbetaNodes, haction⟩ :=
    H.extend_stage_family_by_zero_pole_stage first i hf v gamma delta hAC hint hnodes hstart hpole
  have hupper : H.time i.succ ∈ Icc (H.time i.succ) (H.stageEndTime i.succ) :=
    ⟨le_rfl, H.time_le_stageEndTime i.succ⟩
  have hbetaStart : beta ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ 0 =
      gamma ⟨i.succ, hf.trans i.castSucc_le_succ, le_rfl⟩ 0 :=
    congrArg (fun c : ℝ → (H.stage i.succ).Carrier => c 0) hbetaLast
  have hbetaEnd : beta ⟨first, le_rfl, hf.trans i.castSucc_le_succ⟩ v =
      delta ⟨first, le_rfl, hf⟩ v :=
    congrArg (fun c : ℝ → (H.stage first).Carrier => c v)
      (hbetaOld ⟨first, le_rfl, hf⟩)
  have hcost := H.regularizedCost_le_sum_action_of_ac_stage_family first i.succ
    (hf.trans i.castSucc_le_succ) hv hupper hpast B hscalar beta hbetaAC hbetaInt hbetaNodes
  rw [hbetaStart, hbetaEnd] at hcost
  exact hcost.trans_eq (congrArg (fun A : ℝ => (A : WithTop ℝ)) haction)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end

end CollarCompetitorsSource

section PhysicalClockSupportSource

set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem physical_clock_support_of_same_history_jets
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T Bfloor : ℝ) {v : ℝ} (hv : 0 < v)
    (hpast : T - v ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first))
    (gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier) :
    let jf : H.StageInterval first last := ⟨first, le_rfl, hle⟩
    let jl : H.StageInterval first last := ⟨last, hle, le_rfl⟩
    let p := gamma jl 0
    let q := gamma jf v
    let L := ∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (gamma j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)
    let g := H.stageMetric first (T - v ^ 2)
    let V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v
    let R := metricScalarAt g q
    ∀ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
      IsOpen U → (q, v) ∈ U →
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U →
      F (q, v) = L →
      H.regularizedCost first last hle T Bfloor 0 v p q = (L : WithTop ℝ) →
      (∀ z ∈ U, H.regularizedCost first last hle T Bfloor 0 z.2 p z.1 ≤
        (F z : WithTop ℝ)) →
      gradientFun g (fun y => F (y, v)) q = V →
      HasDerivAt (fun w => F (q, w))
        (2 * v ^ 2 * R - (1 / 2 : ℝ) * g.inner q V V) v →
    ∀ epsilon : ℝ,
      laplacian (leviCivitaConnection g) g (fun y => F (y, v)) q <
        3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + epsilon →
    let Omega : Set ((H.stage first).Carrier × ℝ) :=
      {z | z.2 < T ∧ z.2 ∈ Ioo (H.time first) (H.stageEndTime first) ∧
        (z.1, Real.sqrt (T - z.2)) ∈ U}
    let Aphys : (H.stage first).Carrier × ℝ → ℝ :=
      fun z => 2 * Real.sqrt (T - z.2) * F (z.1, Real.sqrt (T - z.2))
    IsOpen Omega ∧ (q, T - v ^ 2) ∈ Omega ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 Aphys Omega ∧
      Aphys (q, T - v ^ 2) = 2 * v * L ∧
      (∀ z ∈ Omega, ∃ cost : ℝ,
        H.regularizedCost first last hle T Bfloor 0 (Real.sqrt (T - z.2)) p z.1 =
          (cost : WithTop ℝ) ∧ 2 * Real.sqrt (T - z.2) * cost ≤ Aphys z) ∧
      H.regularizedCost first last hle T Bfloor 0
        (Real.sqrt (T - (T - v ^ 2))) p q = (L : WithTop ℝ) ∧
      gradientFun g (fun y => Aphys (y, T - v ^ 2)) q = (2 * v) • V ∧
      HasDerivAt (fun s => Aphys (q, s))
        (-L / v - 2 * v ^ 2 * R + g.inner q V V / 2) (T - v ^ 2) ∧
      laplacian (leviCivitaConnection g) g (fun y => Aphys (y, T - v ^ 2)) q =
        2 * v * laplacian (leviCivitaConnection g) g (fun y => F (y, v)) q ∧
      -6 - 2 * v * epsilon <
        deriv (fun s => Aphys (q, s)) (T - v ^ 2) -
          laplacian (leviCivitaConnection g) g (fun y => Aphys (y, T - v ^ 2)) q := by
  intro jf jl p q L g V R U F hU hqU hF hcontact hcost hupper
    hgradient hclock epsilon htrace Omega Aphys
  have hback : T - (T - v ^ 2) = v ^ 2 := by ring
  have hroot : Real.sqrt (T - (T - v ^ 2)) = v := by
    rw [hback, Real.sqrt_sq hv.le]
  have hOmega : IsOpen Omega :=
    (isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_Ioo.preimage continuous_snd).inter
        (hU.preimage (continuous_fst.prodMk
          (Real.continuous_sqrt.comp (continuous_const.sub continuous_snd)))))
  have hqOmega : (q, T - v ^ 2) ∈ Omega := by
    refine ⟨?_, hpast, ?_⟩
    · nlinarith [sq_pos_of_pos hv]
    · simpa only [hroot] using hqU
  have hA : ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 Aphys Omega := by
    intro z hz
    have hsqrt : ContMDiffAt (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2
        (fun z : (H.stage first).Carrier × ℝ => Real.sqrt (T - z.2)) z :=
      (Real.contDiffAt_sqrt (ne_of_gt (sub_pos.mpr hz.1))).contMDiffAt.comp z
        (contMDiffAt_const.sub contMDiffAt_snd)
    have hmap : ContMDiffAt (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ))
        (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 2
        (fun z : (H.stage first).Carrier × ℝ => (z.1, Real.sqrt (T - z.2))) z :=
      contMDiffAt_fst.prodMk hsqrt
    have hcomp := (hF.contMDiffAt (hU.mem_nhds hz.2.2)).comp z hmap
    exact ((contMDiffAt_const.mul hsqrt).mul hcomp).contMDiffWithinAt
  have hvalue : Aphys (q, T - v ^ 2) = 2 * v * L := by
    change 2 * Real.sqrt (T - (T - v ^ 2)) *
      F (q, Real.sqrt (T - (T - v ^ 2))) = _
    rw [hroot, hcontact]
  have hnear : ∀ z ∈ Omega, ∃ cost : ℝ,
      H.regularizedCost first last hle T Bfloor 0 (Real.sqrt (T - z.2)) p z.1 =
        (cost : WithTop ℝ) ∧ 2 * Real.sqrt (T - z.2) * cost ≤ Aphys z := by
    intro z hz
    have hc := hupper (z.1, Real.sqrt (T - z.2)) hz.2.2
    have hfinite : H.regularizedCost first last hle T Bfloor 0
        (Real.sqrt (T - z.2)) p z.1 ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hc
    obtain ⟨cost, heq⟩ := WithTop.ne_top_iff_exists.mp hfinite
    refine ⟨cost, heq.symm, ?_⟩
    rw [← heq] at hc
    have hreal : cost ≤ F (z.1, Real.sqrt (T - z.2)) := WithTop.coe_le_coe.mp hc
    exact mul_le_mul_of_nonneg_left hreal
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hcore := DifferentialGeometry.Analysis.physical_clock_heat_operator
    (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (H := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (M := (H.stage first).Carrier)
    (g := g) (F := F) (T := T) (t0 := T - v ^ 2) (v := v) (L := L)
    (U := U) (x := q) (V := V)
    (dF := 2 * v ^ 2 * R - (1 / 2 : ℝ) * g.inner q V V)
    hU hqU hF hcontact hgradient hclock hv rfl
  rw [hback, Real.sqrt_sq hv.le] at hcore
  have hgrad : gradientFun g (fun y => Aphys (y, T - v ^ 2)) q =
      (2 * v) • V := by
    simp only [Aphys]
    rw [hback, Real.sqrt_sq hv.le]
    exact hcore.1
  have hderiv : HasDerivAt (fun s => Aphys (q, s))
      (-L / v - 2 * v ^ 2 * R + g.inner q V V / 2) (T - v ^ 2) := by
    have h : HasDerivAt (fun s => Aphys (q, s))
        (-L / v - (2 * v ^ 2 * R - (1 / 2 : ℝ) * g.inner q V V))
        (T - v ^ 2) := by
      simpa only [Aphys] using hcore.2.1
    convert h using 1
    ring
  have hlap : laplacian (leviCivitaConnection g) g
      (fun y => Aphys (y, T - v ^ 2)) q =
      2 * v * laplacian (leviCivitaConnection g) g (fun y => F (y, v)) q := by
    simp only [Aphys]
    rw [hback, Real.sqrt_sq hv.le]
    exact hcore.2.2
  have hcancel : 2 * v *
      (3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + epsilon) =
      (-L / v - 2 * v ^ 2 * R + g.inner q V V / 2) + 6 + 2 * v * epsilon := by
    field_simp [hv.ne']
    ring
  have hheat : -6 - 2 * v * epsilon <
      deriv (fun s => Aphys (q, s)) (T - v ^ 2) -
        laplacian (leviCivitaConnection g) g (fun y => Aphys (y, T - v ^ 2)) q := by
    have hscaled := mul_lt_mul_of_pos_left htrace (mul_pos (by norm_num : (0 : ℝ) < 2) hv)
    rw [hcancel] at hscaled
    rw [hderiv.deriv, hlap]
    linarith
  refine ⟨hOmega, hqOmega, hA, hvalue, hnear, ?_, hgrad, hderiv, hlap, hheat⟩
  simpa only [hroot] using hcost

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end

end PhysicalClockSupportSource

section SmallPrefixTraceSource

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Set Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold _root_.Topology BigOperators Interval

theorem regularizedStageStart_eq_max_zero
    (H : ObservedHistory) (T : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (j : Fin (H.eventCount + 1)) :
    H.regularizedStageStart T a j = max a (H.regularizedStageStart T 0 j) := by
  have hmono : Monotone Real.sqrt := fun _ _ h => Real.sqrt_le_sqrt h
  simp only [regularizedStageStart, ← max_sub_sub_left, sub_sub_cancel, hmono.map_max,
    Real.sqrt_sq ha, zero_pow two_ne_zero, Real.sqrt_zero]
  rw [← max_assoc, max_eq_left ha]

theorem sum_stage_action_eq_of_collapsed_suffix
    (H : ObservedHistory) (first last cut : Fin (H.eventCount + 1))
    (hcut : cut ≤ last) (T u v : ℝ)
    (gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hcollapsed : ∀ j : H.StageInterval first last, cut < j.val →
      H.regularizedStageStart T u j.val = H.regularizedStageEnd T v j.val) :
    (∑ j : H.StageInterval first last,
      H.stageRegularizedAction j.val T (gamma j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) =
      ∑ j : H.StageInterval first cut,
        H.stageRegularizedAction j.val T
          (gamma ⟨j.val, j.property.1, j.property.2.trans hcut⟩)
          (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
  classical
  let A : H.StageInterval first last → ℝ := fun j =>
    H.stageRegularizedAction j.val T (gamma j)
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)
  let e : {j : H.StageInterval first last // j.val ≤ cut} ≃ H.StageInterval first cut :=
    { toFun := fun j => ⟨j.val.val, j.val.property.1, j.property⟩
      invFun := fun j => ⟨⟨j.val, j.property.1, j.property.2.trans hcut⟩, j.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum := Fintype.sum_equiv e (fun j => A j.val)
    (fun j => A ⟨j.val, j.property.1, j.property.2.trans hcut⟩) (fun _ => rfl)
  have hzero : (∑ j : {j : H.StageInterval first last // ¬j.val ≤ cut}, A j.val) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    dsimp only [A]
    rw [hcollapsed j.val (lt_of_not_ge j.property)]
    exact intervalIntegral.integral_same
  change (∑ j, A j) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j : H.StageInterval first last => j.val ≤ cut) A,
    hsum, hzero, add_zero]

theorem tendsto_regularizedWeightedStageAction_of_collapsed_suffix
    (H : ObservedHistory) (first last cut : Fin (H.eventCount + 1))
    (hcut : cut ≤ last) (T v : ℝ)
    (gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hpos : ∀ j : H.StageInterval first cut,
      H.regularizedStageStart T 0 j.val < H.regularizedStageEnd T v j.val)
    (hcollapsed : ∀ j : H.StageInterval first last, cut < j.val →
      H.regularizedStageStart T 0 j.val = H.regularizedStageEnd T v j.val)
    (hInt : ∀ j : H.StageInterval first last,
      IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) :
    Tendsto (fun a : ℝ => ∑ j : H.StageInterval first cut,
      ∫ r in H.regularizedStageStart T a j.val..H.regularizedStageEnd T v j.val,
        (1 - a ^ 2 / r ^ 2) * H.stageRegularizedLagrangian j.val T
          (gamma ⟨j.val, j.property.1, j.property.2.trans hcut⟩) r)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (gamma j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))) := by
  classical
  let gammaCut : (j : H.StageInterval first cut) → ℝ → (H.stage j.val).Carrier :=
    fun j => gamma ⟨j.val, j.property.1, j.property.2.trans hcut⟩
  have hsum := tendsto_finsetSum Finset.univ (fun j _ =>
    intervalIntegral.tendsto_integral_one_sub_sq_div_sq_mul
      (Real.sqrt_nonneg _) (hpos j)
      (hInt ⟨j.val, j.property.1, j.property.2.trans hcut⟩))
  have hpref : Tendsto (fun a : ℝ => ∑ j : H.StageInterval first cut,
      ∫ r in H.regularizedStageStart T a j.val..H.regularizedStageEnd T v j.val,
        (1 - a ^ 2 / r ^ 2) * H.stageRegularizedLagrangian j.val T (gammaCut j) r)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j : H.StageInterval first cut, H.stageRegularizedAction j.val T (gammaCut j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))) := by
    apply hsum.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    simp only [H.regularizedStageStart_eq_max_zero T ha.le]
    rfl
  have hfull := H.sum_stage_action_eq_of_collapsed_suffix first last cut hcut T 0 v
    gamma hcollapsed
  change (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (gamma j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) =
    (∑ j : H.StageInterval first cut, H.stageRegularizedAction j.val T (gammaCut j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) at hfull
  rw [← hfull] at hpref
  exact hpref

theorem tendsto_regularizedStage_trace_energy
    (H : ObservedHistory) (first last cut : Fin (H.eventCount + 1))
    (hcut : cut ≤ last) (T : ℝ) {v : ℝ} (hv : 0 < v)
    (gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hpos : ∀ j : H.StageInterval first cut,
      H.regularizedStageStart T 0 j.val < H.regularizedStageEnd T v j.val)
    (hcollapsed : ∀ j : H.StageInterval first last, cut < j.val →
      H.regularizedStageStart T 0 j.val = H.regularizedStageEnd T v j.val)
    (hInt : ∀ j : H.StageInterval first last,
      IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    (R speedSq : ℝ) :
    let W : ℝ → ℝ := fun a => ∑ j : H.StageInterval first cut,
      ∫ r in H.regularizedStageStart T a j.val..H.regularizedStageEnd T v j.val,
        (1 - a ^ 2 / r ^ 2) * H.stageRegularizedLagrangian j.val T
          (gamma ⟨j.val, j.property.1, j.property.2.trans hcut⟩) r
    let L := ∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (gamma j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)
    Tendsto (fun a : ℝ => 3 / (v - a) - v * R - W a / (2 * (v - a) ^ 2) +
      speedSq / (4 * v)) (𝓝[>] (0 : ℝ))
      (𝓝 (3 / v - v * R - L / (2 * v ^ 2) + speedSq / (4 * v))) := by
  intro W L
  have hW : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 L) :=
    H.tendsto_regularizedWeightedStageAction_of_collapsed_suffix first last cut hcut
      T v gamma hpos hcollapsed hInt
  have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun a : ℝ => v - a) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hid
  have hdenSq : (2 : ℝ) * v ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hv.ne')
  exact (((tendsto_const_nhds.div hden hv.ne').sub tendsto_const_nhds).sub
    (hW.div ((hden.pow 2).const_mul 2) hdenSq)).add tendsto_const_nhds

theorem exists_small_prefix_trace_energy_lt
    (H : ObservedHistory) (first last cut : Fin (H.eventCount + 1))
    (hfirst : first ≤ cut) (hcut : cut ≤ last) (T : ℝ) {v : ℝ} (hv : 0 < v)
    (gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hpos : ∀ j : H.StageInterval first cut,
      H.regularizedStageStart T 0 j.val < H.regularizedStageEnd T v j.val)
    (hcollapsed : ∀ j : H.StageInterval first last, cut < j.val →
      H.regularizedStageStart T 0 j.val = H.regularizedStageEnd T v j.val)
    (hInt : ∀ j : H.StageInterval first last,
      IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) :
    let jf : H.StageInterval first last := ⟨first, le_rfl, hfirst.trans hcut⟩
    let q := gamma jf v
    let g := H.stageMetric first (T - v ^ 2)
    let R := metricScalarAt g q
    let V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v
    let W : ℝ → ℝ := fun a => ∑ j : H.StageInterval first cut,
      ∫ r in H.regularizedStageStart T a j.val..H.regularizedStageEnd T v j.val,
        (1 - a ^ 2 / r ^ 2) * H.stageRegularizedLagrangian j.val T
          (gamma ⟨j.val, j.property.1, j.property.2.trans hcut⟩) r
    let L := ∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (gamma j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)
    ∀ {rho epsilon : ℝ}, 0 < rho → 0 < epsilon →
      ∃ a : ℝ, 0 < a ∧ a < rho ∧ a < v ∧
        3 / (v - a) - v * R - W a / (2 * (v - a) ^ 2) + g.inner q V V / (4 * v) <
          3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v) + epsilon := by
  intro jf q g R V W L rho epsilon hrho hepsilon
  let E : ℝ → ℝ := fun a => 3 / (v - a) - v * R - W a / (2 * (v - a) ^ 2) +
    g.inner q V V / (4 * v)
  let E0 : ℝ := 3 / v - v * R - L / (2 * v ^ 2) + g.inner q V V / (4 * v)
  have hE : Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 E0) :=
    H.tendsto_regularizedStage_trace_energy first last cut hcut T hv gamma
      hpos hcollapsed hInt R (g.inner q V V)
  have hlt : ∀ᶠ a in 𝓝[>] (0 : ℝ), E a < E0 + epsilon :=
    hE.eventually (gt_mem_nhds (lt_add_of_pos_right E0 hepsilon))
  have hnear : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      0 < a ∧ a < rho ∧ a < v ∧ E a < E0 + epsilon := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hrho).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hv).filter_mono nhdsWithin_le_nhds, hlt] with a ha har hav hbound
    exact ⟨ha, har, hav, hbound⟩
  exact hnear.exists

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end

end SmallPrefixTraceSource

