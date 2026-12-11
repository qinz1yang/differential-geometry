module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.Binary

@[expose] public section

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open _root_.Bundle
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

def tfPos (k : ℕ) (q : Fin (4 + (k + 1))) :
    Fin (((4 + (k + 1)) + (4 + 0)) + 2 * 0) → Fin ((4 + (k + 1)) + 2 * (2 + 0)) := fun a =>
  if a.val = 0 then ⟨0, by omega⟩
  else if a.val = q.val then ⟨2, by omega⟩
  else if h : a.val ≤ k + 4 then ⟨4 + a.val, by omega⟩
  else if a.val = k + 5 then ⟨1, by omega⟩
  else if a.val = k + 6 then ⟨4, by omega⟩
  else if a.val = k + 7 then ⟨4 + q.val, by have := q.isLt; omega⟩
  else ⟨3, by omega⟩

def sigmaCurvPos (k : ℕ) (q : Fin (4 + (k + 1))) (hq : q.val ≠ 0) :
    Fin (((4 + (k + 1)) + (4 + 0)) + 2 * 0) ≃ Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  Equiv.ofBijective (tfPos k q) (by
    let inv : Fin ((4 + (k + 1)) + 2 * (2 + 0)) →
        Fin (((4 + (k + 1)) + (4 + 0)) + 2 * 0) := fun a =>
      if a.val = 0 then ⟨0, by omega⟩
      else if a.val = 1 then ⟨k + 5, by omega⟩
      else if a.val = 2 then ⟨q.val, by have := q.isLt; omega⟩
      else if a.val = 3 then ⟨k + 8, by omega⟩
      else if a.val = 4 then ⟨k + 6, by omega⟩
      else if a.val = 4 + q.val then ⟨k + 7, by omega⟩
      else ⟨a.val - 4, by have := a.isLt; omega⟩
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b hab
      have hleft : Function.LeftInverse inv (tfPos k q) := by
        intro x
        have hqlt := q.isLt
        have hq1 : 4 + q.val ≠ 1 := by omega
        have hq2 : 4 + q.val ≠ 2 := by omega
        have hq3 : 4 + q.val ≠ 3 := by omega
        have hq4 : 4 + q.val ≠ 4 := by omega
        have hq5 : k + 5 ≠ q.val := by omega
        have hq6 : k + 6 ≠ q.val := by omega
        have hq7 : k + 7 ≠ q.val := by omega
        apply Fin.ext
        rcases eq_or_ne x.val 0 with h0 | h0
        · simp [tfPos, inv, *]
        rcases eq_or_ne x.val q.val with haq | haq
        · simp [tfPos, inv, *]
        by_cases hle : x.val ≤ k + 4
        · have h40 : 4 + x.val ≠ 0 := by omega
          have h41 : 4 + x.val ≠ 1 := by omega
          have h42 : 4 + x.val ≠ 2 := by omega
          have h43 : 4 + x.val ≠ 3 := by omega
          have h44 : 4 + x.val ≠ 4 := by omega
          have h4q : 4 + x.val ≠ 4 + q.val := by omega
          simp [tfPos, inv, *]
        rcases eq_or_ne x.val (k + 5) with h5 | h5
        · simp [tfPos, inv, *]
        rcases eq_or_ne x.val (k + 6) with h6 | h6
        · simp [tfPos, inv, *]
        rcases eq_or_ne x.val (k + 7) with h7 | h7
        · simp [tfPos, inv, *]
        · simp [tfPos, inv, *]; omega
      exact hleft.injective hab
    · have hA : Fintype.card (Fin (((4 + (k + 1)) + (4 + 0)) + 2 * 0)) = ((4 + (k + 1)) + (4 + 0)) + 2 * 0 := Fintype.card_fin _
      have hB : Fintype.card (Fin ((4 + (k + 1)) + 2 * (2 + 0))) = (4 + (k + 1)) + 2 * (2 + 0) := Fintype.card_fin _
      omega)

theorem sigmaCurvPos_cast_val (k : ℕ) (q : Fin (4 + (k + 1))) (hq : q.val ≠ 0)
    (p : Fin (4 + (k + 1))) :
    ((sigmaCurvPos k q hq) (Fin.castAdd (4 + 0) p)).val
      = if p.val = 0 then 0 else if p.val = q.val then 2 else 4 + p.val := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaCurvPos, Equiv.ofBijective_apply, tfPos, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega

theorem sigmaCurvPos_nat_val (k : ℕ) (q : Fin (4 + (k + 1))) (hq : q.val ≠ 0)
    (p : Fin (4 + 0)) :
    ((sigmaCurvPos k q hq) (Fin.natAdd (4 + (k + 1)) p)).val
      = if p.val = 0 then 1 else if p.val = 1 then 4 else if p.val = 2 then 4 + q.val else 3 := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaCurvPos, Equiv.ofBijective_apply, tfPos, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem wRoute_val {Idx : Type*} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x)) (k : ℕ) (i j : Idx)
    (m : Fin (4 + (k + 1)) → Idx) (idx : Fin (((4 + (k + 1)) + 2) + 2)) :
    metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p))) idx
      = if idx.val = 0 then basis i else if idx.val = 1 then basis i
        else if idx.val = 2 then basis j else if idx.val = 3 then basis j
        else basis (m ⟨idx.val - 4, by have := idx.isLt; omega⟩) := by
  rw [metricTraceInput_apply]
  by_cases h0 : idx.val = 0
  · rw [dite_eq_left h0, ite_eq_left h0]
  · rw [dite_eq_right h0, ite_eq_right h0]
    by_cases h1 : idx.val = 1
    · rw [dite_eq_left h1, ite_eq_left h1]
    · rw [dite_eq_right h1, ite_eq_right h1, metricTraceInput_apply]
      by_cases h2 : idx.val - 2 = 0
      · rw [dite_eq_left (by simpa using h2), ite_eq_left (by omega)]
      · rw [dite_eq_right (by simpa using h2), ite_eq_right (by omega)]
        by_cases h3 : idx.val - 2 = 1
        · rw [dite_eq_left (by simpa using h3), ite_eq_left (by omega)]
        · rw [dite_eq_right (by simpa using h3), ite_eq_right (by omega)]
          congr 2

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem curvactStarPos
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ)
    (q : Fin (4 + (k + 1))) (hq : q.val ≠ 0) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      (S.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (m : Fin (4 + (k + 1)) → Idx) :
    starBaseField (I := I) S t (k + 1) (k + 1) 0 0 (sigmaCurvPos k q hq) x (fun p => basis (m p))
      = ∑ j : Idx, ∑ i : Idx,
          DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t (k + 1) x
              (Function.update (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
                (fun l : Fin (4 + k) => basis (m l.succ))) q (basis j))
            * DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 0 x
              (vec4 (I := I) (basis i) (basis (m 0))
                (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
                  (fun l : Fin (4 + k) => basis (m l.succ)) q) (basis j)) := by
  rw [starBaseProd_eq (I := I) S t (k + 1) (k + 1) 0 basis horth (sigmaCurvPos k q hq) m]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hqlt := q.isLt
  have hL : (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p)))
        ((sigmaCurvPos k q hq) (Fin.castAdd (4 + 0) p)))
      = Function.update (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
        (fun l : Fin (4 + k) => basis (m l.succ))) q (basis j) := by
    funext p
    have hplt := p.isLt
    have hcons : ∀ r : Fin (4 + (k + 1)), r ≠ 0 →
        (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
          (fun l : Fin (4 + k) => basis (m l.succ))) r = basis (m r) := by
      intro r hr
      conv_lhs => rw [← Fin.succ_pred r hr]
      rw [Fin.cons_succ, Fin.succ_pred]
    rw [wRoute_val basis k i j m, Function.update_apply]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaCurvPos k q hq) (Fin.castAdd (4 + 0) p)).val = 0 := by
        rw [sigmaCurvPos_cast_val]; split_ifs ; omega
      rw [ite_eq_left hcv, ite_eq_right (Fin.ne_of_val_ne (by omega)),
        Fin.ext (a := p) (b := 0) h0, Fin.cons_zero]
    · rcases eq_or_ne p.val q.val with hq2 | hq2
      · have hcv : ((sigmaCurvPos k q hq) (Fin.castAdd (4 + 0) p)).val = 2 := by
          rw [sigmaCurvPos_cast_val]; split_ifs <;> omega
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_left hcv, ite_eq_left (Fin.ext hq2)]
      · have hcv : ((sigmaCurvPos k q hq) (Fin.castAdd (4 + 0) p)).val = 4 + p.val := by
          rw [sigmaCurvPos_cast_val]; split_ifs <;> omega
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (Fin.ne_of_val_ne (by omega)), hcons p (Fin.ne_of_val_ne h0)]
        congr 2
        simp only [hcv, Nat.add_sub_cancel_left, Fin.eta]
  have hR : (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p)))
        ((sigmaCurvPos k q hq) (Fin.natAdd (4 + (k + 1)) p)))
      = vec4 (I := I) (basis i) (basis (m 0))
          (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
            (fun l : Fin (4 + k) => basis (m l.succ)) q) (basis j) := by
    funext p
    have hplt := p.isLt
    rw [wRoute_val basis k i j m, vec4]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaCurvPos k q hq) (Fin.natAdd (4 + (k + 1)) p)).val = 1 := by
        rw [sigmaCurvPos_nat_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv, ite_eq_left (Fin.ext h0)]
    · rcases eq_or_ne p.val 1 with h1 | h1
      · have hcv : ((sigmaCurvPos k q hq) (Fin.natAdd (4 + (k + 1)) p)).val = 4 := by
          rw [sigmaCurvPos_nat_val]; split_ifs <;> omega
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_left (Fin.ext h1)]
        congr 2
        simp only [hcv]; rfl
      · rcases eq_or_ne p.val 2 with h2 | h2
        · have hcv : ((sigmaCurvPos k q hq) (Fin.natAdd (4 + (k + 1)) p)).val = 4 + q.val := by
            rw [sigmaCurvPos_nat_val]; split_ifs <;> omega
          have hcons : (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
              (fun l : Fin (4 + k) => basis (m l.succ))) q = basis (m q) := by
            conv_lhs => rw [← Fin.succ_pred q (Fin.ne_of_val_ne hq)]
            rw [Fin.cons_succ, Fin.succ_pred]
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
            ite_eq_left (Fin.ext h2), hcons]
          congr 2
          simp only [hcv, Nat.add_sub_cancel_left, Fin.eta]
        · have hcv : ((sigmaCurvPos k q hq) (Fin.natAdd (4 + (k + 1)) p)).val = 3 := by
            rw [sigmaCurvPos_nat_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
            ite_eq_right (Fin.ne_of_val_ne h2)]
  rw [hL, hR]

def tf0 (k : ℕ) :
    Fin (((4 + (k + 1)) + (4 + 0)) + 2 * 0) → Fin ((4 + (k + 1)) + 2 * (2 + 0)) := fun a =>
  if a.val = 0 then ⟨2, by omega⟩
  else if h : a.val ≤ k + 4 then ⟨4 + a.val, by omega⟩
  else if a.val = k + 5 then ⟨0, by omega⟩
  else if a.val = k + 6 then ⟨4, by omega⟩
  else if a.val = k + 7 then ⟨1, by omega⟩
  else ⟨3, by omega⟩

def sigmaCurv0 (k : ℕ) :
    Fin (((4 + (k + 1)) + (4 + 0)) + 2 * 0) ≃ Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  Equiv.ofBijective (tf0 k) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => ?_, by simp only [Fintype.card_fin]⟩
    apply Fin.ext
    simp only [tf0] at hab
    split_ifs at hab <;> (simp only [Fin.mk.injEq] at hab) <;> omega)

theorem sigmaCurv0_cast_val (k : ℕ) (p : Fin (4 + (k + 1))) :
    ((sigmaCurv0 k) (Fin.castAdd (4 + 0) p)).val
      = if p.val = 0 then 2 else 4 + p.val := by
  have hplt := p.isLt
  simp only [sigmaCurv0, Equiv.ofBijective_apply, tf0, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega

theorem sigmaCurv0_nat_val (k : ℕ) (p : Fin (4 + 0)) :
    ((sigmaCurv0 k) (Fin.natAdd (4 + (k + 1)) p)).val
      = if p.val = 0 then 0 else if p.val = 1 then 4 else if p.val = 2 then 1 else 3 := by
  have hplt := p.isLt
  simp only [sigmaCurv0, Equiv.ofBijective_apply, tf0, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem curvactStar0
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      (S.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (m : Fin (4 + (k + 1)) → Idx) :
    starBaseField (I := I) S t (k + 1) (k + 1) 0 0 (sigmaCurv0 k) x (fun p => basis (m p))
      = ∑ j : Idx, ∑ i : Idx,
          DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t (k + 1) x
              (Function.update (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
                (fun l : Fin (4 + k) => basis (m l.succ))) 0 (basis j))
            * DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 0 x
              (vec4 (I := I) (basis i) (basis (m 0)) (basis i) (basis j)) := by
  rw [starBaseProd_eq (I := I) S t (k + 1) (k + 1) 0 basis horth (sigmaCurv0 k) m]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hL : (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p)))
        ((sigmaCurv0 k) (Fin.castAdd (4 + 0) p)))
      = Function.update (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
          (fun l : Fin (4 + k) => basis (m l.succ))) 0 (basis j) := by
    funext p
    have hplt := p.isLt
    have hcons : ∀ r : Fin (4 + (k + 1)), r ≠ 0 →
        (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
          (fun l : Fin (4 + k) => basis (m l.succ))) r = basis (m r) := by
      intro r hr
      conv_lhs => rw [← Fin.succ_pred r hr]
      rw [Fin.cons_succ, Fin.succ_pred]
    rw [wRoute_val basis k i j m, Function.update_apply]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaCurv0 k) (Fin.castAdd (4 + 0) p)).val = 2 := by
        rw [sigmaCurv0_cast_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
        ite_eq_left (Fin.ext h0)]
    · have hcv : ((sigmaCurv0 k) (Fin.castAdd (4 + 0) p)).val = 4 + p.val := by
        rw [sigmaCurv0_cast_val]; split_ifs <;> omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (Fin.ne_of_val_ne h0), hcons p (Fin.ne_of_val_ne h0)]
      congr 2
      simp only [hcv, Nat.add_sub_cancel_left, Fin.eta]
  have hR : (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p)))
        ((sigmaCurv0 k) (Fin.natAdd (4 + (k + 1)) p)))
      = vec4 (I := I) (basis i) (basis (m 0)) (basis i) (basis j) := by
    funext p
    have hplt := p.isLt
    rw [wRoute_val basis k i j m, vec4]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaCurv0 k) (Fin.natAdd (4 + (k + 1)) p)).val = 0 := by
        rw [sigmaCurv0_nat_val]; split_ifs ; omega
      rw [ite_eq_left hcv, ite_eq_left (Fin.ext h0)]
    · rcases eq_or_ne p.val 1 with h1 | h1
      · have hcv : ((sigmaCurv0 k) (Fin.natAdd (4 + (k + 1)) p)).val = 4 := by
          rw [sigmaCurv0_nat_val]; split_ifs <;> omega
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_left (Fin.ext h1)]
        congr 2
        simp only [hcv]; rfl
      · rcases eq_or_ne p.val 2 with h2 | h2
        · have hcv : ((sigmaCurv0 k) (Fin.natAdd (4 + (k + 1)) p)).val = 1 := by
            rw [sigmaCurv0_nat_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1), ite_eq_left (Fin.ext h2)]
        · have hcv : ((sigmaCurv0 k) (Fin.natAdd (4 + (k + 1)) p)).val = 3 := by
            rw [sigmaCurv0_nat_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
            ite_eq_right (Fin.ne_of_val_ne h2)]
  rw [hL, hR]

def tfDiffA (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) →
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  fun a =>
    if a.val = 0 then
      ⟨0, by omega⟩
    else if a.val = 1 then
      ⟨1, by omega⟩
    else if a.val = 2 then
      ⟨4, by omega⟩
    else if a.val = 3 then
      ⟨5 + q.val, by omega⟩
    else if a.val = 4 then
      ⟨2, by omega⟩
    else if a.val = 5 + q.val then
      ⟨3, by omega⟩
    else
      ⟨a.val, by omega⟩

def sigmaDiffA (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) ≃
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  Equiv.ofBijective (tfDiffA k q) (by
    let inv : Fin ((4 + (k + 1)) + 2 * (2 + 0)) →
        Fin (((4 + 1) + (4 + k)) + 2 * 0) := fun a =>
      if a.val = 0 then ⟨0, by omega⟩
      else if a.val = 1 then ⟨1, by omega⟩
      else if a.val = 2 then ⟨4, by omega⟩
      else if a.val = 3 then ⟨5 + q.val, by have := q.isLt; omega⟩
      else if a.val = 4 then ⟨2, by omega⟩
      else if a.val = 5 + q.val then ⟨3, by omega⟩
      else ⟨a.val, by omega⟩
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b hab
      have hleft : Function.LeftInverse inv (tfDiffA k q) := by
        intro x
        have hq0 : 5 + q.val ≠ 0 := by omega
        have hq1 : 5 + q.val ≠ 1 := by omega
        have hq2 : 5 + q.val ≠ 2 := by omega
        have hq3 : 5 + q.val ≠ 3 := by omega
        have hq4 : 5 + q.val ≠ 4 := by omega
        apply Fin.ext
        rcases eq_or_ne x.val 0 with h0 | h0
        · simp [tfDiffA, inv, *]
        rcases eq_or_ne x.val 1 with h1 | h1
        · simp [tfDiffA, inv, *]
        rcases eq_or_ne x.val 2 with h2 | h2
        · simp [tfDiffA, inv, *]
        rcases eq_or_ne x.val 3 with h3 | h3
        · simp [tfDiffA, inv, *]
        rcases eq_or_ne x.val 4 with h4 | h4
        · simp [tfDiffA, inv, *]
        rcases eq_or_ne x.val (5 + q.val) with hq | hq
        · simp [tfDiffA, inv, *]
        · simp [tfDiffA, inv, *]
      exact hleft.injective hab
    · have hA : Fintype.card (Fin (((4 + 1) + (4 + k)) + 2 * 0)) = ((4 + 1) + (4 + k)) + 2 * 0 := Fintype.card_fin _
      have hB : Fintype.card (Fin ((4 + (k + 1)) + 2 * (2 + 0))) = (4 + (k + 1)) + 2 * (2 + 0) := Fintype.card_fin _
      omega)

theorem sigmaDiffA_cast_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + 1)) :
    ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val =
      if p.val = 0 then 0
      else if p.val = 1 then 1
      else if p.val = 2 then 4
      else if p.val = 3 then 5 + q.val
      else 2 := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaDiffA, Equiv.ofBijective_apply, tfDiffA, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega

theorem sigmaDiffA_nat_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + k)) :
    ((sigmaDiffA k q) (Fin.natAdd (4 + 1) p)).val =
      if p.val = q.val then 3 else 5 + p.val := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaDiffA, Equiv.ofBijective_apply, tfDiffA, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem slotdiffStarA
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) (q : Fin (4 + k))
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, (S.metric t).inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (m : Fin (4 + (k + 1)) → Idx) :
    starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaDiffA k q) x
        (fun p => basis (m p)) =
      ∑ e : Idx, ∑ i : Idx,
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 1 x
          (vec5 (I := I) (basis i) (basis i) (basis (m 0)) (basis (m q.succ)) (basis e)) *
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x
          (Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e)) := by
  rw [starBaseProd_eq (I := I) S t (k + 1) 1 k basis horth (sigmaDiffA k q) m]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  have hL :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)))
        = vec5 (I := I) (basis i) (basis i) (basis (m 0)) (basis (m q.succ)) (basis e) := by
    funext p
    rw [wRoute_val basis k i e m, vec5]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val = 0 := by
        rw [sigmaDiffA_cast_val]; split_ifs ; omega
      rw [ite_eq_left hcv, ite_eq_left (Fin.ext h0)]
    · rcases eq_or_ne p.val 1 with h1 | h1
      · have hcv : ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val = 1 := by
          rw [sigmaDiffA_cast_val]; split_ifs <;> omega
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
          ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_left (Fin.ext h1)]
      · rcases eq_or_ne p.val 2 with h2 | h2
        · have hcv : ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val = 4 := by
            rw [sigmaDiffA_cast_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1), ite_eq_left (Fin.ext h2)]
          congr 2
          have hidx :
              ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val - 4 =
                (0 : Fin (4 + (k + 1))).val := by
            rw [hcv]
            norm_num
          exact Fin.ext hidx
        · rcases eq_or_ne p.val 3 with h3 | h3
          · have hcv : ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val = 5 + q.val := by
              rw [sigmaDiffA_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
              ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_left (Fin.ext h3)]
            congr 2
            have hidx :
                ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val - 4 = q.succ.val := by
              rw [hcv, Fin.val_succ]
              omega
            exact Fin.ext hidx
          · have hcv : ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val = 2 := by
              rw [sigmaDiffA_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_right (Fin.ne_of_val_ne h3)]
  have hR :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaDiffA k q) (Fin.natAdd (4 + 1) p)))
        = Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e) := by
    funext p
    rw [wRoute_val basis k i e m, Function.update_apply]
    rcases eq_or_ne p.val q.val with hp | hp
    · have hpq : p = q := Fin.ext hp
      have hcv : ((sigmaDiffA k q) (Fin.natAdd 5 p)).val = 3 := by
        rw [sigmaDiffA_nat_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv, ite_eq_left hpq]
    · have hpq : p ≠ q := by
        intro h
        exact hp (by simp [h])
      have hcv : ((sigmaDiffA k q) (Fin.natAdd 5 p)).val = 5 + p.val := by
        rw [sigmaDiffA_nat_val]; split_ifs <;> omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_right hpq]
      congr 2
      have hidx :
          ((sigmaDiffA k q) (Fin.natAdd (4 + 1) p)).val - 4 = p.succ.val := by
        change ((sigmaDiffA k q) (Fin.natAdd 5 p)).val - 4 = p.succ.val
        rw [hcv, Fin.val_succ]
        omega
      exact Fin.ext hidx
  rw [hL, hR]

def tfDiffB (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 0) + (4 + (k + 1))) + 2 * 0) →
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  fun a =>
    if a.val = 0 then
      ⟨0, by omega⟩
    else if a.val = 1 then
      ⟨4, by omega⟩
    else if a.val = 2 then
      ⟨5 + q.val, by omega⟩
    else if a.val = 3 then
      ⟨2, by omega⟩
    else if a.val = 4 then
      ⟨1, by omega⟩
    else if a.val = 5 + q.val then
      ⟨3, by omega⟩
    else
      ⟨a.val, by omega⟩

def sigmaDiffB (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 0) + (4 + (k + 1))) + 2 * 0) ≃
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  Equiv.ofBijective (tfDiffB k q) (by
    let inv : Fin ((4 + (k + 1)) + 2 * (2 + 0)) →
        Fin (((4 + 0) + (4 + (k + 1))) + 2 * 0) := fun a =>
      if a.val = 0 then ⟨0, by omega⟩
      else if a.val = 1 then ⟨4, by omega⟩
      else if a.val = 2 then ⟨3, by omega⟩
      else if a.val = 3 then ⟨5 + q.val, by have := q.isLt; omega⟩
      else if a.val = 4 then ⟨1, by omega⟩
      else if a.val = 5 + q.val then ⟨2, by omega⟩
      else ⟨a.val, by omega⟩
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b hab
      have hleft : Function.LeftInverse inv (tfDiffB k q) := by
        intro x
        have hq0 : 5 + q.val ≠ 0 := by omega
        have hq1 : 5 + q.val ≠ 1 := by omega
        have hq2 : 5 + q.val ≠ 2 := by omega
        have hq3 : 5 + q.val ≠ 3 := by omega
        have hq4 : 5 + q.val ≠ 4 := by omega
        apply Fin.ext
        rcases eq_or_ne x.val 0 with h0 | h0
        · simp [tfDiffB, inv, *]
        rcases eq_or_ne x.val 1 with h1 | h1
        · simp [tfDiffB, inv, *]
        rcases eq_or_ne x.val 2 with h2 | h2
        · simp [tfDiffB, inv, *]
        rcases eq_or_ne x.val 3 with h3 | h3
        · simp [tfDiffB, inv, *]
        rcases eq_or_ne x.val 4 with h4 | h4
        · simp [tfDiffB, inv, *]
        rcases eq_or_ne x.val (5 + q.val) with hq | hq
        · simp [tfDiffB, inv, *]
        · simp [tfDiffB, inv, *]
      exact hleft.injective hab
    · have hA : Fintype.card (Fin (((4 + 0) + (4 + (k + 1))) + 2 * 0)) = ((4 + 0) + (4 + (k + 1))) + 2 * 0 := Fintype.card_fin _
      have hB : Fintype.card (Fin ((4 + (k + 1)) + 2 * (2 + 0))) = (4 + (k + 1)) + 2 * (2 + 0) := Fintype.card_fin _
      omega)

theorem sigmaDiffB_cast_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + 0)) :
    ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)).val =
      if p.val = 0 then 0
      else if p.val = 1 then 4
      else if p.val = 2 then 5 + q.val
      else 2 := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaDiffB, Equiv.ofBijective_apply, tfDiffB, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega

theorem sigmaDiffB_nat_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + (k + 1))) :
    ((sigmaDiffB k q) (Fin.natAdd (4 + 0) p)).val =
      if p.val = 0 then 1
      else if p.val = q.val + 1 then 3
      else 4 + p.val := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaDiffB, Equiv.ofBijective_apply, tfDiffB, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem slotdiffStarB_left_route {Idx : Type*} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x)) (k : ℕ) (q : Fin (4 + k))
    (i e : Idx) (m : Fin (4 + (k + 1)) → Idx) :
    (fun p : Fin (4 + 0) => metricTraceInput (I := I) (basis i) (basis i)
      (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
      ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p))) =
      vec4 (I := I) (basis i) (basis (m 0)) (basis (m q.succ)) (basis e) := by
  funext p
  rw [wRoute_val basis k i e m, vec4]
  rcases eq_or_ne p.val 0 with h0 | h0
  · have hcv : ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)).val = 0 := by
      rw [sigmaDiffB_cast_val]; split_ifs ; omega
    rw [ite_eq_left hcv, ite_eq_left (Fin.ext h0)]
  · rcases eq_or_ne p.val 1 with h1 | h1
    · have hcv : ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)).val = 4 := by
        rw [sigmaDiffB_cast_val]; split_ifs <;> omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_left (Fin.ext h1)]
      congr 2
      have hidx :
          ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)).val - 4 =
            (0 : Fin (4 + (k + 1))).val := by
        rw [hcv]
        norm_num
      exact Fin.ext hidx
    · rcases eq_or_ne p.val 2 with h2 | h2
      · have hcv : ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)).val = 5 + q.val := by
          rw [sigmaDiffB_cast_val]; split_ifs <;> omega
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1), ite_eq_left (Fin.ext h2)]
        congr 2
        have hidx :
            ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)).val - 4 = q.succ.val := by
          rw [hcv, Fin.val_succ]
          omega
        exact Fin.ext hidx
      · have hcv : ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)).val = 2 := by
          rw [sigmaDiffB_cast_val]; split_ifs <;> omega
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
          ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
          ite_eq_right (Fin.ne_of_val_ne h2)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem slotdiffStarB_right_route {Idx : Type*} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x)) (k : ℕ) (q : Fin (4 + k))
    (i e : Idx) (m : Fin (4 + (k + 1)) → Idx) :
    (fun p : Fin (4 + (k + 1)) => metricTraceInput (I := I) (basis i) (basis i)
      (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
      ((sigmaDiffB k q) (Fin.natAdd (4 + 0) p))) =
      Fin.cons (basis i)
        (Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e)) := by
  funext p
  refine Fin.cases ?_ (fun p => ?_) p
  · have hs : (sigmaDiffB k q) (Fin.natAdd (4 + 0) 0) = ⟨1, by omega⟩ := by
      apply Fin.ext
      simpa using sigmaDiffB_nat_val k q 0
    rw [hs]
    simp [wRoute_val]
  · by_cases hpq : p = q
    · subst p
      have hs : (sigmaDiffB k q) (Fin.natAdd (4 + 0) q.succ) = ⟨3, by omega⟩ := by
        apply Fin.ext
        simpa [Fin.val_succ] using sigmaDiffB_nat_val k q q.succ
      rw [hs]
      simp [wRoute_val]
    · have hpv : p.val ≠ q.val := fun h => hpq (Fin.ext h)
      have hplt : p.val < 4 + k := p.isLt
      have hs : (sigmaDiffB k q) (Fin.natAdd (4 + 0) p.succ) =
          ⟨5 + p.val, by omega⟩ := by
        apply Fin.ext
        simpa [Fin.val_succ, hpv, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using sigmaDiffB_nat_val k q p.succ
      have h0 : 5 + p.val ≠ 0 := by omega
      have h1 : 5 + p.val ≠ 1 := by omega
      have h2 : 5 + p.val ≠ 2 := by omega
      have h3 : 5 + p.val ≠ 3 := by omega
      rw [hs]
      simp only [Nat.add_zero, Nat.reduceMul, Nat.add_eq, wRoute_val, Nat.add_eq_zero_iff,
        OfNat.ofNat_ne_zero, Fin.val_eq_zero_iff, false_and, ↓reduceIte, h1, h2, h3,
        Fin.cons_succ, ne_eq, hpq, not_false_eq_true, Function.update_of_ne]
      congr 2
      apply Fin.ext
      simp only [Fin.val_succ]
      omega

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem slotdiffStarB
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) (q : Fin (4 + k))
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, (S.metric t).inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (m : Fin (4 + (k + 1)) → Idx) :
    starBaseField (I := I) S t (k + 1) 0 (k + 1) 0 (sigmaDiffB k q) x
        (fun p => basis (m p)) =
      ∑ e : Idx, ∑ i : Idx,
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 0 x
          (vec4 (I := I) (basis i) (basis (m 0)) (basis (m q.succ)) (basis e)) *
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t (k + 1) x
          (Fin.cons (basis i)
            (Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e))) := by
  rw [starBaseProd_eq (I := I) S t (k + 1) 0 (k + 1) basis horth (sigmaDiffB k q) m]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  rw [slotdiffStarB_left_route basis k q i e m, slotdiffStarB_right_route basis k q i e m]

def tfRic1 (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) →
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  fun a =>
    if a.val = 0 then ⟨4, by omega⟩
    else if a.val = 1 then ⟨0, by omega⟩
    else if a.val = 2 then ⟨5 + q.val, by omega⟩
    else if a.val = 3 then ⟨2, by omega⟩
    else if a.val = 4 then ⟨1, by omega⟩
    else if a.val = 5 + q.val then ⟨3, by omega⟩
    else ⟨a.val, by omega⟩

def sigmaRic1 (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) ≃
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  Equiv.ofBijective (tfRic1 k q) (by
    let inv : Fin ((4 + (k + 1)) + 2 * (2 + 0)) →
        Fin (((4 + 1) + (4 + k)) + 2 * 0) := fun a =>
      if a.val = 0 then ⟨1, by omega⟩
      else if a.val = 1 then ⟨4, by omega⟩
      else if a.val = 2 then ⟨3, by omega⟩
      else if a.val = 3 then ⟨5 + q.val, by have := q.isLt; omega⟩
      else if a.val = 4 then ⟨0, by omega⟩
      else if a.val = 5 + q.val then ⟨2, by omega⟩
      else ⟨a.val, by omega⟩
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b hab
      have hleft : Function.LeftInverse inv (tfRic1 k q) := by
        intro x
        have hq0 : 5 + q.val ≠ 0 := by omega
        have hq1 : 5 + q.val ≠ 1 := by omega
        have hq2 : 5 + q.val ≠ 2 := by omega
        have hq3 : 5 + q.val ≠ 3 := by omega
        have hq4 : 5 + q.val ≠ 4 := by omega
        apply Fin.ext
        rcases eq_or_ne x.val 0 with h0 | h0
        · simp [tfRic1, inv, *]
        rcases eq_or_ne x.val 1 with h1 | h1
        · simp [tfRic1, inv, *]
        rcases eq_or_ne x.val 2 with h2 | h2
        · simp [tfRic1, inv, *]
        rcases eq_or_ne x.val 3 with h3 | h3
        · simp [tfRic1, inv, *]
        rcases eq_or_ne x.val 4 with h4 | h4
        · simp [tfRic1, inv, *]
        rcases eq_or_ne x.val (5 + q.val) with hq | hq
        · simp [tfRic1, inv, *]
        · simp [tfRic1, inv, *]
      exact hleft.injective hab
    · have hA : Fintype.card (Fin (((4 + 1) + (4 + k)) + 2 * 0)) = ((4 + 1) + (4 + k)) + 2 * 0 := Fintype.card_fin _
      have hB : Fintype.card (Fin ((4 + (k + 1)) + 2 * (2 + 0))) = (4 + (k + 1)) + 2 * (2 + 0) := Fintype.card_fin _
      omega)

theorem sigmaRic1_cast_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + 1)) :
    ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val =
      if p.val = 0 then 4
      else if p.val = 1 then 0
      else if p.val = 2 then 5 + q.val
      else if p.val = 3 then 2
      else 1 := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaRic1, Equiv.ofBijective_apply, tfRic1, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega

theorem sigmaRic1_nat_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + k)) :
    ((sigmaRic1 k q) (Fin.natAdd (4 + 1) p)).val =
      if p.val = q.val then 3 else 5 + p.val := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaRic1, Equiv.ofBijective_apply, tfRic1, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem slotRic1
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) (q : Fin (4 + k))
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, (S.metric t).inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (m : Fin (4 + (k + 1)) → Idx) :
    starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q) x
        (fun p => basis (m p)) =
      ∑ e : Idx, ∑ i : Idx,
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 1 x
          (vec5 (I := I) (basis (m 0)) (basis i) (basis (m q.succ)) (basis e) (basis i)) *
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x
          (Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e)) := by
  rw [starBaseProd_eq (I := I) S t (k + 1) 1 k basis horth (sigmaRic1 k q) m]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  have hL :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)))
        = vec5 (I := I) (basis (m 0)) (basis i) (basis (m q.succ)) (basis e) (basis i) := by
    funext p
    rw [wRoute_val basis k i e m, vec5]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val = 4 := by
        rw [sigmaRic1_cast_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left (Fin.ext h0)]
      congr 2
      have hidx :
          ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val - 4 =
            (0 : Fin (4 + (k + 1))).val := by
        rw [hcv]; norm_num
      exact Fin.ext hidx
    · rcases eq_or_ne p.val 1 with h1 | h1
      · have hcv : ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val = 0 := by
          rw [sigmaRic1_cast_val]; split_ifs <;> omega
        rw [ite_eq_left hcv, ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_left (Fin.ext h1)]
      · rcases eq_or_ne p.val 2 with h2 | h2
        · have hcv : ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val = 5 + q.val := by
            rw [sigmaRic1_cast_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1), ite_eq_left (Fin.ext h2)]
          congr 2
          have hidx :
              ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val - 4 = q.succ.val := by
            rw [hcv, Fin.val_succ]; omega
          exact Fin.ext hidx
        · rcases eq_or_ne p.val 3 with h3 | h3
          · have hcv : ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val = 2 := by
              rw [sigmaRic1_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_left (Fin.ext h3)]
          · have hcv : ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val = 1 := by
              rw [sigmaRic1_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_right (Fin.ne_of_val_ne h3)]
  have hR :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaRic1 k q) (Fin.natAdd (4 + 1) p)))
        = Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e) := by
    funext p
    rw [wRoute_val basis k i e m, Function.update_apply]
    rcases eq_or_ne p.val q.val with hp | hp
    · have hpq : p = q := Fin.ext hp
      have hcv : ((sigmaRic1 k q) (Fin.natAdd 5 p)).val = 3 := by
        rw [sigmaRic1_nat_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv, ite_eq_left hpq]
    · have hpq : p ≠ q := by
        intro h
        exact hp (by simp [h])
      have hcv : ((sigmaRic1 k q) (Fin.natAdd 5 p)).val = 5 + p.val := by
        rw [sigmaRic1_nat_val]; split_ifs <;> omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_right hpq]
      congr 2
      have hidx :
          ((sigmaRic1 k q) (Fin.natAdd (4 + 1) p)).val - 4 = p.succ.val := by
        change ((sigmaRic1 k q) (Fin.natAdd 5 p)).val - 4 = p.succ.val
        rw [hcv, Fin.val_succ]; omega
      exact Fin.ext hidx
  rw [hL, hR]

def tfRic2 (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) →
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  fun a =>
    if a.val = 0 then ⟨5 + q.val, by omega⟩
    else if a.val = 1 then ⟨0, by omega⟩
    else if a.val = 2 then ⟨4, by omega⟩
    else if a.val = 3 then ⟨2, by omega⟩
    else if a.val = 4 then ⟨1, by omega⟩
    else if a.val = 5 + q.val then ⟨3, by omega⟩
    else ⟨a.val, by omega⟩

def sigmaRic2 (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) ≃
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  Equiv.ofBijective (tfRic2 k q) (by
    let inv : Fin ((4 + (k + 1)) + 2 * (2 + 0)) →
        Fin (((4 + 1) + (4 + k)) + 2 * 0) := fun a =>
      if a.val = 0 then ⟨1, by omega⟩
      else if a.val = 1 then ⟨4, by omega⟩
      else if a.val = 2 then ⟨3, by omega⟩
      else if a.val = 3 then ⟨5 + q.val, by have := q.isLt; omega⟩
      else if a.val = 4 then ⟨2, by omega⟩
      else if a.val = 5 + q.val then ⟨0, by omega⟩
      else ⟨a.val, by omega⟩
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b hab
      have hleft : Function.LeftInverse inv (tfRic2 k q) := by
        intro x
        have hq0 : 5 + q.val ≠ 0 := by omega
        have hq1 : 5 + q.val ≠ 1 := by omega
        have hq2 : 5 + q.val ≠ 2 := by omega
        have hq3 : 5 + q.val ≠ 3 := by omega
        have hq4 : 5 + q.val ≠ 4 := by omega
        apply Fin.ext
        rcases eq_or_ne x.val 0 with h0 | h0
        · simp [tfRic2, inv, *]
        rcases eq_or_ne x.val 1 with h1 | h1
        · simp [tfRic2, inv, *]
        rcases eq_or_ne x.val 2 with h2 | h2
        · simp [tfRic2, inv, *]
        rcases eq_or_ne x.val 3 with h3 | h3
        · simp [tfRic2, inv, *]
        rcases eq_or_ne x.val 4 with h4 | h4
        · simp [tfRic2, inv, *]
        rcases eq_or_ne x.val (5 + q.val) with hq | hq
        · simp [tfRic2, inv, *]
        · simp [tfRic2, inv, *]
      exact hleft.injective hab
    · have hA : Fintype.card (Fin (((4 + 1) + (4 + k)) + 2 * 0)) = ((4 + 1) + (4 + k)) + 2 * 0 := Fintype.card_fin _
      have hB : Fintype.card (Fin ((4 + (k + 1)) + 2 * (2 + 0))) = (4 + (k + 1)) + 2 * (2 + 0) := Fintype.card_fin _
      omega)

theorem sigmaRic2_cast_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + 1)) :
    ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val =
      if p.val = 0 then 5 + q.val
      else if p.val = 1 then 0
      else if p.val = 2 then 4
      else if p.val = 3 then 2
      else 1 := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaRic2, Equiv.ofBijective_apply, tfRic2, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega

theorem sigmaRic2_nat_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + k)) :
    ((sigmaRic2 k q) (Fin.natAdd (4 + 1) p)).val =
      if p.val = q.val then 3 else 5 + p.val := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaRic2, Equiv.ofBijective_apply, tfRic2, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem slotRic2
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) (q : Fin (4 + k))
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, (S.metric t).inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (m : Fin (4 + (k + 1)) → Idx) :
    starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q) x
        (fun p => basis (m p)) =
      ∑ e : Idx, ∑ i : Idx,
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 1 x
          (vec5 (I := I) (basis (m q.succ)) (basis i) (basis (m 0)) (basis e) (basis i)) *
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x
          (Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e)) := by
  rw [starBaseProd_eq (I := I) S t (k + 1) 1 k basis horth (sigmaRic2 k q) m]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  have hL :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)))
        = vec5 (I := I) (basis (m q.succ)) (basis i) (basis (m 0)) (basis e) (basis i) := by
    funext p
    rw [wRoute_val basis k i e m, vec5]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val = 5 + q.val := by
        rw [sigmaRic2_cast_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left (Fin.ext h0)]
      congr 2
      have hidx :
          ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val - 4 = q.succ.val := by
        rw [hcv, Fin.val_succ]; omega
      exact Fin.ext hidx
    · rcases eq_or_ne p.val 1 with h1 | h1
      · have hcv : ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val = 0 := by
          rw [sigmaRic2_cast_val]; split_ifs <;> omega
        rw [ite_eq_left hcv, ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_left (Fin.ext h1)]
      · rcases eq_or_ne p.val 2 with h2 | h2
        · have hcv : ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val = 4 := by
            rw [sigmaRic2_cast_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1), ite_eq_left (Fin.ext h2)]
          congr 2
          have hidx :
              ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val - 4 =
                (0 : Fin (4 + (k + 1))).val := by
            rw [hcv]; norm_num
          exact Fin.ext hidx
        · rcases eq_or_ne p.val 3 with h3 | h3
          · have hcv : ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val = 2 := by
              rw [sigmaRic2_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_left (Fin.ext h3)]
          · have hcv : ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val = 1 := by
              rw [sigmaRic2_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_right (Fin.ne_of_val_ne h3)]
  have hR :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaRic2 k q) (Fin.natAdd (4 + 1) p)))
        = Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e) := by
    funext p
    rw [wRoute_val basis k i e m, Function.update_apply]
    rcases eq_or_ne p.val q.val with hp | hp
    · have hpq : p = q := Fin.ext hp
      have hcv : ((sigmaRic2 k q) (Fin.natAdd 5 p)).val = 3 := by
        rw [sigmaRic2_nat_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv, ite_eq_left hpq]
    · have hpq : p ≠ q := by
        intro h
        exact hp (by simp [h])
      have hcv : ((sigmaRic2 k q) (Fin.natAdd 5 p)).val = 5 + p.val := by
        rw [sigmaRic2_nat_val]; split_ifs <;> omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_right hpq]
      congr 2
      have hidx :
          ((sigmaRic2 k q) (Fin.natAdd (4 + 1) p)).val - 4 = p.succ.val := by
        change ((sigmaRic2 k q) (Fin.natAdd 5 p)).val - 4 = p.succ.val
        rw [hcv, Fin.val_succ]; omega
      exact Fin.ext hidx
  rw [hL, hR]

def tfRic3 (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) →
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  fun a =>
    if a.val = 0 then ⟨2, by omega⟩
    else if a.val = 1 then ⟨0, by omega⟩
    else if a.val = 2 then ⟨4, by omega⟩
    else if a.val = 3 then ⟨5 + q.val, by omega⟩
    else if a.val = 4 then ⟨1, by omega⟩
    else if a.val = 5 + q.val then ⟨3, by omega⟩
    else ⟨a.val, by omega⟩

def sigmaRic3 (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) ≃
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  Equiv.ofBijective (tfRic3 k q) (by
    let inv : Fin ((4 + (k + 1)) + 2 * (2 + 0)) →
        Fin (((4 + 1) + (4 + k)) + 2 * 0) := fun a =>
      if a.val = 0 then ⟨1, by omega⟩
      else if a.val = 1 then ⟨4, by omega⟩
      else if a.val = 2 then ⟨0, by omega⟩
      else if a.val = 3 then ⟨5 + q.val, by have := q.isLt; omega⟩
      else if a.val = 4 then ⟨2, by omega⟩
      else if a.val = 5 + q.val then ⟨3, by omega⟩
      else ⟨a.val, by omega⟩
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b hab
      have hleft : Function.LeftInverse inv (tfRic3 k q) := by
        intro x
        have hq0 : 5 + q.val ≠ 0 := by omega
        have hq1 : 5 + q.val ≠ 1 := by omega
        have hq2 : 5 + q.val ≠ 2 := by omega
        have hq3 : 5 + q.val ≠ 3 := by omega
        have hq4 : 5 + q.val ≠ 4 := by omega
        apply Fin.ext
        rcases eq_or_ne x.val 0 with h0 | h0
        · simp [tfRic3, inv, *]
        rcases eq_or_ne x.val 1 with h1 | h1
        · simp [tfRic3, inv, *]
        rcases eq_or_ne x.val 2 with h2 | h2
        · simp [tfRic3, inv, *]
        rcases eq_or_ne x.val 3 with h3 | h3
        · simp [tfRic3, inv, *]
        rcases eq_or_ne x.val 4 with h4 | h4
        · simp [tfRic3, inv, *]
        rcases eq_or_ne x.val (5 + q.val) with hq | hq
        · simp [tfRic3, inv, *]
        · simp [tfRic3, inv, *]
      exact hleft.injective hab
    · have hA : Fintype.card (Fin (((4 + 1) + (4 + k)) + 2 * 0)) = ((4 + 1) + (4 + k)) + 2 * 0 := Fintype.card_fin _
      have hB : Fintype.card (Fin ((4 + (k + 1)) + 2 * (2 + 0))) = (4 + (k + 1)) + 2 * (2 + 0) := Fintype.card_fin _
      omega)

theorem sigmaRic3_cast_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + 1)) :
    ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val =
      if p.val = 0 then 2
      else if p.val = 1 then 0
      else if p.val = 2 then 4
      else if p.val = 3 then 5 + q.val
      else 1 := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaRic3, Equiv.ofBijective_apply, tfRic3, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega

theorem sigmaRic3_nat_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + k)) :
    ((sigmaRic3 k q) (Fin.natAdd (4 + 1) p)).val =
      if p.val = q.val then 3 else 5 + p.val := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaRic3, Equiv.ofBijective_apply, tfRic3, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem slotRic3
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) (q : Fin (4 + k))
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, (S.metric t).inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (m : Fin (4 + (k + 1)) → Idx) :
    starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q) x
        (fun p => basis (m p)) =
      ∑ e : Idx, ∑ i : Idx,
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 1 x
          (vec5 (I := I) (basis e) (basis i) (basis (m 0)) (basis (m q.succ)) (basis i)) *
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x
          (Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e)) := by
  rw [starBaseProd_eq (I := I) S t (k + 1) 1 k basis horth (sigmaRic3 k q) m]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  have hL :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)))
        = vec5 (I := I) (basis e) (basis i) (basis (m 0)) (basis (m q.succ)) (basis i) := by
    funext p
    rw [wRoute_val basis k i e m, vec5]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val = 2 := by
        rw [sigmaRic3_cast_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
        ite_eq_left (Fin.ext h0)]
    · rcases eq_or_ne p.val 1 with h1 | h1
      · have hcv : ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val = 0 := by
          rw [sigmaRic3_cast_val]; split_ifs <;> omega
        rw [ite_eq_left hcv, ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_left (Fin.ext h1)]
      · rcases eq_or_ne p.val 2 with h2 | h2
        · have hcv : ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val = 4 := by
            rw [sigmaRic3_cast_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1), ite_eq_left (Fin.ext h2)]
          congr 2
          have hidx :
              ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val - 4 =
                (0 : Fin (4 + (k + 1))).val := by
            rw [hcv]; norm_num
          exact Fin.ext hidx
        · rcases eq_or_ne p.val 3 with h3 | h3
          · have hcv : ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val = 5 + q.val := by
              rw [sigmaRic3_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
              ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_left (Fin.ext h3)]
            congr 2
            have hidx :
                ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val - 4 = q.succ.val := by
              rw [hcv, Fin.val_succ]; omega
            exact Fin.ext hidx
          · have hcv : ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val = 1 := by
              rw [sigmaRic3_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_right (Fin.ne_of_val_ne h3)]
  have hR :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaRic3 k q) (Fin.natAdd (4 + 1) p)))
        = Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e) := by
    funext p
    rw [wRoute_val basis k i e m, Function.update_apply]
    rcases eq_or_ne p.val q.val with hp | hp
    · have hpq : p = q := Fin.ext hp
      have hcv : ((sigmaRic3 k q) (Fin.natAdd 5 p)).val = 3 := by
        rw [sigmaRic3_nat_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv, ite_eq_left hpq]
    · have hpq : p ≠ q := by
        intro h
        exact hp (by simp [h])
      have hcv : ((sigmaRic3 k q) (Fin.natAdd 5 p)).val = 5 + p.val := by
        rw [sigmaRic3_nat_val]; split_ifs <;> omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_right hpq]
      congr 2
      have hidx :
          ((sigmaRic3 k q) (Fin.natAdd (4 + 1) p)).val - 4 = p.succ.val := by
        change ((sigmaRic3 k q) (Fin.natAdd 5 p)).val - 4 = p.succ.val
        rw [hcv, Fin.val_succ]; omega
      exact Fin.ext hidx
  rw [hL, hR]

end DifferentialGeometry.RicciFlow
