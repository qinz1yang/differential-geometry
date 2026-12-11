module

public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.ProductDerivative
public import DifferentialGeometry.Geometry.Metric.CovariantTimeTrace
public import DifferentialGeometry.Geometry.Metric.CovariantTimeRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.ResidualExpression
public import DifferentialGeometry.Geometry.Neck.RicciActionExpression
import all DifferentialGeometry.Geometry.Metric.CovariantTimeDerivative

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open Bundle.continuousMultilinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.RicciFlow

private theorem slot_cast_zero (s : ℕ) (q : Fin s) :
    DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q (Fin.castAdd s (0 : Fin 2)) = q.succ.succ := by
  have hc : finCongr (Nat.add_comm 2 s) (Fin.castAdd s (0 : Fin 2)) = 0 := by
    apply Fin.ext
    rfl
  simp only [DifferentialGeometry.Geometry.Neck.ricciSlotPermutation, Equiv.trans_apply, hc, Equiv.swap_apply_left]

private theorem slot_cast_one (s : ℕ) (q : Fin s) :
    DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q (Fin.castAdd s (1 : Fin 2)) = 1 := by
  have hc : finCongr (Nat.add_comm 2 s) (Fin.castAdd s (1 : Fin 2)) = 1 := by
    apply Fin.ext
    rfl
  have h10 : (1 : Fin (s + 2)) ≠ 0 := by
    intro h
    have he := Fin.val_eq_of_eq h
    simp only [Fin.val_one, Fin.val_zero] at he
    omega
  have h1q : (1 : Fin (s + 2)) ≠ q.succ.succ := by
    intro h
    have he := Fin.val_eq_of_eq h
    simp only [Fin.val_one, Fin.val_succ] at he
    omega
  simp only [DifferentialGeometry.Geometry.Neck.ricciSlotPermutation, Equiv.trans_apply, hc,
    Equiv.swap_apply_of_ne_of_ne h10 h1q]

private theorem cast_nat_slot (s : ℕ) (a : Fin s) :
    finCongr (Nat.add_comm 2 s) (Fin.natAdd 2 a) = a.succ.succ := by
  apply Fin.ext
  simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
  omega

private theorem slot_nat_self (s : ℕ) (q : Fin s) :
    DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q (Fin.natAdd 2 q) = 0 := by
  simp only [DifferentialGeometry.Geometry.Neck.ricciSlotPermutation, Equiv.trans_apply, cast_nat_slot, Equiv.swap_apply_right]

private theorem slot_nat_ne (s : ℕ) (q a : Fin s) (ha : a ≠ q) :
    DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q (Fin.natAdd 2 a) = a.succ.succ := by
  have ha0 : a.succ.succ ≠ (0 : Fin (s + 2)) := by
    intro h
    have he := Fin.val_eq_of_eq h
    simp only [Fin.val_zero, Fin.val_succ] at he
    omega
  have haq : a.succ.succ ≠ q.succ.succ := by
    intro h
    apply ha
    apply Fin.ext
    have he := Fin.val_eq_of_eq h
    simp only [Fin.val_succ] at he
    omega
  simp only [DifferentialGeometry.Geometry.Neck.ricciSlotPermutation, Equiv.trans_apply, cast_nat_slot,
    Equiv.swap_apply_of_ne_of_ne ha0 haq]

private theorem slot_left {V : Type*} (s : ℕ) (q : Fin s) (u w : V) (v : Fin s → V) :
    ((Fin.cons u (Fin.cons w v)) ∘ DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q) ∘ Fin.castAdd s = ![v q, w] := by
  let f : Fin (s + 2) → V := Fin.cons u (Fin.cons w v)
  funext a
  fin_cases a
  · change f (DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q (Fin.castAdd s (0 : Fin 2))) = v q
    rw [slot_cast_zero]
    rfl
  · change f (DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q (Fin.castAdd s (1 : Fin 2))) = w
    rw [slot_cast_one]
    rfl

private theorem slot_right {V : Type*} (s : ℕ) (q : Fin s) (u w : V) (v : Fin s → V) :
    ((Fin.cons u (Fin.cons w v)) ∘ DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q) ∘ Fin.natAdd 2 = Function.update v q u := by
  funext a
  by_cases ha : a = q
  · subst a
    simp only [Function.comp_apply, slot_nat_self, Fin.cons_zero, Function.update_self]
  · simp only [Function.comp_apply, slot_nat_ne s q a ha, Fin.cons_succ, Function.update_of_ne ha]

def _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.timeLeaf (k : ℕ) : DifferentialGeometry.Geometry.Neck.CurvatureExpression (4 + k) :=
  .add (.add (.trace (.curvature (k + 2))) (DifferentialGeometry.Geometry.Neck.CurvatureExpression.residual k)) (.ricciAction (.curvature k))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompleteSpace E]

theorem _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_ricci
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M) :
    DifferentialGeometry.Geometry.Neck.CurvatureExpression.ricci.eval S t x = metricRicciAt (S.metric t) x := by
  have h := DifferentialGeometry.Geometry.Curvature.Metric.levi_civita_ricci_section_eq_riemann_trace (S.metric t)
  have hp := congrArg (fun F : Tensor02Section (I := I) (M := M) => F x) h
  exact hp.symm

variable [BoundarylessManifold I M]

private theorem trace_slot_component {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} {x : M} (g : SmoothRiemannianMetric I M) (T : Tensor0SSpace s I x)
    (basis : Module.Basis ι ℝ (TangentSpace I x)) (B : ι → ι → ℝ)
    (hB : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis g x basis B) (q : Fin s) (m : Fin s → ι) :
    Coordinates.component0S basis (metricTraceFirstTwo0STensor g
      ((productFun (F := E) (E := TangentSpace I) (metricRicciAt g x) T :
        Tensor0SSpace (2 + s) I x).domDomCongr (DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q))) m =
      ∑ i : ι, ∑ j : ι, B i j * ricciTensor g x (basis (m q)) (basis j) *
        Coordinates.component0S basis T (Function.update m q i) := by
  let R : Tensor0SSpace 2 I x := metricRicciAt g x
  let P : Tensor0SSpace (2 + s) I x := productFun (F := E) (E := TangentSpace I) R T
  let Q : Tensor0SSpace (s + 2) I x := P.domDomCongr (DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q)
  have hQ (v : Fin (s + 2) → TangentSpace I x) : Q v = P (v ∘ DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q) :=
    Tensor0SSpace.domDomCongr_apply (DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q) P v
  have hP (v : Fin (2 + s) → TangentSpace I x) :
      P v = R (v ∘ Fin.castAdd s) * T (v ∘ Fin.natAdd 2) := product_fun_apply R T v
  have hR (u w : TangentSpace I x) : R ![u, w] = ricciTensor g x u w := by
    have hv : ![u, w] = vec2 u w := by
      funext a
      fin_cases a <;> rfl
    exact (congrArg R hv).trans (metricRicciAt_apply_eq_ricciTensor g x u w)
  change Coordinates.component0S basis (metricTraceFirstTwo0STensor g Q) m = _
  rw [Coordinates.component0S_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g basis B hB]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change B i j * Q (Fin.cons (basis i) (Fin.cons (basis j) (fun a => basis (m a)))) = _
  rw [hQ, hP, slot_left, slot_right, hR]
  have hu : Function.update (fun a => basis (m a)) q (basis i) =
      (fun a => basis (Function.update m q i a)) := by
    funext a
    by_cases ha : a = q
    · subst a
      simp only [Function.update_self]
    · simp only [Function.update_of_ne ha]
  rw [hu, Coordinates.component0S_apply]
  ring

theorem _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_ricciAction
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) {s : ℕ} (A : DifferentialGeometry.Geometry.Neck.CurvatureExpression s) (x : M) :
    A.ricciAction.eval S t x = DifferentialGeometry.Geometry.Metric.ricciTimeCorrection (S.metric t) (A.eval S t x) := by
  classical
  let g := S.metric t
  let T := A.eval S t x
  let basis := Module.finBasis ℝ (TangentSpace I x)
  let B := DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric g x basis
  have hB : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis g x basis B := DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse g x basis
  let F (q : Fin s) : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) s :=
    (DifferentialGeometry.Geometry.Neck.CurvatureExpression.trace (.perm (DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q) (.product DifferentialGeometry.Geometry.Neck.CurvatureExpression.ricci A))).eval S t
  let ev : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) s →+
      Tensor0SSpace s I x :=
    { toFun := fun U => U x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsum : A.ricciAction.eval S t x = ∑ q : Fin s, F q x := by
    have hh := congrArg (fun U : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := ∞) s => U x) (DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_sumFin S t s (fun q =>
        DifferentialGeometry.Geometry.Neck.CurvatureExpression.trace (.perm (DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q) (.product DifferentialGeometry.Geometry.Neck.CurvatureExpression.ricci A))))
    exact hh.trans (map_sum ev F Finset.univ)
  have hF (q : Fin s) : F q x = metricTraceFirstTwo0STensor g
      ((productFun (F := E) (E := TangentSpace I) (metricRicciAt g x) T :
        Tensor0SSpace (2 + s) I x).domDomCongr (DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q)) := by
    exact congrArg (fun U : Tensor0SSpace 2 I x => metricTraceFirstTwo0STensor g
      ((productFun (F := E) (E := TangentSpace I) U T : Tensor0SSpace (2 + s) I x).domDomCongr
        (DifferentialGeometry.Geometry.Neck.ricciSlotPermutation s q))) (DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_ricci S t x)
  apply Coordinates.ext0S_basis basis
  intro m
  have hcomp (q : Fin s) : Coordinates.component0S basis (F q x) m =
      ∑ i, ∑ j, B i j * ricciTensor g x (basis (m q)) (basis j) *
        Coordinates.component0S basis T (Function.update m q i) :=
    (congrArg (fun U : Tensor0SSpace s I x => Coordinates.component0S basis U m) (hF q)).trans
      (trace_slot_component g T basis B hB q m)
  calc Coordinates.component0S basis (A.ricciAction.eval S t x) m
      = ∑ q : Fin s, Coordinates.component0S basis (F q x) m := by
        rw [hsum, Coordinates.component0S_apply, sum_apply Finset.univ]
        rfl
    _ = ∑ q : Fin s, ∑ i, ∑ j, B i j * ricciTensor g x (basis (m q)) (basis j) *
        Coordinates.component0S basis T (Function.update m q i) := Finset.sum_congr rfl fun q _ => hcomp q
    _ = Coordinates.component0S basis (DifferentialGeometry.Geometry.Metric.ricciTimeCorrection g T) m := by
      rw [DifferentialGeometry.Geometry.Metric.ricciTimeCorrection_component_in_basis g T basis B hB]
      simp only [Finset.sum_mul]

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

theorem covariantTimeDerivWithin_curvature_timeLeaf {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (k : ℕ) (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M) :
    DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin S.metric (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S r k x) D.carrier (t : ℝ) =
      (DifferentialGeometry.Geometry.Neck.CurvatureExpression.timeLeaf k).eval S (t : ℝ) x := by
  have he : (DifferentialGeometry.Geometry.Neck.CurvatureExpression.timeLeaf k).eval S (t : ℝ) x =
      metricTraceFirstTwo0STensor (S.metric (t : ℝ))
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) (k + 2) x) + (DifferentialGeometry.Geometry.Neck.CurvatureExpression.residual k).eval S (t : ℝ) x +
      DifferentialGeometry.Geometry.Metric.ricciTimeCorrection (S.metric (t : ℝ)) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) k x) := by
    change metricTraceFirstTwo0STensor (S.metric (t : ℝ))
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) (k + 2) x) + (DifferentialGeometry.Geometry.Neck.CurvatureExpression.residual k).eval S (t : ℝ) x +
      (DifferentialGeometry.Geometry.Neck.CurvatureExpression.curvature k).ricciAction.eval S (t : ℝ) x = _
    exact congrArg (fun U : Tensor0SSpace (4 + k) I x =>
      metricTraceFirstTwo0STensor (S.metric (t : ℝ))
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) (k + 2) x) + (DifferentialGeometry.Geometry.Neck.CurvatureExpression.residual k).eval S (t : ℝ) x + U)
      (DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_ricciAction S (t : ℝ) (DifferentialGeometry.Geometry.Neck.CurvatureExpression.curvature k) x)
  exact (covariantTimeDerivWithin_curvature_fixed_expression S hS k t x).trans he.symm
end DifferentialGeometry.RicciFlow
end
end

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow Bundle.continuousMultilinearMap
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow

def _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.timeDerivative : {s : ℕ} → DifferentialGeometry.Geometry.Neck.CurvatureExpression s → DifferentialGeometry.Geometry.Neck.CurvatureExpression s
  | _, .curvature k => DifferentialGeometry.Geometry.Neck.CurvatureExpression.timeLeaf k
  | _, .zero s => .zero s
  | _, .add A B => .add A.timeDerivative B.timeDerivative
  | _, .smul c A => .smul c A.timeDerivative
  | _, .product A B => .add (.product A.timeDerivative B) (.product A B.timeDerivative)
  | _, .perm e A => .perm e A.timeDerivative
  | _, .trace A => .trace A.timeDerivative

def _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.timeIter {s : ℕ} (A : DifferentialGeometry.Geometry.Neck.CurvatureExpression s) : ℕ → DifferentialGeometry.Geometry.Neck.CurvatureExpression s
  | 0 => A
  | b + 1 => (A.timeIter b).timeDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompleteSpace E] [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

theorem _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_differentiableWithinAt {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) {s : ℕ} (A : DifferentialGeometry.Geometry.Neck.CurvatureExpression s) (x : M) :
    DifferentiableWithinAt ℝ (fun r => A.eval S r x) D.carrier (t : ℝ) := by
  have jet {q : ℕ} (F : ℝ → Tensor0SSpace q I x)
      (hF : DifferentiableWithinAt ℝ F D.carrier (t : ℝ)) (v : Fin q → TangentSpace I x) :
      HasDerivWithinAt (fun r => F r v) (derivWithin F D.carrier (t : ℝ) v) D.carrier (t : ℝ) :=
    (tensor0SEvalCLM (I := I) v).hasFDerivAt.comp_hasDerivWithinAt (f := F) (t : ℝ)
      hF.hasDerivWithinAt
  have hRF (v w : TangentSpace I x) :
      HasDerivWithinAt (fun r => (S.metric r).inner x v w)
        (-2 * ricciTensor (S.metric (t : ℝ)) x v w) D.carrier (t : ℝ) := by
    have h := metric_derivWithin_eq_neg_two_ricci S hS t x v w
    change HasDerivWithinAt (fun r => (S.metric r).inner x v w)
      (-2 * metricRicciAt (S.metric (t : ℝ)) x (vec2 v w)) D.carrier (t : ℝ) at h
    rw [metricRicciAt_apply_eq_ricciTensor] at h
    exact h
  obtain ⟨n, frame, basis, _, horth⟩ := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.exists_orthonormal_basis_at S (t : ℝ) x
  induction A with
  | curvature k => exact (hasDerivWithinAt_curvature_canonical_residual S hS k t x).differentiableWithinAt
  | zero s => exact (hasDerivWithinAt_const (t : ℝ) D.carrier (0 : Tensor0SSpace s I x)).differentiableWithinAt
  | add A B ihA ihB => exact ihA.add ihB
  | smul c A ih => exact ih.const_smul c
  | product A B ihA ihB =>
      exact (HasDerivWithinAt.productFun (jet _ ihA) (jet _ ihB)).differentiableWithinAt
  | perm e A ih =>
      exact (DifferentialGeometry.Geometry.Metric.hasDerivWithinAt_tensor0S_domDomCongr (fun r => A.eval S r x)
        (derivWithin (fun r => A.eval S r x) D.carrier (t : ℝ)) e D.carrier (t : ℝ)
        (jet _ ih)).differentiableWithinAt
  | trace A ih =>
      exact (DifferentialGeometry.Geometry.Metric.hasDerivWithinAt_metricTrace S.metric (fun r => A.eval S r x)
        (derivWithin (fun r => A.eval S r x) D.carrier (t : ℝ)) D.carrier (t : ℝ)
        basis horth hRF (jet _ ih)).differentiableWithinAt

theorem _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_timeDerivative {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) {s : ℕ} (A : DifferentialGeometry.Geometry.Neck.CurvatureExpression s) (x : M) :
    DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin S.metric (fun r => A.eval S r x) D.carrier (t : ℝ) =
      A.timeDerivative.eval S (t : ℝ) x := by
  have hJ : UniqueDiffWithinAt ℝ D.carrier (t : ℝ) :=
    uniqueDiffWithinAt_of_mem_nhds (D.regular_mem_nhds t.2)
  have jet {q : ℕ} (B : DifferentialGeometry.Geometry.Neck.CurvatureExpression q) (v : Fin q → TangentSpace I x) :
      HasDerivWithinAt (fun r => B.eval S r x v)
        (derivWithin (fun r => B.eval S r x) D.carrier (t : ℝ) v) D.carrier (t : ℝ) :=
    (tensor0SEvalCLM (I := I) v).hasFDerivAt.comp_hasDerivWithinAt
      (f := fun r => B.eval S r x) (t : ℝ) (B.eval_differentiableWithinAt S hS t x).hasDerivWithinAt
  have hRF (v w : TangentSpace I x) :
      HasDerivWithinAt (fun r => (S.metric r).inner x v w)
        (-2 * ricciTensor (S.metric (t : ℝ)) x v w) D.carrier (t : ℝ) := by
    have h := metric_derivWithin_eq_neg_two_ricci S hS t x v w
    change HasDerivWithinAt (fun r => (S.metric r).inner x v w)
      (-2 * metricRicciAt (S.metric (t : ℝ)) x (vec2 v w)) D.carrier (t : ℝ) at h
    rw [metricRicciAt_apply_eq_ricciTensor] at h
    exact h
  obtain ⟨n, frame, basis, _, horth⟩ := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.exists_orthonormal_basis_at S (t : ℝ) x
  induction A with
  | curvature k => exact covariantTimeDerivWithin_curvature_timeLeaf S hS k t x
  | zero s => exact DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin_zero S.metric D.carrier (t : ℝ)
  | @add s A B ihA ihB =>
      exact (DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin_add S.metric (fun r => A.eval S r x)
        (fun r => B.eval S r x) D.carrier (t : ℝ) hJ
        (A.eval_differentiableWithinAt S hS t x) (B.eval_differentiableWithinAt S hS t x)).trans
          (congrArg₂ (fun U V : Tensor0SSpace s I x => U + V) ihA ihB)
  | @smul s c A ih =>
      exact (DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin_const_smul S.metric (fun r => A.eval S r x) c
        D.carrier (t : ℝ) hJ (A.eval_differentiableWithinAt S hS t x)).trans
          (congrArg (fun U : Tensor0SSpace s I x => c • U) ih)
  | @product s q A B ihA ihB =>
      exact (DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin_product S.metric
        (fun r => A.eval S r x) (fun r => B.eval S r x)
        (derivWithin (fun r => A.eval S r x) D.carrier (t : ℝ))
        (derivWithin (fun r => B.eval S r x) D.carrier (t : ℝ)) D.carrier (t : ℝ) hJ
        (jet A) (jet B)).trans
          (congrArg₂ (fun (U : Tensor0SSpace s I x) (V : Tensor0SSpace q I x) =>
            (productFun (F := E) (E := TangentSpace I) U (B.eval S (t : ℝ) x) : Tensor0SSpace (s + q) I x) +
              productFun (F := E) (E := TangentSpace I) (A.eval S (t : ℝ) x) V) ihA ihB)
  | @perm s s' e A ih =>
      exact (DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin_domDomCongr S.metric (fun r => A.eval S r x)
        (derivWithin (fun r => A.eval S r x) D.carrier (t : ℝ)) e D.carrier (t : ℝ) hJ (jet A)).trans
          (congrArg (fun U : Tensor0SSpace s I x => U.domDomCongr e) ih)
  | @trace s A ih =>
      exact (DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin_metricTrace S.metric (fun r => A.eval S r x)
        (derivWithin (fun r => A.eval S r x) D.carrier (t : ℝ)) D.carrier (t : ℝ) hJ
        basis horth hRF (jet A)).trans
          (congrArg (fun U : Tensor0SSpace (s + 2) I x => metricTraceFirstTwo0STensor (S.metric (t : ℝ)) U) ih)

theorem _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_timeIter {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {s : ℕ} (A : DifferentialGeometry.Geometry.Neck.CurvatureExpression s) (b : ℕ) (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M) :
    DifferentialGeometry.Geometry.Metric.iteratedCovariantTimeDerivWithin S.metric (fun r => A.eval S r x) D.carrier b (t : ℝ) =
      (A.timeIter b).eval S (t : ℝ) x := by
  induction b generalizing t with
  | zero => rfl
  | succ b ih =>
      let U := DifferentialGeometry.Geometry.Metric.iteratedCovariantTimeDerivWithin S.metric (fun r => A.eval S r x) D.carrier b
      let V := fun r => (A.timeIter b).eval S r x
      have he : U =ᶠ[𝓝 (t : ℝ)] V := by
        filter_upwards [D.regular_isOpen.mem_nhds t.2] with r hr
        exact ih ⟨r, hr⟩
      have hd : derivWithin U D.carrier (t : ℝ) = derivWithin V D.carrier (t : ℝ) :=
        he.derivWithin_eq_of_nhds
      have hc : DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin S.metric U D.carrier (t : ℝ) =
          DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin S.metric V D.carrier (t : ℝ) :=
        congrArg₂ (fun W Z : Tensor0SSpace s I x => W + DifferentialGeometry.Geometry.Metric.ricciTimeCorrection (S.metric (t : ℝ)) Z)
          hd (ih t)
      exact hc.trans ((A.timeIter b).eval_timeDerivative S hS t x)
end DifferentialGeometry.RicciFlow
