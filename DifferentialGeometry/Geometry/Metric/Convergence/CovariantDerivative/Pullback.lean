module

public import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
public import DifferentialGeometry.Geometry.Curvature.Bounds.Tower
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Curvature.Naturality
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

attribute [local instance] Fintype.ofFinite


open scoped Manifold ContDiff BigOperators

open DifferentialGeometry.Geometry.Curvature.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable [BoundarylessManifold I M] [BoundarylessManifold I N]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem metricCovDeriv_one_pullback_sections
    [T2Space M]
    [T2Space N]
    [IsManifold I 1 M] [IsManifold I 1 N] (h gRef : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (V : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    metricCovDeriv (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) h Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) 1 x
        (Fin.cons (X x) (fun a : Fin 2 => V a x)) =
      metricCovDeriv (I := I) h gRef 1 (Phi x)
        (Fin.cons ((pushFwdSection (I := I) Phi X) (Phi x))
          (fun a : Fin 2 => (pushFwdSection (I := I) Phi (V a)) (Phi x))) := by
  classical
  let hPb : SmoothRiemannianMetric I M := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) h Phi
  let refPb : SmoothRiemannianMetric I M :=
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi
  have hleft :=
    metricCovDeriv_one_eval_smooth_slots (I := I) hPb refPb X V x
  have hright :=
    metricCovDeriv_one_eval_smooth_slots (I := I) h gRef
      (pushFwdSection (I := I) Phi X)
      (fun a : Fin 2 => pushFwdSection (I := I) Phi (V a)) (Phi x)
  rw [hleft, hright]
  have hdir := directionalDeriv_pullback (I := I) h Phi X (V 0) (V 1) x
  have hdir' := hdir
  rw [hdir']
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
  let covL : TangentSpace I x :=
    ((leviCivitaConnection (I := I) refPb) (fun p : M => V a p) x) (X x)
  let covR : TangentSpace I (Phi x) :=
    ((leviCivitaConnection (I := I) gRef)
      (fun p : N => pushFwdSection (I := I) Phi (V a) p) (Phi x))
      (pushFwdSection (I := I) Phi X (Phi x))
  have hcov : mfderiv I I (Phi : M -> N) x covL = covR := by
    have hcov' := metricCov_pullback (I := I) gRef Phi (V a) x (X x)
    simpa [covL, covR, refPb, metricCov, pushFwdSection_apply_at_image] using hcov'
  have hslot : ∀ b : Fin 2,
      mfderiv I I (Phi : M -> N) x
          (Function.update (fun b : Fin 2 => V b x) a covL b) =
        Function.update
          (fun b : Fin 2 => pushFwdSection (I := I) Phi (V b) (Phi x))
          a covR b := by
    intro b
    by_cases hba : b = a
    · subst b
      simpa [Function.update] using hcov
    · rw [Function.update_of_ne hba, Function.update_of_ne hba]
      simp [pushFwdSection_apply_at_image]
  rw [hslot 0, hslot 1]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem metricCovDeriv_one_pullback
    [T2Space M]
    [T2Space N]
    [IsManifold I 1 M] [IsManifold I 1 N] (h gRef : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N)
    (x : M) (v0 : TangentSpace I x) (v : Fin 2 -> TangentSpace I x) :
    metricCovDeriv (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) h Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) 1 x
        (Fin.cons v0 v) =
      metricCovDeriv (I := I) h gRef 1 (Phi x)
        (Fin.cons (mfderiv I I (Phi : M -> N) x v0)
          (fun a : Fin 2 => mfderiv I I (Phi : M -> N) x (v a))) := by
  classical
  obtain ⟨X, hX⟩ :=
    ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x v0
  let V : Fin 2 ->
      ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    fun a =>
      (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
        (n := (⊤ : ℕ∞)) x (v a)).choose
  have hV : ∀ a : Fin 2, V a x = v a := by
    intro a
    exact
      (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
        (n := (⊤ : ℕ∞)) x (v a)).choose_spec
  simpa [hX, hV, pushFwdSection_apply_at_image] using
    metricCovDeriv_one_pullback_sections (I := I) h gRef Phi X V x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem metricCovDeriv_succ_eval_smooth_slots'
    [T2Space M] [IsManifold I 1 M] [IsManifold I 2 M]
    (h gRef : SmoothRiemannianMetric I M) (a : Nat)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (V : Fin (a + 2) -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    metricCovDeriv (I := I) h gRef (a + 1) x
        (Fin.cons (X x) (fun q : Fin (a + 2) => V q x)) =
      mvfderiv (I := I)
          (fun y : M => metricCovDeriv (I := I) h gRef a y
            (fun q : Fin (a + 2) => V q y)) x (X x) -
        ∑ p : Fin (a + 2),
          metricCovDeriv (I := I) h gRef a x
            (Function.update (fun q : Fin (a + 2) => V q x) p
              (((leviCivitaConnection (I := I) gRef)
                  (fun y : M => V p y) x) (X x))) := by
  rw [metricCovDeriv_succ, metricCovDerivStep_apply,
    TensorNabla.Iterated.totalNabla0SFun_apply_section]
  exact TensorNabla.Regularity.nabla0SFun_eval_smooth_slots
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (leviCivitaConnection (I := I) gRef) X V
    (metricCovDeriv (I := I) h gRef a) x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
private theorem covDerivOfField_succ_eval_smooth_slots
    [T2Space M] [IsManifold I 1 M] [IsManifold I 2 M]
    (gRef : SmoothRiemannianMetric I M)
    (A0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (a : Nat)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (V : Fin (a + 2) -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    covDerivOfField (I := I) gRef A0 (a + 1) x
        (Fin.cons (X x) (fun q : Fin (a + 2) => V q x)) =
      mvfderiv (I := I)
          (fun y : M => covDerivOfField (I := I) gRef A0 a y
            (fun q : Fin (a + 2) => V q y)) x (X x) -
        ∑ p : Fin (a + 2),
          covDerivOfField (I := I) gRef A0 a x
            (Function.update (fun q : Fin (a + 2) => V q x) p
              (((leviCivitaConnection (I := I) gRef)
                  (fun y : M => V p y) x) (X x))) := by
  rw [covDerivOfField_succ, metricCovDerivStep_apply,
    TensorNabla.Iterated.totalNabla0SFun_apply_section]
  exact TensorNabla.Regularity.nabla0SFun_eval_smooth_slots
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (leviCivitaConnection (I := I) gRef) X V
    (covDerivOfField (I := I) gRef A0 a) x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem metricCovDeriv_pullback
    [T2Space M]
    [T2Space N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    (h gRef : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N) :
    ∀ a : Nat, ∀ x : M, ∀ slots : Fin (a + 2) -> TangentSpace I x,
      metricCovDeriv (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) h Phi)
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) a x slots =
        metricCovDeriv (I := I) h gRef a (Phi x)
          (fun q : Fin (a + 2) => mfderiv I I (Phi : M -> N) x (slots q)) := by
  classical
  intro a
  induction a with
  | zero =>
      intro x slots
      change
        MetricCompatibility.Tensor.metricTensorField (I := I) (M := M)
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) h Phi) x slots =
          MetricCompatibility.Tensor.metricTensorField (I := I) (M := N) h (Phi x)
            (fun q : Fin (0 + 2) => mfderiv I I (Phi : M -> N) x (slots q))
      rw [MetricCompatibility.Tensor.metricTensorField_apply, MetricCompatibility.Tensor.metricTensorField_apply,
        DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
  | succ a ih =>
      intro x slots
      obtain ⟨X, hX⟩ :=
        ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
          (n := (⊤ : ℕ∞)) x (slots 0)
      let V : Fin (a + 2) ->
          ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
        fun q =>
          (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
            (n := (⊤ : ℕ∞)) x (slots q.succ)).choose
      have hV : ∀ q : Fin (a + 2), V q x = slots q.succ := by
        intro q
        exact
          (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
            (n := (⊤ : ℕ∞)) x (slots q.succ)).choose_spec
      have hsmooth :
          metricCovDeriv (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) h Phi)
              (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) (a + 1) x
              (Fin.cons (X x) (fun q : Fin (a + 2) => V q x)) =
            metricCovDeriv (I := I) h gRef (a + 1) (Phi x)
              (Fin.cons ((pushFwdSection (I := I) Phi X) (Phi x))
                (fun q : Fin (a + 2) =>
                  (pushFwdSection (I := I) Phi (V q)) (Phi x))) := by
        let hPb : SmoothRiemannianMetric I M := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) h Phi
        let refPb : SmoothRiemannianMetric I M :=
          DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi
        have hleft :=
          metricCovDeriv_succ_eval_smooth_slots' (I := I) hPb refPb a X V x
        have hright :=
          metricCovDeriv_succ_eval_smooth_slots' (I := I) h gRef a
            (pushFwdSection (I := I) Phi X)
            (fun q : Fin (a + 2) => pushFwdSection (I := I) Phi (V q)) (Phi x)
        rw [hleft, hright]
        have hderiv :
            mvfderiv (I := I)
                (fun y : M => metricCovDeriv (I := I) hPb refPb a y
                  (fun q : Fin (a + 2) => V q y)) x (X x) =
              mvfderiv (I := I)
                (fun z : N => metricCovDeriv (I := I) h gRef a z
                  (fun q : Fin (a + 2) =>
                    pushFwdSection (I := I) Phi (V q) z)) (Phi x)
                ((pushFwdSection (I := I) Phi X) (Phi x)) := by
          have hscalar :
              (fun y : M => metricCovDeriv (I := I) hPb refPb a y
                (fun q : Fin (a + 2) => V q y)) =
                fun y : M => metricCovDeriv (I := I) h gRef a (Phi y)
                  (fun q : Fin (a + 2) =>
                    pushFwdSection (I := I) Phi (V q) (Phi y)) := by
            funext y
            simpa [hPb, refPb, pushFwdSection_apply_at_image] using
              ih y (fun q : Fin (a + 2) => V q y)
          have hf : MDifferentiableAt I 𝓘(Real, Real)
              (fun z : N => metricCovDeriv (I := I) h gRef a z
                (fun q : Fin (a + 2) => pushFwdSection (I := I) Phi (V q) z))
              (Phi x) :=
            (TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt
              (I := I) (metricCovDeriv (I := I) h gRef a)
              (fun q : Fin (a + 2) => pushFwdSection (I := I) Phi (V q))
              (Phi x)).mdifferentiableAt (by simp)
          rw [hscalar]
          simpa [pushFwdSection_apply_at_image] using
            mvfderiv_comp_diffeomorph (I := I)
              (f := fun z : N => metricCovDeriv (I := I) h gRef a z
                (fun q : Fin (a + 2) => pushFwdSection (I := I) Phi (V q) z))
              Phi x (X x) hf
        have hsum :
            (∑ p : Fin (a + 2),
              metricCovDeriv (I := I) hPb refPb a x
                (Function.update (fun q : Fin (a + 2) => V q x) p
                  (((leviCivitaConnection (I := I) refPb)
                      (fun y : M => V p y) x) (X x)))) =
              ∑ p : Fin (a + 2),
                metricCovDeriv (I := I) h gRef a (Phi x)
                  (Function.update
                    (fun q : Fin (a + 2) =>
                      pushFwdSection (I := I) Phi (V q) (Phi x)) p
                    (((leviCivitaConnection (I := I) gRef)
                        (fun z : N => pushFwdSection (I := I) Phi (V p) z)
                        (Phi x))
                      (pushFwdSection (I := I) Phi X (Phi x)))) := by
          apply Finset.sum_congr rfl
          intro p _
          let covL : TangentSpace I x :=
            ((leviCivitaConnection (I := I) refPb)
              (fun y : M => V p y) x) (X x)
          let covR : TangentSpace I (Phi x) :=
            ((leviCivitaConnection (I := I) gRef)
              (fun z : N => pushFwdSection (I := I) Phi (V p) z) (Phi x))
              (pushFwdSection (I := I) Phi X (Phi x))
          have hcov : mfderiv I I (Phi : M -> N) x covL = covR := by
            have hcov' := metricCov_pullback (I := I) gRef Phi (V p) x (X x)
            simpa [covL, covR, refPb, metricCov, pushFwdSection_apply_at_image] using hcov'
          have hslots : (fun q : Fin (a + 2) =>
              mfderiv I I (Phi : M -> N) x
                (Function.update (fun q : Fin (a + 2) => V q x) p covL q)) =
              Function.update
                (fun q : Fin (a + 2) => pushFwdSection (I := I) Phi (V q) (Phi x))
                p covR := by
            funext q
            by_cases hqp : q = p
            · subst q
              simpa [Function.update] using hcov
            · rw [Function.update_of_ne hqp, Function.update_of_ne hqp]
              simp [pushFwdSection_apply_at_image]
          have hih := ih x (Function.update (fun q : Fin (a + 2) => V q x) p covL)
          calc
            metricCovDeriv (I := I) hPb refPb a x
                (Function.update (fun q : Fin (a + 2) => V q x) p covL) =
              metricCovDeriv (I := I) h gRef a (Phi x)
                (fun q : Fin (a + 2) =>
                  mfderiv I I (Phi : M -> N) x
                    (Function.update (fun q : Fin (a + 2) => V q x) p covL q)) := by
                simpa [hPb, refPb, covL] using hih
            _ =
              metricCovDeriv (I := I) h gRef a (Phi x)
                (Function.update
                  (fun q : Fin (a + 2) =>
                    pushFwdSection (I := I) Phi (V q) (Phi x))
                  p covR) := by
                congr 1
        rw [hderiv, hsum]
      have hslots :
          slots = Fin.cons (slots 0) (fun q : Fin (a + 2) => slots q.succ) := by
        funext q
        refine Fin.cases ?_ (fun p => ?_) q
        · rw [Fin.cons_zero]
        · rw [Fin.cons_succ]
      have hpushSlots :
          (fun q : Fin ((a + 1) + 2) =>
              mfderiv I I (Phi : M -> N) x (slots q)) =
            Fin.cons (mfderiv I I (Phi : M -> N) x (slots 0))
              (fun q : Fin (a + 2) =>
                mfderiv I I (Phi : M -> N) x (slots q.succ)) := by
        funext q
        refine Fin.cases ?_ (fun p => ?_) q
        · rw [Fin.cons_zero]
        · rw [Fin.cons_succ]
      rw [hpushSlots, hslots]
      simpa [hX, hV, pushFwdSection_apply_at_image] using hsmooth

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem covDerivOfField_pullback
    [T2Space M]
    [T2Space N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    (gRef : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N)
    (A0M : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (A0N : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := N) (n := (∞ : WithTop ℕ∞)) 2)
    (hA0 : ∀ (y : M) (slots : Fin 2 -> TangentSpace I y),
      A0M y slots = A0N (Phi y)
        (fun q : Fin 2 => mfderiv I I (Phi : M -> N) y (slots q))) :
    ∀ a : Nat, ∀ x : M, ∀ slots : Fin (a + 2) -> TangentSpace I x,
      covDerivOfField (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) A0M a x slots =
        covDerivOfField (I := I) gRef A0N a (Phi x)
          (fun q : Fin (a + 2) => mfderiv I I (Phi : M -> N) x (slots q)) := by
  classical
  intro a
  induction a with
  | zero =>
      intro x slots
      exact hA0 x slots
  | succ a ih =>
      intro x slots
      obtain ⟨X, hX⟩ :=
        ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
          (n := (⊤ : ℕ∞)) x (slots 0)
      let V : Fin (a + 2) ->
          ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
        fun q =>
          (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
            (n := (⊤ : ℕ∞)) x (slots q.succ)).choose
      have hV : ∀ q : Fin (a + 2), V q x = slots q.succ := by
        intro q
        exact
          (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
            (n := (⊤ : ℕ∞)) x (slots q.succ)).choose_spec
      have hsmooth :
          covDerivOfField (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) A0M (a + 1) x
              (Fin.cons (X x) (fun q : Fin (a + 2) => V q x)) =
            covDerivOfField (I := I) gRef A0N (a + 1) (Phi x)
              (Fin.cons ((pushFwdSection (I := I) Phi X) (Phi x))
                (fun q : Fin (a + 2) =>
                  (pushFwdSection (I := I) Phi (V q)) (Phi x))) := by
        let refPb : SmoothRiemannianMetric I M :=
          DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi
        have hleft :=
          covDerivOfField_succ_eval_smooth_slots (I := I) refPb A0M a X V x
        have hright :=
          covDerivOfField_succ_eval_smooth_slots (I := I) gRef A0N a
            (pushFwdSection (I := I) Phi X)
            (fun q : Fin (a + 2) => pushFwdSection (I := I) Phi (V q)) (Phi x)
        rw [hleft, hright]
        have hderiv :
            mvfderiv (I := I)
                (fun y : M => covDerivOfField (I := I) refPb A0M a y
                  (fun q : Fin (a + 2) => V q y)) x (X x) =
              mvfderiv (I := I)
                (fun z : N => covDerivOfField (I := I) gRef A0N a z
                  (fun q : Fin (a + 2) =>
                    pushFwdSection (I := I) Phi (V q) z)) (Phi x)
                ((pushFwdSection (I := I) Phi X) (Phi x)) := by
          have hscalar :
              (fun y : M => covDerivOfField (I := I) refPb A0M a y
                (fun q : Fin (a + 2) => V q y)) =
                fun y : M => covDerivOfField (I := I) gRef A0N a (Phi y)
                  (fun q : Fin (a + 2) =>
                    pushFwdSection (I := I) Phi (V q) (Phi y)) := by
            funext y
            simpa [refPb, pushFwdSection_apply_at_image] using
              ih y (fun q : Fin (a + 2) => V q y)
          have hf : MDifferentiableAt I 𝓘(Real, Real)
              (fun z : N => covDerivOfField (I := I) gRef A0N a z
                (fun q : Fin (a + 2) => pushFwdSection (I := I) Phi (V q) z))
              (Phi x) :=
            (TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt
              (I := I) (covDerivOfField (I := I) gRef A0N a)
              (fun q : Fin (a + 2) => pushFwdSection (I := I) Phi (V q))
              (Phi x)).mdifferentiableAt (by simp)
          rw [hscalar]
          simpa [pushFwdSection_apply_at_image] using
            mvfderiv_comp_diffeomorph (I := I)
              (f := fun z : N => covDerivOfField (I := I) gRef A0N a z
                (fun q : Fin (a + 2) => pushFwdSection (I := I) Phi (V q) z))
              Phi x (X x) hf
        have hsum :
            (∑ p : Fin (a + 2),
              covDerivOfField (I := I) refPb A0M a x
                (Function.update (fun q : Fin (a + 2) => V q x) p
                  (((leviCivitaConnection (I := I) refPb)
                      (fun y : M => V p y) x) (X x)))) =
              ∑ p : Fin (a + 2),
                covDerivOfField (I := I) gRef A0N a (Phi x)
                  (Function.update
                    (fun q : Fin (a + 2) =>
                      pushFwdSection (I := I) Phi (V q) (Phi x)) p
                    (((leviCivitaConnection (I := I) gRef)
                        (fun z : N => pushFwdSection (I := I) Phi (V p) z)
                        (Phi x))
                      (pushFwdSection (I := I) Phi X (Phi x)))) := by
          apply Finset.sum_congr rfl
          intro p _
          let covL : TangentSpace I x :=
            ((leviCivitaConnection (I := I) refPb)
              (fun y : M => V p y) x) (X x)
          let covR : TangentSpace I (Phi x) :=
            ((leviCivitaConnection (I := I) gRef)
              (fun z : N => pushFwdSection (I := I) Phi (V p) z) (Phi x))
              (pushFwdSection (I := I) Phi X (Phi x))
          have hcov : mfderiv I I (Phi : M -> N) x covL = covR := by
            have hcov' := metricCov_pullback (I := I) gRef Phi (V p) x (X x)
            simpa [covL, covR, refPb, metricCov, pushFwdSection_apply_at_image] using hcov'
          have hslots : (fun q : Fin (a + 2) =>
              mfderiv I I (Phi : M -> N) x
                (Function.update (fun q : Fin (a + 2) => V q x) p covL q)) =
              Function.update
                (fun q : Fin (a + 2) => pushFwdSection (I := I) Phi (V q) (Phi x))
                p covR := by
            funext q
            by_cases hqp : q = p
            · subst q
              simpa [Function.update] using hcov
            · rw [Function.update_of_ne hqp, Function.update_of_ne hqp]
              simp [pushFwdSection_apply_at_image]
          have hih := ih x (Function.update (fun q : Fin (a + 2) => V q x) p covL)
          calc
            covDerivOfField (I := I) refPb A0M a x
                (Function.update (fun q : Fin (a + 2) => V q x) p covL) =
              covDerivOfField (I := I) gRef A0N a (Phi x)
                (fun q : Fin (a + 2) =>
                  mfderiv I I (Phi : M -> N) x
                    (Function.update (fun q : Fin (a + 2) => V q x) p covL q)) := by
                simpa [refPb, covL] using hih
            _ =
              covDerivOfField (I := I) gRef A0N a (Phi x)
                (Function.update
                  (fun q : Fin (a + 2) =>
                    pushFwdSection (I := I) Phi (V q) (Phi x))
                  p covR) := by
                rw [hslots]
        rw [hderiv, hsum]
      have hslots :
          slots = Fin.cons (slots 0) (fun q : Fin (a + 2) => slots q.succ) := by
        funext q
        refine Fin.cases ?_ (fun p => ?_) q
        · rw [Fin.cons_zero]
        · rw [Fin.cons_succ]
      have hpushSlots :
          (fun q : Fin ((a + 1) + 2) =>
              mfderiv I I (Phi : M -> N) x (slots q)) =
            Fin.cons (mfderiv I I (Phi : M -> N) x (slots 0))
              (fun q : Fin (a + 2) =>
                mfderiv I I (Phi : M -> N) x (slots q.succ)) := by
        funext q
        refine Fin.cases ?_ (fun p => ?_) q
        · rw [Fin.cons_zero]
        · rw [Fin.cons_succ]
      rw [hpushSlots, hslots]
      simpa [hX, hV, pushFwdSection_apply_at_image] using hsmooth

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem ricciSection_eq_ricciTensor
    [T2Space M] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection
        (I := I) (M := M)
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
        (leviCivitaConnection_contMDiffCovariantDerivativeLocally
          (I := I) (M := M) g) x (vec2 (I := I) v w)
      = ricciTensor (I := I) g x v w := by
  rw [DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection_apply]
  exact metricRicciAt_apply_eq_ricciTensor (I := I) g x v w


omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem metricRm04StandardAt_eq_inner_riemannOp
    [T2Space M] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (x : M) (X Y Z W : TangentSpace I x) :
    metricRm04StandardAt (I := I) g x X Y Z W
      = g.inner x W (riemannOp (cov := leviCivitaConnection (I := I) g) x X Y Z) := by
  rw [metricRm04StandardAt_apply,
    show metricRm04At (I := I) g x
        = riemannCurvature04At g (metricCov (I := I) g) (metricCov_smooth (I := I) g) x from rfl,
    riemannCurvature04At_apply_const]
  have : CovariantDerivative.ContMDiffCovariantDerivative (metricCov (I := I) g) ∞ :=
    leviCivitaConnection_contMDiffCovariantDerivative g
  rw [connectionRiemannCurvatureField_tangentConst_eq_riemannOp (metricCov (I := I) g)
      (metricCov_smooth (I := I) g) x X Y Z,
    show riemannOp (cov := metricCov (I := I) g) x X Y Z
        = riemannOp (cov := leviCivitaConnection (I := I) g) x X Y Z from rfl]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem ricciTensor_pullback
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N)
    (x : M) (v w : TangentSpace I x) :
    ricciTensor (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ) x v w
      = ricciTensor (I := I) g (Φ x)
          (mfderiv I I (Φ : M → N) x v) (mfderiv I I (Φ : M → N) x w) := by
  classical
  obtain ⟨B, hB⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ) x
  have hB' : ∀ i j, g.inner (Φ x)
        (mfderiv I I (Φ : M → N) x (B i)) (mfderiv I I (Φ : M → N) x (B j))
      = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner (I := I) g Φ x (B i) (B j)]
    exact hB i j
  rw [ricciTensor_eq_orthonormal_trace (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ)
        x v w (fun i => B i) hB,
      ricciTensor_eq_orthonormal_trace (I := I) g (Φ x)
        (mfderiv I I (Φ : M → N) x v) (mfderiv I I (Φ : M → N) x w)
        (fun i => mfderiv I I (Φ : M → N) x (B i)) hB']
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [(DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ).symm x
        (riemannOp (cov := leviCivitaConnection (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ))
          x (B i) v w) (B i),
      ← metricRm04StandardAt_eq_inner_riemannOp (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ)
        x (B i) v w (B i),
      metricRm04Standard_pullback (I := I) g Φ x (B i) v w (B i),
      metricRm04StandardAt_eq_inner_riemannOp (I := I) g (Φ x)
        (mfderiv I I (Φ : M → N) x (B i)) (mfderiv I I (Φ : M → N) x v)
        (mfderiv I I (Φ : M → N) x w) (mfderiv I I (Φ : M → N) x (B i)),
      g.symm (Φ x) (mfderiv I I (Φ : M → N) x (B i))
        (riemannOp (cov := leviCivitaConnection (I := I) g) (Φ x)
          (mfderiv I I (Φ : M → N) x (B i)) (mfderiv I I (Φ : M → N) x v)
          (mfderiv I I (Φ : M → N) x w))]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem ricciSection_pullback
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N)
    (y : M) (slots : Fin 2 → TangentSpace I y) :
    CovariantDerivative.ricciSection (I := I)
        (leviCivitaConnection (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ))
        (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ)) y slots
      = CovariantDerivative.ricciSection (I := I)
          (leviCivitaConnection (I := I) g)
          (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g)
          (Φ y) (fun q : Fin 2 => mfderiv I I (Φ : M → N) y (slots q)) := by
  have hLHS := ricciSection_eq_ricciTensor (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ)
    y (slots 0) (slots 1)
  have hRHS := ricciSection_eq_ricciTensor (I := I) g (Φ y)
    (mfderiv I I (Φ : M → N) y (slots 0)) (mfderiv I I (Φ : M → N) y (slots 1))
  have hpb := ricciTensor_pullback (I := I) g Φ y (slots 0) (slots 1)
  rw [show vec2 (I := I) (slots 0) (slots 1) = slots from by funext i; fin_cases i <;> rfl] at hLHS
  rw [show vec2 (I := I) (mfderiv I I (Φ : M → N) y (slots 0))
            (mfderiv I I (Φ : M → N) y (slots 1))
          = (fun q : Fin 2 => mfderiv I I (Φ : M → N) y (slots q)) from by
        funext i; fin_cases i <;> rfl] at hRHS
  rw [hLHS, hpb, ← hRHS]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem metricDiffCovDerivAt_pullback
    [T2Space M]
    [T2Space N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    (gk gInf gRef : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N)
    (a : Nat) (x : M) (slots : Fin (a + 2) -> TangentSpace I x) :
    metricDiffCovDerivAt (I := I) a
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gk Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gInf Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) x slots =
      metricDiffCovDerivAt (I := I) a gk gInf gRef (Phi x)
        (fun q : Fin (a + 2) => mfderiv I I (Phi : M -> N) x (slots q)) := by
  unfold metricDiffCovDerivAt
  calc
    (metricCovDeriv (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gk Phi)
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) a x -
        metricCovDeriv (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gInf Phi)
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) a x) slots =
        metricCovDeriv (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gk Phi)
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) a x slots -
          metricCovDeriv (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gInf Phi)
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) a x slots :=
      TensorField.Tensor0SSpace.sub_apply (a + 2) x _ _ slots
    _ = metricCovDeriv (I := I) gk gRef a (Phi x)
          (fun q : Fin (a + 2) => mfderiv I I (Phi : M -> N) x (slots q)) -
        metricCovDeriv (I := I) gInf gRef a (Phi x)
          (fun q : Fin (a + 2) => mfderiv I I (Phi : M -> N) x (slots q)) := by
      rw [metricCovDeriv_pullback, metricCovDeriv_pullback]
    _ = (metricCovDeriv (I := I) gk gRef a (Phi x) -
          metricCovDeriv (I := I) gInf gRef a (Phi x))
        (fun q : Fin (a + 2) => mfderiv I I (Phi : M -> N) x (slots q)) :=
      (TensorField.Tensor0SSpace.sub_apply (a + 2) (Phi x) _ _ _).symm

private lemma infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by decide

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem normSq0S_pullback_eval_of_orthonormal
    [T2Space M]
    (g : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N)
    {Idx : Type*} [Finite Idx] [DecidableEq Idx]
    (x : M) (s : Nat)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hON : ∀ i j : Idx,
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Phi).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (Tpb : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) s x)
    (T : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := N) s (Phi x))
    (hT : ∀ slots : Fin s -> TangentSpace I x,
      Tpb slots =
        T (fun q : Fin s => mfderiv I I (Phi : M -> N) x (slots q))) :
    TensorInner.FiberMetric.normSq0S (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Phi) x s Tpb =
      TensorInner.FiberMetric.normSq0S (I := I) g (Phi x) s T := by
  classical
  let dPhi : TangentSpace I x ≃L[Real] TangentSpace I (Phi x) :=
    Diffeomorph.mfderivToContinuousLinearEquiv Phi infty_ne_zero x
  let basis' : Module.Basis Idx Real (TangentSpace I (Phi x)) :=
    basis.map dPhi.toLinearEquiv
  have hdPhi_apply : ∀ v : TangentSpace I x,
      dPhi v = mfderiv I I (Phi : M -> N) x v := by
    intro v
    have h :=
      Diffeomorph.mfderivToContinuousLinearEquiv_coe
        (Φ := Phi) (x := x) infty_ne_zero
    exact congrArg (fun f : TangentSpace I x →L[Real] TangentSpace I (Phi x) => f v) h
  have hbasis'_apply : ∀ i : Idx,
      basis' i = mfderiv I I (Phi : M -> N) x (basis i) := by
    intro i
    have hmap : basis' i = dPhi (basis i) := by
      change (basis.map dPhi.toLinearEquiv) i = dPhi (basis i)
      rw [Module.Basis.map_apply]
      rfl
    rw [hmap, hdPhi_apply (basis i)]
  have hON' : ∀ i j : Idx,
      g.inner (Phi x) (basis' i) (basis' j) =
        if i = j then (1 : Real) else 0 := by
    intro i j
    have hsrc := hON i j
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner] at hsrc
    simpa [hbasis'_apply i, hbasis'_apply j] using hsrc
  have hinv :
      MetricInverseInBasis (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Phi) x basis
        (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) := by
    have h :=
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
        (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Phi) basis hON
    change MetricInverseInBasis (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Phi) x basis
        (fun a k => if a = k then (1 : Real) else 0)
    exact h
  have hinv' :
      MetricInverseInBasis (I := I) g (Phi x) basis'
        (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) := by
    have h := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis' hON'
    change MetricInverseInBasis (I := I) g (Phi x) basis'
      (fun a k => if a = k then (1 : Real) else 0)
    exact h
  rw [TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Phi) x s basis hinv Tpb,
    TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g (Phi x) s basis' hinv' T]
  apply Finset.sum_congr rfl
  intro slots _
  congr 1
  rw [TensorField.Coordinates.component0S_apply, TensorField.Coordinates.component0S_apply, hT]
  exact congrArg T (funext fun q => (hbasis'_apply (slots q)).symm)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem metricDerivNorm_pullback_of_orthonormal
    [T2Space M]
    [T2Space N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    (gk gInf gRef : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N)
    (a : Nat) (x : M)
    {Idx : Type*} [Finite Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hON : ∀ i j : Idx,
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    metricDerivNorm (I := I) a
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gk Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gInf Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) x =
      metricDerivNorm (I := I) a gk gInf gRef (Phi x) := by
  unfold metricDerivNorm
  rw [normSq0S_pullback_eval_of_orthonormal (I := I)
    (g := gRef) (Phi := Phi) (x := x) (s := a + 2)
    (basis := basis) hON
    (Tpb := metricDiffCovDerivAt (I := I) a
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gk Phi)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gInf Phi)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) x)
    (T := metricDiffCovDerivAt (I := I) a gk gInf gRef (Phi x)) ?_]
  intro slots
  exact metricDiffCovDerivAt_pullback (I := I) gk gInf gRef Phi a x slots

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem metricDerivNorm_pullback
    [T2Space M]
    [T2Space N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    (gk gInf gRef : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N)
    (a : Nat) (x : M) :
    metricDerivNorm (I := I) a
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gk Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gInf Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) x =
      metricDerivNorm (I := I) a gk gInf gRef (Phi x) := by
  classical
  obtain ⟨basis, hON⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis
      (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) x
  exact
    metricDerivNorm_pullback_of_orthonormal
      (I := I) gk gInf gRef Phi a x basis hON

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem metricDerivNormSupOn_pullback_image
    [T2Space M]
    [T2Space N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    (K : Set M) (p : Nat)
    (gk gInf gRef : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N) :
    metricDerivNormSupOn (I := I) K p
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gk Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gInf Phi)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) =
      metricDerivNormSupOn (I := I) (Phi '' K) p gk gInf gRef := by
  unfold metricDerivNormSupOn
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨a, ha, x, hxK, hr⟩
    refine ⟨a, ha, Phi x, ⟨x, hxK, rfl⟩, ?_⟩
    rw [← hr]
    exact (metricDerivNorm_pullback (I := I) gk gInf gRef Phi a x).symm
  · rintro ⟨a, ha, y, hy, hr⟩
    rcases hy with ⟨x, hxK, rfl⟩
    refine ⟨a, ha, x, hxK, ?_⟩
    rw [metricDerivNorm_pullback (I := I) gk gInf gRef Phi a x]
    exact hr

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem metricCInf_pullback
    [T2Space M]
    [T2Space N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    (gSeq : ℕ → SmoothRiemannianMetric I N)
    (gInf gRef : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N)
    (hconv : MetricCInfConvergenceOnCompacts (I := I) gSeq gInf gRef) :
    MetricCInfConvergenceOnCompacts (I := I)
      (fun k => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gSeq k) Phi)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gInf Phi)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Phi) := by
  intro K hK p ε hε
  obtain ⟨k₀, hk₀⟩ := hconv (Phi '' K) (hK.image Phi.continuous) p ε hε
  refine ⟨k₀, fun k hk => ?_⟩
  rw [metricDerivNormSupOn_pullback_image (I := I)]
  exact hk₀ k hk

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem metricScalarAt_pullback
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M] [IsManifold I 1 N] (g : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N) (x : M) :
    metricScalarAt (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Phi) x
      = metricScalarAt (I := I) g (Phi x) := by
  classical
  obtain ⟨basis, hON⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Phi) x
  let dPhi : TangentSpace I x ≃L[Real] TangentSpace I (Phi x) :=
    Diffeomorph.mfderivToContinuousLinearEquiv Phi infty_ne_zero x
  let basis' : Module.Basis _ Real (TangentSpace I (Phi x)) := basis.map dPhi.toLinearEquiv
  have hbasis'_apply : ∀ i, basis' i = mfderiv I I (Phi : M → N) x (basis i) := by
    intro i
    have hco :=
      Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Phi) (x := x) infty_ne_zero
    change (basis.map dPhi.toLinearEquiv) i = _
    rw [Module.Basis.map_apply]
    exact congrArg
      (fun f : TangentSpace I x →L[Real] TangentSpace I (Phi x) => f (basis i)) hco
  have hON' : ∀ i j,
      g.inner (Phi x) (basis' i) (basis' j) = if i = j then (1 : Real) else 0 := by
    intro i j
    have hsrc := hON i j
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner] at hsrc
    simpa [hbasis'_apply i, hbasis'_apply j] using hsrc
  have hinv :
      MetricInverseInBasis (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Phi) x basis
        TensorInner.Tensor0S.Coordinates.identityInvMetric := by
    change MetricInverseInBasis (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Phi) x basis
        (fun a k => if a = k then (1 : Real) else 0)
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Phi) basis hON
  have hinv' :
      MetricInverseInBasis (I := I) g (Phi x) basis' TensorInner.Tensor0S.Coordinates.identityInvMetric := by
    change MetricInverseInBasis (I := I) g (Phi x) basis'
      (fun a k => if a = k then (1 : Real) else 0)
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis' hON'
  rw [metricScalarAt_def, metricScalarAt_def,
    metricTracePair0SAt_eq_sum_basis (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Phi) basis TensorInner.Tensor0S.Coordinates.identityInvMetric hinv
      (metricRicciAt (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Phi) x),
    metricTracePair0SAt_eq_sum_basis (I := I) g basis' TensorInner.Tensor0S.Coordinates.identityInvMetric hinv'
      (metricRicciAt (I := I) g (Phi x))]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hric :
      metricRicciAt (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Phi) x
          (vec2 (basis i) (basis j))
        = metricRicciAt (I := I) g (Phi x) (vec2 (basis' i) (basis' j)) := by
    rw [metricRicciAt_apply_eq_ricciTensor, metricRicciAt_apply_eq_ricciTensor,
      hbasis'_apply i, hbasis'_apply j]
    exact ricciTensor_pullback (I := I) g Phi x (basis i) (basis j)
  rw [hric]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [BoundarylessManifold I N] in
theorem metricCovDerivNorm_pullback
    [T2Space M]
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold I 1 N] [IsManifold I 2 N] [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    [T2Space N]
    (a : ℕ) (h gRef : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N) (x : M) :
    Bounds.metricCovDerivNorm (I := I) a
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) h Φ)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Φ) x
      = Bounds.metricCovDerivNorm (I := I) a h gRef (Φ x) := by
  obtain ⟨B, hB⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Φ) x
  unfold Bounds.metricCovDerivNorm
  rw [normSq0S_pullback_eval_of_orthonormal (I := I) gRef Φ x (a + 2) B hB
    (metricCovDeriv (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) h Φ)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) gRef Φ) a x)
    (metricCovDeriv (I := I) h gRef a (Φ x))
    (metricCovDeriv_pullback (I := I) h gRef Φ a x)]


end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

noncomputable section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CovariantDerivative
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped Manifold ContDiff BigOperators

attribute [local instance] Fintype.ofFinite

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative


theorem ricCovTower_normSq0S_pullback
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M] [IsManifold I 2 M]
    [IsManifold I 1 N] [IsManifold I 2 N]
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N) (s : ℕ) (x : M) :
    TensorInner.FiberMetric.normSq0S (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ) x (2 + s)
        (Bounds.ricCovTower (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ)
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ) s x)
      = TensorInner.FiberMetric.normSq0S (I := I) g (Φ x) (2 + s)
          (Bounds.ricCovTower (I := I) g g s (Φ x)) := by
  obtain ⟨B, hB⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ) x
  exact normSq0S_pullback_eval_of_orthonormal (I := I) g Φ x (2 + s) B hB
    (Bounds.ricCovTower (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) g Φ) s x)
    (Bounds.ricCovTower (I := I) g g s (Φ x))
    (fun slots => ricCovTower_pullback (I := I) g Φ s x slots)


end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
