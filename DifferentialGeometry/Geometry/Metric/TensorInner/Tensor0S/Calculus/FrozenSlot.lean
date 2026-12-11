module

public import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantFourTensor
public import DifferentialGeometry.Geometry.Coordinates.Frame.Chart
public import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.CurvatureAction
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Connection.OneJet

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def freezeAllBut0SField {s : ℕ}
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (q : Fin s)
    (Y : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 := by
  letI := TensorField.tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) 1
  let F : (p : M) →
      TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 p :=
    fun p : M => oneFormAtSlot0S (I := I) (A p) (fun i : Fin s => Y i p) q
  refine ⟨F, ?_⟩
  let d := Module.finrank Real E
  let b : Module.Basis (Fin d) Real E := Module.finBasis Real E
  refine (contMDiff_multilinearSection_iff_coord (TangentSpace I)
    (∞ : WithTop ℕ∞) b F).mpr ?_
  intro σ x₀
  have hcoeff :
      ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M =>
          A y (Function.update (fun i : Fin s => Y i y) q
            (coordinateFrameAt (I := I) x₀ (σ 0) y)))
        x₀ := by
    let v : Fin s → (y : M) → TangentSpace I y :=
      fun i y => Function.update (fun j : Fin s => Y j y) q
        (coordinateFrameAt (I := I) x₀ (σ 0) y) i
    have hv : ∀ i : Fin s,
        ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
          (fun y : M =>
            TotalSpace.mk' E (E := fun x : M => TangentSpace I x) y (v i y)) x₀ := by
      intro i
      by_cases hi : i = q
      · subst hi
        have hframe :
            ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
              (fun y : M =>
                TotalSpace.mk' E (E := fun x : M => TangentSpace I x) y
                  (coordinateFrameAt (I := I) x₀ (σ 0) y)) x₀ :=
          (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
            (coordinateFrameSet_open (I := I) x₀)
            (coordinateFrameAt_mem (I := I) x₀) (σ 0)
        refine hframe.congr_of_eventuallyEq ?_
        filter_upwards with y
        simp [v, Function.update_self]
      · have hYi := (Y i).contMDiff x₀
        refine hYi.congr_of_eventuallyEq ?_
        filter_upwards with y
        simp [v, Function.update_of_ne hi]
    have hA := TensorField.Multilinear.Bundle.contMDiffAt_section_apply
      (𝕜 := Real) (I := I) (M := M) (n := s)
      (T := fun y : M => A y) (A.contMDiff x₀) v hv
    change ContMDiffAt I (modelWithCornersSelf ℝ ℝ) (∞ : WithTop ℕ∞)
      (fun y : M => A y (fun i : Fin s => v i y)) x₀ at hA
    simpa only [v] using hA
  refine hcoeff.congr_of_eventuallyEq ?_
  let e := coordinateTrivializationAt (𝕜 := Real) (I := I) x₀
  have hx₀ : x₀ ∈ coordinateFrameSet (𝕜 := Real) (I := I) x₀ :=
    coordinateFrameAt_mem (𝕜 := Real) (I := I) x₀
  filter_upwards [(coordinateFrameSet_open (𝕜 := Real) (I := I) x₀).mem_nhds hx₀]
    with y hy
  rw [continuousMultilinearMap_basis_repr]
  change ((trivializationAt (TensorField.Tensor0SModel 1 Real E)
      (Bundle.continuousMultilinearMap Real 1 E
        (TangentSpace I : M → Type _)) x₀
      ⟨y, F y⟩).2)
      (fun a : Fin 1 => b (σ a)) =
    A y (Function.update (fun i : Fin s => Y i y) q
      (coordinateFrameAt (I := I) x₀ (σ 0) y))
  change (TensorField.Tensor0SSpace.toModel (F y)).compContinuousLinearMap
      (fun _ : Fin 1 =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) y).toContinuousLinearMap.comp
          ((trivializationAt E (TangentSpace I : M → Type _) x₀).symmL Real y))
      (fun a : Fin 1 => b (σ a)) =
    A y (Function.update (fun i : Fin s => Y i y) q
      (coordinateFrameAt (I := I) x₀ (σ 0) y))
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [TensorField.Tensor0SSpace.toModel_apply_model_vector]
  simp only [ContinuousLinearMap.comp_apply]
  have hy_e : y ∈ e.baseSet := by
    simpa [e, coordinateFrameSet] using hy
  have hslot :
      (fun a : Fin 1 =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
          ((tangentSpaceModelContinuousLinearEquiv (I := I) y).toContinuousLinearMap
            ((trivializationAt E (TangentSpace I : M → Type _) x₀).symmL Real y
              (b (σ a))))) =
        (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ (σ 0) y) := by
    funext a
    fin_cases a
    · change
        (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
          ((tangentSpaceModelContinuousLinearEquiv (I := I) y).toContinuousLinearMap
            ((trivializationAt E (TangentSpace I : M → Type _) x₀).symmL Real y
              (b (σ 0)))) =
          coordinateFrameAt (I := I) x₀ (σ 0) y
      rw [ContinuousLinearEquiv.coe_apply,
        (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm_apply_apply]
      change e.symmL Real y (b (σ 0)) = e.localFrame b (σ 0) y
      rw [Bundle.Trivialization.localFrame_apply_of_mem_baseSet
        (e := e) (b := b) (i := σ 0) hy_e]
      change e.symmL Real y (b (σ 0)) =
        (e.linearEquivAt Real y hy_e).symm (b (σ 0))
      rw [e.symmL_apply hy_e, e.linearEquivAt_symm_apply]
  rw [hslot]
  change F y (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ (σ 0) y) = _
  simp only [F, oneFormAtSlot0S_apply]

@[simp] theorem freezeAllBut0SField_apply {s : ℕ}
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (q : Fin s)
    (Y : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x : M) :
    freezeAllBut0SField (I := I) (M := M) A q Y x =
      oneFormAtSlot0S (I := I) (A x) (fun i : Fin s => Y i x) q := by
  unfold freezeAllBut0SField
  rfl

theorem freezeAllBut0SField_apply_vec {s : ℕ}
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (q : Fin s)
    (Y : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x : M) (W : TangentSpace I x) :
    freezeAllBut0SField (I := I) (M := M) A q Y x (fun _ : Fin 1 => W) =
      A x (Function.update (fun i : Fin s => Y i x) q W) := by
  rw [freezeAllBut0SField_apply]
  exact oneFormAtSlot0S_apply (I := I) (A x) (fun i : Fin s => Y i x) q W

theorem freezeNabla_leibniz {s : ℕ}
    [T2Space M] [IsManifold I 1 M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (q : Fin s)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Y : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    {x : M}
    (U : TangentSpace I x) :
    TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov (freezeAllBut0SField (I := I) (M := M) A q Y) x (vec2 (I := I) (X x) U) =
      TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov A x (Fin.cons (X x)
          (Function.update (fun i : Fin s => Y i x) q U)) +
        ∑ i ∈ Finset.univ.erase q,
          A x
            (Function.update
              (Function.update (fun j : Fin s => Y j x) q U) i
              ((cov (fun p : M => Y i p) x) (X x))) := by
  classical
  set B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 :=
    freezeAllBut0SField (I := I) (M := M) A q Y with hB_def
  obtain ⟨Usec, hUsec, hUcov⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x U
  set V4 : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) := Function.update Y q Usec with hV4_def
  let V1 : Fin 1 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)
    | _ => Usec
  have hBtot :=
    TensorNabla.Iterated.totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 1 cov X B x (fun _ : Fin 1 => U)
  have hAtot :=
    TensorNabla.Iterated.totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) s cov X A x
      (Function.update (fun i : Fin s => Y i x) q U)
  have hBeval :=
    TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V1 B x
  have hAeval :=
    TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V4 A x
  have hderiv :
      mvfderiv (I := I)
          (fun p : M => B p (fun a : Fin 1 => V1 a p)) x (X x) =
        mvfderiv (I := I)
          (fun p : M => A p (fun a : Fin s => V4 a p)) x (X x) := by
    have hfun :
        (fun p : M => B p (fun a : Fin 1 => V1 a p)) =
          fun p : M => A p (fun a : Fin s => V4 a p) := by
      funext p
      have hV1p :
          (fun a : Fin 1 => V1 a p) = (fun _ : Fin 1 => Usec p) := by
        funext a; fin_cases a; rfl
      have hV4p :
          (fun a : Fin s => V4 a p) =
            Function.update (fun i : Fin s => Y i p) q (Usec p) := by
        rw [hV4_def]
        funext i
        by_cases hi : i = q
        · simp only [Function.update_apply, ite_eq_left hi]
        · simp only [Function.update_apply, ite_eq_right hi]
      rw [hV1p, hV4p, hB_def]
      rw [show
          freezeAllBut0SField (I := I) (M := M) A q Y p (fun _ : Fin 1 => Usec p) =
            A p (Function.update (fun i : Fin s => Y i p) q (Usec p)) from
        freezeAllBut0SField_apply_vec (I := I) (M := M) A q Y p (Usec p)]
    rw [hfun]
  have hBcorr :
      (∑ a : Fin 1,
        B x
          (Function.update (fun b : Fin 1 => V1 b x) a
            ((cov (fun p : M => V1 a p) x) (X x)))) =
        A x
          (Function.update (fun i : Fin s => Y i x) q
            ((cov (fun p : M => Usec p) x) (X x))) := by
    rw [Fin.sum_univ_one]
    rw [show
        Function.update (fun b : Fin 1 => V1 b x) 0
            ((cov (fun p : M => V1 0 p) x) (X x)) =
          (fun _ : Fin 1 => (cov (fun p : M => Usec p) x) (X x)) by
      funext a; fin_cases a; simp [V1]]
    rw [hB_def, show
        freezeAllBut0SField (I := I) (M := M) A q Y x
            (fun _ : Fin 1 => (cov (fun p : M => Usec p) x) (X x)) =
          A x (Function.update (fun i : Fin s => Y i x) q
            ((cov (fun p : M => Usec p) x) (X x))) from
      freezeAllBut0SField_apply_vec (I := I) (M := M) A q Y x
        ((cov (fun p : M => Usec p) x) (X x))]
  have hAcorr :
      (∑ a : Fin s,
        A x
          (Function.update (fun b : Fin s => V4 b x) a
            ((cov (fun p : M => V4 a p) x) (X x)))) =
        A x
          (Function.update (fun i : Fin s => Y i x) q
            ((cov (fun p : M => Usec p) x) (X x))) +
          ∑ a ∈ Finset.univ.erase q,
            A x
              (Function.update
                (Function.update (fun i : Fin s => Y i x) q U) a
                ((cov (fun p : M => Y a p) x) (X x))) := by
    have hV4x :
        (fun a : Fin s => V4 a x) =
          Function.update (fun i : Fin s => Y i x) q (Usec x) := by
      rw [hV4_def]
      funext i
      by_cases hi : i = q
      · simp only [Function.update_apply, ite_eq_left hi]
      · simp only [Function.update_apply, ite_eq_right hi]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q)]
    congr 1
    · have hVq : (fun p : M => V4 q p) = (fun p : M => Usec p) := by
        funext p; simp [hV4_def, Function.update_self]
      rw [hVq, hV4x]
      congr 1
      funext i
      by_cases hi : i = q
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    · apply Finset.sum_congr rfl
      intro a ha
      have haq : a ≠ q := (Finset.mem_erase.mp ha).1
      have hVa : (fun p : M => V4 a p) = (fun p : M => Y a p) := by
        funext p; simp [hV4_def, Function.update_of_ne haq]
      rw [hVa, hV4x, hUsec]
  calc
    TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov B x (vec2 (I := I) (X x) U)
        =
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov X B x (fun _ : Fin 1 => U) := by
        have h := hBtot
        rw [show Fin.cons (X x) (fun _ : Fin 1 => U) = vec2 (I := I) (X x) U by
          funext a; fin_cases a <;> rfl] at h
        exact h
    _ =
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          s cov X A x (Function.update (fun i : Fin s => Y i x) q U) +
        ∑ i ∈ Finset.univ.erase q,
          A x
            (Function.update
              (Function.update (fun j : Fin s => Y j x) q U) i
              ((cov (fun p : M => Y i p) x) (X x))) := by
        have hV1x :
            (fun a : Fin 1 => V1 a x) = (fun _ : Fin 1 => U) := by
          funext a; fin_cases a; simp [V1, hUsec]
        have hV4x :
            (fun a : Fin s => V4 a x) =
              Function.update (fun i : Fin s => Y i x) q U := by
          rw [hV4_def]
          funext i
          by_cases hi : i = q
          · simp only [Function.update_apply, ite_eq_left hi, hUsec]
          · simp only [Function.update_apply, ite_eq_right hi]
        have hBeval' :
            TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                1 cov X B x (fun _ : Fin 1 => U) =
              mvfderiv (I := I)
                  (fun p : M => B p (fun a : Fin 1 => V1 a p)) x (X x) -
                ∑ a : Fin 1,
                  B x
                    (Function.update (fun b : Fin 1 => V1 b x) a
                      ((cov (fun p : M => V1 a p) x) (X x))) := by
          rw [← hV1x]
          exact hBeval
        have hAeval' :
            TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                s cov X A x (Function.update (fun i : Fin s => Y i x) q U) =
              mvfderiv (I := I)
                  (fun p : M => A p (fun a : Fin s => V4 a p)) x (X x) -
                ∑ a : Fin s,
                  A x
                    (Function.update (fun b : Fin s => V4 b x) a
                      ((cov (fun p : M => V4 a p) x) (X x))) := by
          rw [← hV4x]
          exact hAeval
        rw [hBeval', hAeval', hderiv, hBcorr, hAcorr]
        abel
    _ =
      TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov A x (Fin.cons (X x)
          (Function.update (fun i : Fin s => Y i x) q U)) +
        ∑ i ∈ Finset.univ.erase q,
          A x
            (Function.update
              (Function.update (fun j : Fin s => Y j x) q U) i
              ((cov (fun p : M => Y i p) x) (X x))) := by
        rw [hAtot]

theorem allBut0SFreezeNabla {s : ℕ}
    [T2Space M] [IsManifold I 1 M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (q : Fin s)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Y : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    {x : M}
    (hYzero : ∀ i : Fin s, i ≠ q → ((cov (fun p : M => Y i p) x) (X x)) = 0)
    (U : TangentSpace I x) :
    TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov (freezeAllBut0SField (I := I) (M := M) A q Y) x (vec2 (I := I) (X x) U) =
      TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov A x (Fin.cons (X x)
          (Function.update (fun i : Fin s => Y i x) q U)) := by
  rw [freezeNabla_leibniz (I := I) cov A q X Y U]
  have hsum :
      (∑ i ∈ Finset.univ.erase q,
          A x
            (Function.update
              (Function.update (fun j : Fin s => Y j x) q U) i
              ((cov (fun p : M => Y i p) x) (X x)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
    rw [hYzero i hiq]
    exact MetricTrace.metricTrace_tensor0S_update_zero (I := I) (A x) _ i
  rw [hsum, add_zero]

theorem freezeAllBut0SField_chartBasis_contMDiffOn
    {q : Nat}
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) q)
    (r : Fin q)
    (V : Fin q -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (a : M) (j : Fin (Module.finrank Real E)) :
    ContMDiffOn I 𝓘(Real) ∞
      (fun y : M =>
        freezeAllBut0SField (I := I) (M := M) A r V y
          (fun _ : Fin 1 => Coordinates.Frame.chartBasisVecFiber (I := I) a j y))
      (chartAt H a).source := by
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hvec :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
        (fun z : M =>
          TotalSpace.mk' E (E := fun p : M => TangentSpace I p) z
            (Coordinates.Frame.chartBasisVecFiber (I := I) a j z)) y :=
    (Coordinates.Frame.chartBasisVec_contMDiffOn (I := I) a j).contMDiffAt
      ((trivializationAt E (TangentSpace I) a).open_baseSet.mem_nhds (by
        rw [Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source (I := I) (M := M)]
        exact hy))
  exact TensorField.Multilinear.Bundle.contMDiffAt_section_apply
    (𝕜 := Real) (I := I) (M := M) (n := 1)
    (x₀ := y)
    (T := fun z : M => freezeAllBut0SField (I := I) (M := M) A r V z)
    ((freezeAllBut0SField (I := I) (M := M) A r V).contMDiff y)
    (v := fun _ : Fin 1 => fun z : M => Coordinates.Frame.chartBasisVecFiber (I := I) a j z)
    (fun _ => hvec)

end DifferentialGeometry.Geometry.Metric
