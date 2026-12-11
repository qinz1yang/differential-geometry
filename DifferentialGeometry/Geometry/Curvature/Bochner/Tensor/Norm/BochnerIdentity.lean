module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.PartialEvaluation
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm.Decomposition
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SInnerLeibniz
public import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

@[expose] public section

open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry
namespace Geometry.Curvature.Bochner.Tensor.Norm

noncomputable section

open scoped Manifold ContDiff BigOperators Topology


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

noncomputable def partialEval0SField {s : ℕ}
    (nablaT : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _)) :
    TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s :=
  (ContMDiffSection.mk
      (fun y : M => TensorNabla.Tensor0S.tensor0SPartialEval I M
        (fun b => nablaT b) (fun b => Y b) y)
      (TensorNabla.Tensor0S.contMDiff_tensor0SPartialEval (I := I) (M := M) (s := s)
        (T := fun b => nablaT b) nablaT.contMDiff (Y := fun b => Y b) Y.contMDiff) :
    letI := TensorField.tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s
    Cₛ^∞⟮I; TensorField.Tensor0SModel s Real E, (fun x : M => TensorField.Tensor0SSpace s I x)⟯)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem partialEval0SField_apply {s : ℕ}
    (nablaT : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (y : M) :
    partialEval0SField (I := I) nablaT Y y =
      TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s y (nablaT y) (Y y) := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem inner0S_mdiff {s : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (A B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x : M) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y s (A y) (B y)) x := by
  classical
  set Idx : Type := DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E
    with hIdx
  set frame : Idx -> (y : M) -> TangentSpace I y :=
    DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x with hframe
  set U : M -> Idx -> Idx -> Real :=
    fun y i j =>
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent
        (I := I) g x i j (extChartAt I x y) with hU
  set cA : M -> (Fin s -> Idx) -> Real :=
    fun y I0 => A y (fun a => frame (I0 a) y) with hcAdef
  set cB : M -> (Fin s -> Idx) -> Real :=
    fun y J0 => B y (fun a => frame (J0 a) y) with hcBdef
  have hx : x ∈ DifferentialGeometry.Geometry.Coordinates.coordinateFrameSet (I := I) x :=
    DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt_mem (I := I) x
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := inferInstance
  have hUmdiff : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => U y i j) x := by
    intro i j
    simpa [U, Idx] using
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.gInvComp_mdiffAt (I := I) g x i j
  have hcAmdiff : ∀ I0 : Fin s -> Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => cA y I0) x := by
    intro I0
    have h := DifferentialGeometry.Geometry.Coordinates.NablaComponents.tensor0S_eval_coordinateFrame_contMDiffAt
      (I := I) (𝕜 := Real) A x I0
    exact h.mdifferentiableAt (by simp)
  have hcBmdiff : ∀ J0 : Fin s -> Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => cB y J0) x := by
    intro J0
    have h := DifferentialGeometry.Geometry.Coordinates.NablaComponents.tensor0S_eval_coordinateFrame_contMDiffAt
      (I := I) (𝕜 := Real) B x J0
    exact h.mdifferentiableAt (by simp)
  have hlocal :
      (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y s (A y) (B y)) =ᶠ[𝓝 x]
        fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.coordContract (U y) (cA y) (cB y) := by
    filter_upwards
      [(DifferentialGeometry.Geometry.Coordinates.coordinateFrameSet_open (I := I) x).mem_nhds hx]
      with y hy
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_eq_coord (I := I) g y s
      (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtBasis (I := I) x hy)
      (U y) (DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.gInvBasisAt (I := I) g x hy)
      (A y) (B y)]
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.coordContract_eq_coordInner0S (I := I) (U y) (A y) (B y)
      (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtBasis (I := I) x hy)]
    refine congrArg₂ (fun f h => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.coordContract (U y) f h) ?_ ?_
    · funext I0
      simp only [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent, cA, frame]
      refine congrArg (fun w => A y w) ?_
      funext a
      rw [DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt_basis_apply]
    · funext J0
      simp only [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent, cB, frame]
      refine congrArg (fun w => B y w) ?_
      funext a
      rw [DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt_basis_apply]
  have hcontr :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.coordContract (U y) (cA y) (cB y)) x := by
    have hprodU : ∀ (I0 J0 : Fin s -> Idx),
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => ∏ a : Fin s, U y (I0 a) (J0 a)) x := by
      intro I0 J0
      have := MDifferentiableAt.prod (I := I) (𝕜 := Real)
        (f := fun a => fun y : M => U y (I0 a) (J0 a))
        (t := (Finset.univ : Finset (Fin s))) (z := x)
        (fun a _ => hUmdiff (I0 a) (J0 a))
      simpa [Finset.prod_fn] using this
    have hsummand : ∀ I0 J0 : Fin s -> Idx,
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) x :=
      fun I0 J0 => ((hprodU I0 J0).mul (hcAmdiff I0)).mul (hcBmdiff J0)
    have hinner : ∀ I0 : Fin s -> Idx,
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => ∑ J0 : Fin s -> Idx,
            (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) x := by
      intro I0
      have hsum := MDifferentiableAt.sum
        (I := I) (t := (Finset.univ : Finset (Fin s -> Idx)))
        (f := fun J0 => fun y : M => (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0)
        (fun J0 _ => hsummand I0 J0)
      have heqfun :
          (Finset.univ : Finset (Fin s -> Idx)).sum
              (fun J0 => fun y : M =>
                (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) =
            fun y : M => ∑ J0 : Fin s -> Idx,
              (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0 := by
        funext y; rw [Finset.sum_apply]
      rwa [heqfun] at hsum
    have hsumI := MDifferentiableAt.sum
      (I := I) (t := (Finset.univ : Finset (Fin s -> Idx)))
      (f := fun I0 => fun y : M => ∑ J0 : Fin s -> Idx,
        (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0)
      (fun I0 _ => hinner I0)
    have heqfun :
        (Finset.univ : Finset (Fin s -> Idx)).sum
            (fun I0 => fun y : M => ∑ J0 : Fin s -> Idx,
              (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) =
          fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.coordContract (U y) (cA y) (cB y) := by
      funext y
      rw [Finset.sum_apply]
      rfl
    rwa [heqfun] at hsumI
  exact hcontr.congr_of_eventuallyEq hlocal

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem nabla_partialEval0S {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (nablaT : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (h2 : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) cov nablaT nabla2T)
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) :
    TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov X (partialEval0SField (I := I) nablaT Y) x =
      freezeFirstTwoArgs0S (I := I) (nabla2T x) (X x) (Y x) +
        TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x)
          ((cov (fun y : M => Y y) x) (X x)) := by
  classical
  set B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s := partialEval0SField (I := I) nablaT Y with hBdef
  ext v
  let V : Fin s -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    fun a =>
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (v a)).choose
  have hV : ∀ a : Fin s, V a x = v a := fun a =>
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (v a)).choose_spec
  have hVx : (fun a : Fin s => V a x) = v := funext hV
  let V3 : Fin (s + 1) -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) := Fin.cons Y V
  have hfree_raw :=
    TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (I := I) cov X V B x
  have htot_raw :=
    TensorNabla.Iterated.TotalNabla0SRealizes.eval_smooth_slots (I := I) h2 X V3 x
  set D : Real :=
    mvfderiv (I := I)
      (fun p : M => nablaT p (fun a : Fin (s + 1) => V3 a p)) x (X x) with hDdef
  have hV30 : ∀ p : M, V3 0 p = Y p := fun p => by
    simp only [V3, Fin.cons_zero]
  have hV3succ : ∀ (b : Fin s) (p : M), V3 b.succ p = V b p := fun b p => by
    simp only [V3, Fin.cons_succ]
  have hBeval : ∀ (p : M) (w : Fin s -> TangentSpace I p),
      B p w = nablaT p (Fin.cons (Y p) w) := by
    intro p w
    rw [hBdef, partialEval0SField_apply]
    exact tensor0S_curry_apply_cons (I := I) s (nablaT p) (Y p) w
  have hDfree :
      mvfderiv (I := I)
          (fun p : M => B p (fun a : Fin s => V a p)) x (X x) = D := by
    rw [hDdef]
    refine DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.deriv_congr_nhds
      (I := I) (X x) ?_
    filter_upwards with p
    rw [hBeval p (fun a : Fin s => V a p)]
    congr 1
    funext a
    refine Fin.cases ?_ (fun b => ?_) a
    · rw [Fin.cons_zero, hV30 p]
    · rw [Fin.cons_succ, hV3succ b p]
  have hLHS :
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          s cov X B x v =
        D - ∑ b : Fin s,
          B x (Function.update (fun a : Fin s => V a x) b
            ((cov (fun p : M => V b p) x) (X x))) := by
    rw [← hVx]
    rw [hfree_raw, hDfree]
  have hV3x : (fun a : Fin (s + 1) => V3 a x) = Fin.cons (Y x) v := by
    funext a
    refine Fin.cases ?_ (fun b => ?_) a
    · rw [Fin.cons_zero]; exact hV30 x
    · rw [Fin.cons_succ, hV3succ b x]; exact hV b
  have hcorrSplit :
      (∑ a : Fin (s + 1),
          nablaT x (Function.update (fun a : Fin (s + 1) => V3 a x) a
            ((cov (fun p : M => V3 a p) x) (X x)))) =
        nablaT x (Fin.cons ((cov (fun p : M => Y p) x) (X x)) v) +
          ∑ b : Fin s,
            B x (Function.update (fun a : Fin s => V a x) b
              ((cov (fun p : M => V b p) x) (X x))) := by
    rw [Fin.sum_univ_succ]
    congr 1
    · rw [show (fun p : M => V3 0 p) = (fun p : M => Y p) from funext hV30]
      congr 1
      rw [hV3x]
      funext a
      refine Fin.cases ?_ (fun b => ?_) a
      · simp [Function.update]
      · simp [Function.update, Fin.cons_succ]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [show (fun p : M => V3 b.succ p) = (fun p : M => V b p) from funext (hV3succ b)]
      rw [hBeval x (Function.update (fun a : Fin s => V a x) b
        ((cov (fun p : M => V b p) x) (X x)))]
      congr 1
      rw [hV3x]
      rw [← Fin.cons_update]
      rw [hVx]
  have hRHStot :
      nabla2T x (Fin.cons (X x) (fun a : Fin (s + 1) => V3 a x)) =
        D - (nablaT x (Fin.cons ((cov (fun p : M => Y p) x) (X x)) v) +
          ∑ b : Fin s,
            B x (Function.update (fun a : Fin s => V a x) b
              ((cov (fun p : M => V b p) x) (X x)))) := by
    rw [htot_raw, hcorrSplit]
  have hfreeze :
      freezeFirstTwoArgs0S (I := I) (nabla2T x) (X x) (Y x) v =
        nabla2T x (Fin.cons (X x) (fun a : Fin (s + 1) => V3 a x)) := by
    rw [freezeFirstTwoArgs0S_apply, hV3x]
    congr 1
  have hcurry :
      TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x)
          ((cov (fun y : M => Y y) x) (X x)) v =
        nablaT x (Fin.cons ((cov (fun p : M => Y p) x) (X x)) v) :=
    tensor0S_curry_apply_cons (I := I) s (nablaT x)
      ((cov (fun p : M => Y p) x) (X x)) v
  change TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov X B x v =
    (freezeFirstTwoArgs0S (I := I) (nabla2T x) (X x) (Y x) +
        TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x)
          ((cov (fun y : M => Y y) x) (X x))) v
  rw [add_apply]
  rw [hLHS, hfreeze, hcurry, hRHStot]
  ring

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem freeze0S_deriv {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaT : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (hA : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov T nablaT)
    (h2 : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) cov nablaT nabla2T)
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) :
    mvfderiv (I := I)
        (fun y : M =>
          2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y s (partialEval0SField (I := I) nablaT Y y) (T y))
        x (X x) =
      2 *
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
            (freezeFirstTwoArgs0S (I := I) (nabla2T x) (X x) (Y x)) (T x) +
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x)
              ((cov (fun y : M => Y y) x) (X x))) (T x) +
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
            (partialEval0SField (I := I) nablaT Y x)
            (partialEval0SField (I := I) nablaT X x)) := by
  set B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s := partialEval0SField (I := I) nablaT Y with hBdef
  have hf : MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y s (B y) (T y)) x :=
    inner0S_mdiff (I := I) g B T x
  have hscale := congrArg (fun L => L (X x))
    (DifferentialGeometry.mvfderiv_const_mul I (2 : Real) hf)
  have hinner := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_nabla (I := I) cov g hmc B T X x
  have hAderiv :
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          s cov X T x =
        partialEval0SField (I := I) nablaT X x := by
    ext v
    rw [partialEval0SField_apply, tensor0S_curry_apply_cons]
    exact (TensorNabla.Iterated.TotalNabla0SRealizes.apply (I := I) hA X x v).symm
  have hBderiv := nabla_partialEval0S (I := I) cov nablaT nabla2T h2 X Y x
  have hadd : ∀ (P Q R : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) s x),
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s (P + Q) R =
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s P R + DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s Q R := by
    intro P Q R
    simp only [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_add, LinearMap.add_apply]
  calc
    mvfderiv (I := I)
        (fun y : M =>
          2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y s (B y) (T y)) x (X x)
        =
      2 * mvfderiv (I := I)
        (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y s (B y) (T y)) x (X x) := by
        simpa [Pi.smul_apply, smul_eq_mul] using hscale
    _ =
      2 *
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
            (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              s cov X B x) (T x) +
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s (B x)
            (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              s cov X T x)) := by
        rw [hinner]
    _ =
      2 *
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
            (freezeFirstTwoArgs0S (I := I) (nabla2T x) (X x) (Y x)) (T x) +
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x)
              ((cov (fun y : M => Y y) x) (X x))) (T x) +
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
            (partialEval0SField (I := I) nablaT Y x)
            (partialEval0SField (I := I) nablaT X x)) := by
        rw [hAderiv, hBderiv, hBdef, hadd]

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem du_normSq_apply {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaT : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (hA : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov T nablaT)
    (du : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1)
    (hdu : DuFieldRealizes (I := I)
      (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y s (T y)) du)
    {x : M} (W : TangentSpace I x) :
    du x (fun _ : Fin 1 => W) =
      2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
        (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x) W) (T x) := by
  obtain ⟨Wsec, hWsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x W
  have hAderiv :
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          s cov Wsec T x =
        TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x) (Wsec x) := by
    ext v
    rw [tensor0S_curry_apply_cons]
    exact (TensorNabla.Iterated.TotalNabla0SRealizes.apply (I := I) hA Wsec x v).symm
  calc
    du x (fun _ : Fin 1 => W)
        = differential1FormFun (I := I)
            (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y s (T y)) x (fun _ : Fin 1 => W) := by
          rw [hdu x]; rfl
    _ = mvfderiv (I := I)
          (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y s (T y)) x W :=
          differential1FormFun_apply_eq_mvfderiv
            (I := I) (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y s (T y)) x W
    _ = mvfderiv (I := I)
          (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y s (T y)) x (Wsec x) := by
          rw [hWsec]
    _ = 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
          (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            s cov Wsec T x) (T x) :=
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nabla (I := I) cov g hmc T Wsec x
    _ = 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x) W) (T x) := by
          rw [hAderiv, hWsec]

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem normSq0S_du_le {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaT : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (hA : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov T nablaT)
    (du : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1)
    (hdu : DuFieldRealizes (I := I)
      (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y s (T y)) du)
    (x : M) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 1 (du x) <=
      4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s (T x) *
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (nablaT x) := by
  classical
  obtain ⟨_mu, basis, hinv, _hinv', _hmu0, _hmu1⟩ :=
    exists_diagInv_of_equiv (I := I) g g x (C := 1) (by norm_num)
      (by intro v; simp)
  rw [normSq0S_identity_eq_sum_sq (I := I) g x 1 basis hinv]
  rw [sum_fin_one_fun]
  calc
    (∑ i,
        (TensorField.Coordinates.component0S (I := I) basis (du x) (fun _ : Fin 1 => i)) ^ 2) =
        ∑ i,
          (2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
              (nablaT x) (basis i)) (T x)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [TensorField.Coordinates.component0S_apply,
            du_normSq_apply (I := I) cov g hmc T nablaT hA du hdu (basis i)]
    _ <= ∑ i,
          4 *
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s
              (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                (nablaT x) (basis i)) *
              DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s (T x)) := by
          apply Finset.sum_le_sum
          intro i _
          calc
            (2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
                (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                  (nablaT x) (basis i)) (T x)) ^ 2 =
                4 * (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
                  (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                    (nablaT x) (basis i)) (T x)) ^ 2 := by ring
            _ <= 4 *
                (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s
                    (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                      (nablaT x) (basis i)) *
                  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s (T x)) :=
              mul_le_mul_of_nonneg_left
                (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_sq_le_mul (I := I) g x s
                  (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                    (nablaT x) (basis i)) (T x)) (by norm_num)
    _ = 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s (T x) *
          ∑ i, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
              (nablaT x) (basis i)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s (T x) *
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (nablaT x) := by
          rw [normSq0S_curry_sum (I := I) g x s basis hinv]

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem hess_norm0S {s : ℕ}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (Xb : Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (hfields : SmoothBasisFieldsAt (I := I) basis Xb)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaT : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (hA : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov T nablaT)
    (h2 : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) cov nablaT nabla2T)
    (du : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1)
    (normSecond : (y : M) ->
      TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (hdu : DuFieldRealizes (I := I)
      (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y s (T y)) du)
    (hHess : HessianRealizesNablaDuAt (I := I) cov du normSecond x) :
    TensorNormHessianProductInBasis (I := I) basis gInv (T x) (nablaT x)
      (nabla2T x) (normSecond x) := by
  classical
  intro i j
  have hfun :
      (fun y : M => du y (fun _ : Fin 1 => Xb j y)) =
        fun y : M =>
          2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y s
            (partialEval0SField (I := I) nablaT (Xb j) y) (T y) := by
    funext y
    rw [du_normSq_apply (I := I) cov g hmc T nablaT hA du hdu (Xb j y)]
    rw [partialEval0SField_apply]
  have hnablaDu :
      nablaDuAt (I := I) cov (Xb i) du x (fun _ : Fin 1 => basis j) =
        mvfderiv (I := I) (fun y : M => du y (fun _ : Fin 1 => Xb j y))
          x (Xb i x) -
        du x (fun _ : Fin 1 => (cov (fun y : M => Xb j y) x) (Xb i x)) := by
    have h := DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm.nabla0SFun_one_eval_smooth_slots
      (I := I) cov (Xb i) (Xb j) du x
    simpa [nablaDuAt, hfields j] using h
  have hder := freeze0S_deriv (I := I) cov g hmc T nablaT nabla2T hA h2
    (Xb i) (Xb j) x
  have hcorr := du_normSq_apply (I := I) cov g hmc T nablaT hA du hdu
    ((cov (fun y : M => Xb j y) x) (Xb i x))
  have hraw :
      normSecond x (vec2 (I := I) (basis i) (basis j)) =
        2 *
          (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
              (freezeFirstTwoArgs0S (I := I) (nabla2T x) (basis i) (basis j))
              (T x) +
            DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
              (partialEval0SField (I := I) nablaT (Xb j) x)
              (partialEval0SField (I := I) nablaT (Xb i) x)) := by
    calc
      normSecond x (vec2 (I := I) (basis i) (basis j))
          = normSecond x (vec2 (I := I) (Xb i x) (basis j)) := by
              rw [hfields i]
      _ = nablaDuAt (I := I) cov (Xb i) du x (fun _ : Fin 1 => basis j) :=
              hHess (Xb i) (basis j)
      _ =
          mvfderiv (I := I) (fun y : M => du y (fun _ : Fin 1 => Xb j y))
            x (Xb i x) -
          du x (fun _ : Fin 1 => (cov (fun y : M => Xb j y) x) (Xb i x)) := hnablaDu
      _ =
          mvfderiv (I := I)
            (fun y : M =>
              2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g y s
                (partialEval0SField (I := I) nablaT (Xb j) y) (T y))
            x (Xb i x) -
          du x (fun _ : Fin 1 => (cov (fun y : M => Xb j y) x) (Xb i x)) := by
            rw [hfun]
      _ =
          2 *
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
                (freezeFirstTwoArgs0S (I := I) (nabla2T x) (Xb i x) (Xb j x))
                (T x) +
              DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
                (partialEval0SField (I := I) nablaT (Xb j) x)
                (partialEval0SField (I := I) nablaT (Xb i) x)) := by
            rw [hder, hcorr]
            ring
      _ =
          2 *
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
                (freezeFirstTwoArgs0S (I := I) (nabla2T x) (basis i) (basis j))
                (T x) +
              DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
                (partialEval0SField (I := I) nablaT (Xb j) x)
                (partialEval0SField (I := I) nablaT (Xb i) x)) := by
            rw [hfields i, hfields j]
  rw [hraw]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_eq_coord (I := I) g x s basis gInv hinv
    (freezeFirstTwoArgs0S (I := I) (nabla2T x) (basis i) (basis j)) (T x)]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_symm (I := I) g x
    (partialEval0SField (I := I) nablaT (Xb j) x)
    (partialEval0SField (I := I) nablaT (Xb i) x)]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_eq_coord (I := I) g x s basis gInv hinv
    (partialEval0SField (I := I) nablaT (Xb i) x)
    (partialEval0SField (I := I) nablaT (Xb j) x)]
  rw [partialEval0SField_apply, partialEval0SField_apply, hfields i, hfields j]

end

end Geometry.Curvature.Bochner.Tensor.Norm

namespace Geometry
namespace Curvature

open scoped Manifold ContDiff BigOperators Topology

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem laplacian_normSq_eq_two_inner_traceNablaSq_add_two_normCovGrad {s : ℕ}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaT : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (hA : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov T nablaT)
    (h2 : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) cov nablaT nabla2T)
    (du : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1)
    (normSecond : (y : M) ->
      TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (hdu : DuFieldRealizes (I := I)
      (fun y : M => normSq0S (I := I) g y s (T y)) du)
    (hHess : HessianRealizesNablaDuAt (I := I) cov du normSecond x) :
    roughLap0SAt (I := I) (M := M) (s := 0) basis gInv (normSecond x) Fin.elim0 =
      2 * inner0S (I := I) g x s
            (metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2T x)) (T x) +
        2 * normSq0S (I := I) g x (s + 1) (nablaT x) := by
  classical
  let X : Idx → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    fun i =>
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (basis i)).choose
  have hX : SmoothBasisFieldsAt (I := I) basis X := by
    intro i
    exact (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis i)).choose_spec
  have hprod := DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm.hess_norm0S
    (I := I) cov g hmc basis gInv hinv X hX T nablaT nabla2T hA h2 du normSecond hdu hHess
  have hsplit := DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm.tensorNormBochnerSplit
    (I := I) g basis gInv hinv (T x) (nablaT x) (nabla2T x) (normSecond x) hprod
  change metricTrace0S2InBasis (I := I) basis gInv (normSecond x) Fin.elim0 =
    2 * inner0S (I := I) g x s
          (metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2T x)) (T x) +
      2 * normSq0S (I := I) g x (s + 1) (nablaT x)
  exact hsplit

end

end Curvature
end Geometry
end DifferentialGeometry
