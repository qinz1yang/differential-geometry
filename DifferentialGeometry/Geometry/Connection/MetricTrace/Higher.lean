module

public import DifferentialGeometry.Geometry.Connection.MetricTrace.Connection
public import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Connection.OneJet

public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Geometry.Connection.MetricTrace

noncomputable section

open _root_.Bundle DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated Filter
open DifferentialGeometry.Geometry.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem headFreezeNabla
    [T2Space M] [IsManifold I 1 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3)
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    {x : M}
    (hYzero : ((cov (fun p : M => Y p) x) (X x)) = 0)
    (U V : TangentSpace I x) :
    let B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2 :=
      freezeHeadFieldOfRankThree (I := I) (M := M) A Y
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B x (vec3 (I := I) (X x) U V) =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov A x (vec4 (I := I) (X x) (Y x) U V) := by
  classical
  let B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    freezeHeadFieldOfRankThree (I := I) (M := M) A Y
  obtain ⟨Usec, hUsec, hUcov⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x U
  obtain ⟨Vsec, hVsec, hVcov⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x V
  let V2 : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | ⟨0, _⟩ => Usec
    | ⟨1, _⟩ => Vsec
  let V3 : Fin 3 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | ⟨0, _⟩ => Y
    | ⟨1, _⟩ => Usec
    | ⟨2, _⟩ => Vsec
  have hBtot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov X B x (vec2 (I := I) U V)
  have hAtot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 3 cov X A x (vec3 (I := I) (Y x) U V)
  have hBeval :=
    TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V2 B x
  have hAeval :=
    TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V3 A x
  have hderiv :
      mvfderiv (I := I)
          (fun p : M => B p (fun a : Fin 2 => V2 a p)) x (X x) =
        mvfderiv (I := I)
          (fun p : M => A p (fun a : Fin 3 => V3 a p)) x (X x) := by
    have hfun :
        (fun p : M => B p (fun a : Fin 2 => V2 a p)) =
          fun p : M => A p (fun a : Fin 3 => V3 a p) := by
      funext p
      have hV2p :
          (fun a : Fin 2 => V2 a p) =
            vec2 (I := I) (Usec p) (Vsec p) := by
        funext a
        fin_cases a <;> rfl
      have hV3p :
          (fun a : Fin 3 => V3 a p) =
            vec3 (I := I) (Y p) (Usec p) (Vsec p) := by
        funext a
        fin_cases a <;> rfl
      rw [hV2p, hV3p]
      change
        (((continuousMultilinearCurryLeftEquiv Real
            (fun _ : Fin (2 + 1) => TangentSpace I p) Real)
            ((TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) (2 + 1) p)
              (A p))
            (Y p))
            (vec2 (I := I) (Usec p) (Vsec p))) =
          A p (vec3 (I := I) (Y p) (Usec p) (Vsec p))
      rw [continuousMultilinearCurryLeftEquiv_apply]
      rw [metricTrace_finCons_vec2_eq_vec3]
      rfl
    rw [hfun]
  have hBcorr :
      (∑ a : Fin 2,
        B x
          (Function.update (fun b : Fin 2 => V2 b x) a
            ((cov (fun p : M => V2 a p) x) (X x)))) = 0 := by
    rw [Fin.sum_univ_two]
    simp [V2, hUcov X, hVcov X, metricTrace_tensor0S_update_zero]
  have hAcorr :
      (∑ a : Fin 3,
        A x
          (Function.update (fun b : Fin 3 => V3 b x) a
            ((cov (fun p : M => V3 a p) x) (X x)))) = 0 := by
    rw [Fin.sum_univ_three]
    simp [V3, hYzero, hUcov X, hVcov X, metricTrace_tensor0S_update_zero]
  calc
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B x (vec3 (I := I) (X x) U V)
        =
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov X B x (vec2 (I := I) U V) := by
        simpa [metricTrace_finCons_vec2_eq_vec3 (I := I), hUsec, hVsec] using hBtot
    _ =
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov X A x (vec3 (I := I) (Y x) U V) := by
        have hV2x :
            (fun a : Fin 2 => V2 a x) = vec2 (I := I) U V := by
          funext a
          fin_cases a <;> simp [V2, hUsec, hVsec, DifferentialGeometry.Geometry.Curvature.vec2]
        have hV3x :
            (fun a : Fin 3 => V3 a x) =
              vec3 (I := I) (Y x) U V := by
          funext a
          fin_cases a <;> simp [V3, hUsec, hVsec, DifferentialGeometry.Geometry.Curvature.vec3]
        rw [← hV2x, ← hV3x]
        rw [hBeval, hAeval, hderiv, hBcorr, hAcorr]
    _ =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov A x (vec4 (I := I) (X x) (Y x) U V) := by
        simpa [metricTrace_finCons_vec3_eq_vec4 (I := I)] using hAtot.symm

theorem hessian_metricTrace_eq_sum_secondCovariantDerivative
    [T2Space M] [IsManifold I 1 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (X Y : TangentSpace I x) :
    let traceA : M -> Real := fun y => metricTracePair0SAt (I := I) g (A y)
    let htrace : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) traceA :=
      trace02_smooth (I := I) g A
    let HessTrace := hessianSec (I := I) cov hcov traceA htrace
    let nablaA :=
      totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov A (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          2 cov hcov A)
    let nabla2A :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov nablaA x
    HessTrace x (vec2 (I := I) X Y) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * nabla2A (vec4 (I := I) X Y (basis i) (basis j)) := by
  classical
  let traceA : M -> Real := fun y => metricTracePair0SAt (I := I) g (A y)
  let htrace : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) traceA :=
    trace02_smooth (I := I) g A
  let HessTrace := hessianSec (I := I) cov hcov traceA htrace
  let nablaA :=
    totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov A (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        2 cov hcov A)
  let nabla2A :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 cov nablaA x
  obtain ⟨Xsec, hXsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x X
  obtain ⟨Ysec, hYsec, hYcov⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x Y
  let B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    freezeHeadFieldOfRankThree (I := I) (M := M) nablaA Ysec
  have hfirst :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov A nablaA := by
    simpa [nablaA] using
      (totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov A
        (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          2 cov hcov A))
  have hB_eq_nabla (p : M) :
      B p =
        TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 cov Ysec A p := by
    let basisp := coordinateFrameAtToBasis (I := I) p
    apply TensorField.Coordinates.ext0S_basis (I := I) basisp
    intro slots
    have hslots :
        (fun a : Fin 2 => basisp (slots a)) =
          vec2 (I := I) (basisp (slots 0)) (basisp (slots 1)) := by
      funext a
      fin_cases a <;> rfl
    simp only [TensorField.Coordinates.component0S_apply]
    rw [hslots]
    have hreal := hfirst Ysec p
      (vec2 (I := I) (basisp (slots 0)) (basisp (slots 1)))
    have hcurry :
        B p (vec2 (I := I) (basisp (slots 0)) (basisp (slots 1))) =
          nablaA p (vec3 (I := I) (Ysec p)
            (basisp (slots 0)) (basisp (slots 1))) := by
      change
        (((continuousMultilinearCurryLeftEquiv Real
            (fun _ : Fin (2 + 1) => TangentSpace I p) Real)
            ((TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) (2 + 1) p)
              (nablaA p))
            (Ysec p))
            (vec2 (I := I) (basisp (slots 0)) (basisp (slots 1)))) =
          nablaA p (vec3 (I := I) (Ysec p) (basisp (slots 0)) (basisp (slots 1)))
      rw [continuousMultilinearCurryLeftEquiv_apply]
      rw [metricTrace_finCons_vec2_eq_vec3]
      rfl
    rw [hcurry]
    simpa [metricTrace_finCons_vec2_eq_vec3 (I := I)] using hreal
  have hdu_fun :
      (fun p : M =>
          duSec (I := I) traceA htrace p (fun _ : Fin 1 => Ysec p)) =
        fun p : M => metricTracePair0SAt (I := I) g (B p) := by
    funext p
    have hd := differential_metricTrace_eq_metricTrace_nabla (I := I) (M := M) cov g hmc A Ysec p
    dsimp [traceA] at hd
    rw [duSec_apply]
    change differential1FormFun (I := I)
        (fun y : M => metricTracePair0SAt (I := I) g (A y)) p
        (fun _ : Fin 1 => Ysec p) =
      metricTracePair0SAt (I := I) g (B p)
    rw [hd]
    rw [hB_eq_nabla p]
    rfl
  have hHessEval :=
    hessianSec_nabla (I := I) cov hcov traceA htrace x Xsec (Ysec x)
  let V1 : Fin 1 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | _ => Ysec
  have heval :=
    TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov Xsec V1 (duSec (I := I) traceA htrace) x
  have hcorr :
      (∑ a : Fin 1,
        duSec (I := I) traceA htrace x
          (Function.update (fun b : Fin 1 => V1 b x) a
            ((cov (fun p : M => V1 a p) x) (Xsec x)))) = 0 := by
    rw [Fin.sum_univ_one]
    simp [V1, hYcov Xsec, metricTrace_tensor0S_update_zero]
  have hleft :
      HessTrace x (vec2 (I := I) X Y) =
        differential1FormFun (I := I)
          (fun y : M => metricTracePair0SAt (I := I) g (B y)) x
          (fun _ : Fin 1 => X) := by
    calc
      HessTrace x (vec2 (I := I) X Y)
          = HessTrace x (vec2 (I := I) (Xsec x) (Ysec x)) := by
              rw [hXsec, hYsec]
      _ =
        TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          1 cov Xsec (duSec (I := I) traceA htrace) x
          (fun _ : Fin 1 => Ysec x) := by
          simpa [HessTrace] using hHessEval
      _ =
        mvfderiv (I := I)
            (fun p : M =>
              duSec (I := I) traceA htrace p (fun a : Fin 1 => V1 a p))
            x (Xsec x) := by
          have hV1x :
              (fun a : Fin 1 => V1 a x) = fun _ : Fin 1 => Ysec x := by
            funext a
            fin_cases a
            rfl
          rw [← hV1x]
          rw [heval, hcorr]
          ring
      _ =
        mvfderiv (I := I)
            (fun y : M => metricTracePair0SAt (I := I) g (B y))
            x (Xsec x) := by
          rw [hdu_fun]
      _ =
        differential1FormFun (I := I)
          (fun y : M => metricTracePair0SAt (I := I) g (B y)) x
          (fun _ : Fin 1 => X) := by
          simp [differential1FormFun_apply_eq_mvfderiv, hXsec]
  have htraceB := differential_metricTrace_eq_metricTrace_nabla (I := I) (M := M) cov g hmc B Xsec x
  have htraceB_sum :
      metricTracePair0SAt (I := I) g
          (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov Xsec B x) =
        ∑ i : Idx, ∑ j : Idx,
          gInv i j *
            TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              2 cov Xsec B x (vec2 (I := I) (basis i) (basis j)) := by
    exact metricTracePair0SAt_eq_sum_basis
      (I := I) g basis gInv hinv
      (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov Xsec B x)
  calc
    HessTrace x (vec2 (I := I) X Y)
        =
      differential1FormFun (I := I)
        (fun y : M => metricTracePair0SAt (I := I) g (B y)) x
        (fun _ : Fin 1 => X) := hleft
    _ =
      metricTracePair0SAt (I := I) g
        (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 cov Xsec B x) := by
        simpa [hXsec] using htraceB
    _ =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 cov Xsec B x (vec2 (I := I) (basis i) (basis j)) :=
        htraceB_sum
    _ =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * nabla2A (vec4 (I := I) X Y (basis i) (basis j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hfreeze :=
          headFreezeNabla (I := I) (M := M) cov nablaA Xsec Ysec
            (hYcov Xsec) (basis i) (basis j)
        have hBtot :=
          totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
            (I := I) (M := M) 2 cov Xsec B x
            (vec2 (I := I) (basis i) (basis j))
        have hBtot' :
            TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                2 cov Xsec B x (vec2 (I := I) (basis i) (basis j)) =
              totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I)
                (M := M) 2 cov B x
                (vec3 (I := I) (Xsec x) (basis i) (basis j)) := by
          simpa [metricTrace_finCons_vec2_eq_vec3 (I := I)] using hBtot.symm
        have h := hBtot'.trans hfreeze
        simpa [B, nabla2A, hXsec, hYsec, metricTrace_finCons_vec2_eq_vec3 (I := I)] using h

private theorem tailFreezeNabla
    [T2Space M] [IsManifold I 1 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (X Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    {x : M}
    (hYzero : ((cov (fun p : M => Y p) x) (X x)) = 0)
    (hZzero : ((cov (fun p : M => Z p) x) (X x)) = 0)
    (U V : TangentSpace I x) :
    let B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2 :=
      freezeTailFieldOfRankFour (I := I) (M := M) A Y Z
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B x (vec3 (I := I) (X x) U V) =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov A x (Fin.cons (X x) (vec4 (I := I) U V (Y x) (Z x))) := by
  classical
  let B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    freezeTailFieldOfRankFour (I := I) (M := M) A Y Z
  obtain ⟨Usec, hUsec, hUcov⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x U
  obtain ⟨Vsec, hVsec, hVcov⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x V
  let V2 : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | ⟨0, _⟩ => Usec
    | ⟨1, _⟩ => Vsec
  let V4 : Fin 4 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | ⟨0, _⟩ => Usec
    | ⟨1, _⟩ => Vsec
    | ⟨2, _⟩ => Y
    | ⟨3, _⟩ => Z
  have hBtot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov X B x (vec2 (I := I) U V)
  have hAtot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 4 cov X A x
      (vec4 (I := I) U V (Y x) (Z x))
  have hBeval :=
    TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V2 B x
  have hAeval :=
    TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V4 A x
  have hderiv :
      mvfderiv (I := I)
          (fun p : M => B p (fun a : Fin 2 => V2 a p)) x (X x) =
        mvfderiv (I := I)
          (fun p : M => A p (fun a : Fin 4 => V4 a p)) x (X x) := by
    have hfun :
        (fun p : M => B p (fun a : Fin 2 => V2 a p)) =
          fun p : M => A p (fun a : Fin 4 => V4 a p) := by
      funext p
      have hV2p :
          (fun a : Fin 2 => V2 a p) =
            vec2 (I := I) (Usec p) (Vsec p) := by
        funext a
        fin_cases a <;> rfl
      have hV4p :
          (fun a : Fin 4 => V4 a p) =
            vec4 (I := I) (Usec p) (Vsec p) (Y p) (Z p) := by
        funext a
        fin_cases a <;> rfl
      rw [hV2p, hV4p]
      simp [B, metricTrace_input_vec2_eq_vec4]
    rw [hfun]
  have hBcorr :
      (∑ a : Fin 2,
        B x
          (Function.update (fun b : Fin 2 => V2 b x) a
            ((cov (fun p : M => V2 a p) x) (X x)))) = 0 := by
    rw [Fin.sum_univ_two]
    simp [V2, hUcov X, hVcov X, metricTrace_tensor0S_update_zero]
  have hAcorr :
      (∑ a : Fin 4,
        A x
          (Function.update (fun b : Fin 4 => V4 b x) a
            ((cov (fun p : M => V4 a p) x) (X x)))) = 0 := by
    rw [Fin.sum_univ_four]
    simp [V4, hUcov X, hVcov X, hYzero, hZzero, metricTrace_tensor0S_update_zero]
  calc
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B x (vec3 (I := I) (X x) U V)
        =
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov X B x (vec2 (I := I) U V) := by
        simpa [metricTrace_finCons_vec2_eq_vec3 (I := I), hUsec, hVsec] using hBtot
    _ =
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov X A x (vec4 (I := I) U V (Y x) (Z x)) := by
        have hV2x :
            (fun a : Fin 2 => V2 a x) = vec2 (I := I) U V := by
          funext a
          fin_cases a <;> simp [V2, hUsec, hVsec, DifferentialGeometry.Geometry.Curvature.vec2]
        have hV4x :
            (fun a : Fin 4 => V4 a x) =
              vec4 (I := I) U V (Y x) (Z x) := by
          funext a
          fin_cases a <;> simp [V4, hUsec, hVsec, DifferentialGeometry.Geometry.Curvature.vec4]
        rw [← hV2x, ← hV4x]
        rw [hBeval, hAeval, hderiv, hBcorr, hAcorr]
    _ =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov A x (Fin.cons (X x) (vec4 (I := I) U V (Y x) (Z x))) := by
        simpa [hUsec, hVsec] using hAtot.symm

private theorem middleFreezeNabla
    [T2Space M] [IsManifold I 1 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (X Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    {x : M}
    (hYzero : ((cov (fun p : M => Y p) x) (X x)) = 0)
    (hZzero : ((cov (fun p : M => Z p) x) (X x)) = 0)
    (U V : TangentSpace I x) :
    let B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2 :=
      freezeMiddleFieldOfRankFour (I := I) (M := M) A Y Z
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B x (vec3 (I := I) (X x) U V) =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov A x (Fin.cons (X x) (vec4 (I := I) U (Y x) (Z x) V)) := by
  classical
  let B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    freezeMiddleFieldOfRankFour (I := I) (M := M) A Y Z
  obtain ⟨Usec, hUsec, hUcov⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x U
  obtain ⟨Vsec, hVsec, hVcov⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x V
  let V2 : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | ⟨0, _⟩ => Usec
    | ⟨1, _⟩ => Vsec
  let V4 : Fin 4 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | ⟨0, _⟩ => Usec
    | ⟨1, _⟩ => Y
    | ⟨2, _⟩ => Z
    | ⟨3, _⟩ => Vsec
  have hBtot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov X B x (vec2 (I := I) U V)
  have hAtot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 4 cov X A x
      (vec4 (I := I) U (Y x) (Z x) V)
  have hBeval :=
    TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V2 B x
  have hAeval :=
    TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V4 A x
  have hderiv :
      mvfderiv (I := I)
          (fun p : M => B p (fun a : Fin 2 => V2 a p)) x (X x) =
        mvfderiv (I := I)
          (fun p : M => A p (fun a : Fin 4 => V4 a p)) x (X x) := by
    have hfun :
        (fun p : M => B p (fun a : Fin 2 => V2 a p)) =
          fun p : M => A p (fun a : Fin 4 => V4 a p) := by
      funext p
      have hV2p :
          (fun a : Fin 2 => V2 a p) =
            vec2 (I := I) (Usec p) (Vsec p) := by
        funext a
        fin_cases a <;> rfl
      have hV4p :
          (fun a : Fin 4 => V4 a p) =
            vec4 (I := I) (Usec p) (Y p) (Z p) (Vsec p) := by
        funext a
        fin_cases a <;> rfl
      rw [hV2p, hV4p]
      simp only [B, freezeMiddleFieldOfRankFour_apply, freezeFirstTwo0S_apply]
      rw [metricTrace_input_vec2_eq_vec4]
      change (A p) (fun i =>
        vec4 (I := I) (Usec p) (Vsec p) (Y p) (Z p) (covariantFourTracePerm i)) = _
      apply congrArg (A p)
      funext q
      fin_cases q <;> simp [covariantFourTracePerm, DifferentialGeometry.Geometry.Curvature.vec4]
    rw [hfun]
  have hBcorr :
      (∑ a : Fin 2,
        B x
          (Function.update (fun b : Fin 2 => V2 b x) a
            ((cov (fun p : M => V2 a p) x) (X x)))) = 0 := by
    rw [Fin.sum_univ_two]
    simp [V2, hUcov X, hVcov X, metricTrace_tensor0S_update_zero]
  have hAcorr :
      (∑ a : Fin 4,
        A x
          (Function.update (fun b : Fin 4 => V4 b x) a
            ((cov (fun p : M => V4 a p) x) (X x)))) = 0 := by
    rw [Fin.sum_univ_four]
    simp [V4, hUcov X, hYzero, hZzero, hVcov X, metricTrace_tensor0S_update_zero]
  calc
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B x (vec3 (I := I) (X x) U V)
        =
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov X B x (vec2 (I := I) U V) := by
        simpa [metricTrace_finCons_vec2_eq_vec3 (I := I), hUsec, hVsec] using hBtot
    _ =
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov X A x (vec4 (I := I) U (Y x) (Z x) V) := by
        have hV2x :
            (fun a : Fin 2 => V2 a x) = vec2 (I := I) U V := by
          funext a
          fin_cases a <;> simp [V2, hUsec, hVsec, DifferentialGeometry.Geometry.Curvature.vec2]
        have hV4x :
            (fun a : Fin 4 => V4 a x) =
              vec4 (I := I) U (Y x) (Z x) V := by
          funext a
          fin_cases a <;> simp [V4, hUsec, hVsec, DifferentialGeometry.Geometry.Curvature.vec4]
        rw [← hV2x, ← hV4x]
        rw [hBeval, hAeval, hderiv, hBcorr, hAcorr]
    _ =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov A x (Fin.cons (X x) (vec4 (I := I) U (Y x) (Z x) V)) := by
        simpa [hUsec, hVsec] using hAtot.symm

theorem nabla_metricTraceCovariantFourField
    [T2Space M] [IsManifold I 1 M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (X Y Z : TangentSpace I x) :
    let traceA := metricTraceCovariantFourField (I := I) (M := M) g A
    let nablaA :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov A x
    let nablaTraceA :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov traceA x
    nablaTraceA (vec3 (I := I) X Y Z) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * nablaA (Fin.cons X (vec4 (I := I) (basis i) Y Z (basis j))) := by
  classical
  let traceA := metricTraceCovariantFourField (I := I) (M := M) g A
  let nablaA :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 cov A x
  let nablaTraceA :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov traceA x
  obtain ⟨Xsec, hXsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x X
  obtain ⟨Ysec, hYsec, hYcov⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x Y
  obtain ⟨Zsec, hZsec, hZcov⟩ :=
    TensorNabla.exists_cov_zero_at_apply (I := I) cov x Z
  let B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    freezeMiddleFieldOfRankFour (I := I) (M := M) A Ysec Zsec
  let traceB : M -> Real := fun y => metricTracePair0SAt (I := I) g (B y)
  let dTraceB := differential1FormFun (I := I) traceB x
  let V2 : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)
    | ⟨0, _⟩ => Ysec
    | ⟨1, _⟩ => Zsec
  have htot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov Xsec traceA x (vec2 (I := I) Y Z)
  have heval :=
    TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov Xsec V2 traceA x
  have hfun :
      (fun p : M => traceA p (fun a : Fin 2 => V2 a p)) = traceB := by
    funext p
    have hV2p :
        (fun a : Fin 2 => V2 a p) = vec2 (I := I) (Ysec p) (Zsec p) := by
      funext a
      fin_cases a <;> rfl
    rw [hV2p]
    simp [traceA, traceB, B, metricTraceFirstTwo0SAt]
  have hcorr :
      (∑ a : Fin 2,
        traceA x
          (Function.update (fun b : Fin 2 => V2 b x) a
            ((cov (fun p : M => V2 a p) x) (Xsec x)))) = 0 := by
    rw [Fin.sum_univ_two]
    simp [traceA, V2, hYcov Xsec, hZcov Xsec, metricTrace_tensor0S_update_zero]
  have hleft :
      nablaTraceA (vec3 (I := I) X Y Z) =
        dTraceB (fun _ : Fin 1 => X) := by
    calc
      nablaTraceA (vec3 (I := I) X Y Z)
          =
        TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 cov Xsec traceA x (vec2 (I := I) Y Z) := by
          simpa [nablaTraceA, hXsec, metricTrace_finCons_vec2_eq_vec3 (I := I)] using htot
      _ = mvfderiv (I := I) traceB x (Xsec x) := by
          have hV2x :
              (fun a : Fin 2 => V2 a x) = vec2 (I := I) Y Z := by
            funext a
            fin_cases a <;> simp [V2, hYsec, hZsec, DifferentialGeometry.Geometry.Curvature.vec2]
          rw [← hV2x]
          rw [heval, hcorr]
          rw [hfun]
          ring
      _ = dTraceB (fun _ : Fin 1 => X) := by
          simp [dTraceB, differential1FormFun_apply_eq_mvfderiv, hXsec]
  have htrace02 :
      dTraceB (fun _ : Fin 1 => X) =
        ∑ i : Idx, ∑ j : Idx,
          gInv i j *
            (totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              2 cov B x) (vec3 (I := I) X (basis i) (basis j)) := by
    simpa [B, traceB, dTraceB] using
      differential_metricTrace_eq_trace_totalNabla_inBasis (I := I) (M := M) cov g hmc B basis gInv hinv X
  dsimp
  rw [hleft, htrace02]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun z : ℝ => gInv i j * z)
  have hfreeze :=
    middleFreezeNabla (I := I) (M := M) cov A Xsec Ysec Zsec
      (hYcov Xsec) (hZcov Xsec) (basis i) (basis j)
  simpa [B, nablaA, hXsec, hYsec, hZsec] using hfreeze

end

end DifferentialGeometry.Geometry.Connection.MetricTrace
