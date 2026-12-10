module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Metric.Family.CurvatureCoordinates
public import DifferentialGeometry.Geometry.Curvature.Coordinates.ChartRiemannTensor
public import DifferentialGeometry.Geometry.Metric.Family.RiemannTensorTimeDerivative

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.Hamilton
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Variation
public import DifferentialGeometry.Geometry.Curvature.Contractions.CurvatureAction

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Coordinates

open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

private def permAC : Equiv.Perm (Fin 4) where
  toFun := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 1 else 3
  invFun := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 1 else 3
  left_inv := by intro i; fin_cases i <;> simp
  right_inv := by intro i; fin_cases i <;> simp

private def permADBC : Equiv.Perm (Fin 4) where
  toFun := fun i ↦ if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 1 else 2
  invFun := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 3 else 1
  left_inv := by intro i; fin_cases i <;> simp
  right_inv := by intro i; fin_cases i <;> simp

private def permBA : Equiv.Perm (Fin 4) where
  toFun := fun i ↦ if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 2 else 3
  invFun := fun i ↦ if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 2 else 3
  left_inv := by intro i; fin_cases i <;> simp
  right_inv := by intro i; fin_cases i <;> simp

private def permBCA : Equiv.Perm (Fin 4) where
  toFun := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 0 else 3
  invFun := fun i ↦ if i = 0 then 2 else if i = 1 then 0 else if i = 2 then 1 else 3
  left_inv := by intro i; fin_cases i <;> simp
  right_inv := by intro i; fin_cases i <;> simp

private def permBDAC : Equiv.Perm (Fin 4) where
  toFun := fun i ↦ if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 0 else 2
  invFun := fun i ↦ if i = 0 then 2 else if i = 1 then 0 else if i = 2 then 3 else 1
  left_inv := by intro i; fin_cases i <;> simp
  right_inv := by intro i; fin_cases i <;> simp

private def reindex4 {x : M}
    (N : Tensor04At (I := I) (M := M) x) (e : Equiv.Perm (Fin 4)) :
    Tensor04At (I := I) (M := M) x :=
  N.domDomCongr e

private def ricciSharpCLM
    (g : SmoothRiemannianMetric I M) {x : M}
    (Ric : Tensor02At (I := I) (M := M) x) :
    TangentSpace I x →L[Real] TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    ((DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharpLinear (I := I) g x).comp
      (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x Ric).toLinearMap)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M]
  [T2Space M] in
@[simp] private theorem ricciSharpCLM_apply
    (g : SmoothRiemannianMetric I M) {x : M}
    (Ric : Tensor02At (I := I) (M := M) x)
    (X : TangentSpace I x) :
    ricciSharpCLM (I := I) g Ric X =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharp (I := I) g x
        (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x Ric X) := by
  rfl

private def rawTensor
    (g : SmoothRiemannianMetric I M) {x : M}
    (Ric : Tensor02At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x) :
    Tensor04At (I := I) (M := M) x :=
  Rm04.compContinuousLinearMap fun i ↦
    if i = 3 then ricciSharpCLM (I := I) g Ric
    else ContinuousLinearMap.id Real (TangentSpace I x)

private def hessVarTensor {x : M}
    (N : Tensor04At (I := I) (M := M) x) :
    Tensor04At (I := I) (M := M) x :=
  -N - reindex4 N permAC + reindex4 N permADBC +
    reindex4 N permBA + reindex4 N permBCA - reindex4 N permBDAC

private def varTensor
    (g : SmoothRiemannianMetric I M) {x : M}
    (N : Tensor04At (I := I) (M := M) x)
    (Ric : Tensor02At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x) :
    Tensor04At (I := I) (M := M) x :=
  hessVarTensor N - (2 : Real) • rawTensor (I := I) g Ric Rm04

private def solutionNablaRic
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3 :=
  TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    2 (S.connection t) (S.ricci t)
    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      2 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) (S.ricci t))

private def solutionNabla2Ric
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M) :
    Tensor04At (I := I) (M := M) x :=
  TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    3 (S.connection t) (solutionNablaRic (I := I) S t) x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem coordNab2_eq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (x₀ : M) (t : Real)
    (d a i j : CoordinateIdx (𝕜 := Real) E) :
    coordNab2Ric (I := I) S x₀ t x₀ d a i j =
      solutionNabla2Ric (I := I) S t x₀
        (vec4 (I := I)
          (coordinateFrameAt (I := I) x₀ d x₀)
          (coordinateFrameAt (I := I) x₀ a x₀)
          (coordinateFrameAt (I := I) x₀ i x₀)
          (coordinateFrameAt (I := I) x₀ j x₀)) := by
  rw [coordNab2Ric_eq_nabla2RicField (I := I) S x₀ t d a i j]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I 1 M]
  [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I ∞ M] in
private theorem tensor04_sum_last
    {Idx : Type*} [Fintype Idx] {x : M}
    (T : Tensor04At (I := I) (M := M) x)
    (A B C : TangentSpace I x)
    (coef : Idx → Real) (vecs : Idx → TangentSpace I x) :
    T (vec4 (I := I) A B C (∑ i : Idx, coef i • vecs i)) =
      ∑ i : Idx, coef i * T (vec4 (I := I) A B C (vecs i)) := by
  classical
  have hupd : ∀ Z : TangentSpace I x,
      vec4 (I := I) A B C Z =
        Function.update (vec4 (I := I) A B C (0 : TangentSpace I x)) 3 Z := by
    intro Z
    funext i
    fin_cases i <;> simp [vec4, Function.update]
  rw [hupd]
  rw [show T (Function.update (vec4 (I := I) A B C (0 : TangentSpace I x)) 3
        (∑ i : Idx, coef i • vecs i)) =
      T.toMultilinearMap (Function.update
        (vec4 (I := I) A B C (0 : TangentSpace I x)) 3
        (∑ i : Idx, coef i • vecs i)) from rfl]
  rw [T.toMultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show T.toMultilinearMap (Function.update
        (vec4 (I := I) A B C (0 : TangentSpace I x)) 3 (coef i • vecs i)) =
      T (Function.update
        (vec4 (I := I) A B C (0 : TangentSpace I x)) 3 (coef i • vecs i)) from rfl]
  rw [T.map_update_smul, ← hupd]
  simp [smul_eq_mul]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I 1 M]
  [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem invContract
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (d : Idx) (F : Idx → Real) :
    (∑ p : Idx, (∑ l : Idx, gInv p l * F l) *
        g.inner x (basis d) (basis p)) = F d := by
  classical
  calc
    _ = ∑ p : Idx, ∑ l : Idx,
        (gInv p l * F l) * g.inner x (basis d) (basis p) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]
    _ = ∑ l : Idx, ∑ p : Idx,
        (gInv p l * F l) * g.inner x (basis d) (basis p) := by
      rw [Finset.sum_comm]
    _ = ∑ l : Idx, F l *
        (∑ p : Idx, g.inner x (basis d) (basis p) * gInv p l) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    _ = ∑ l : Idx, F l * (if d = l then 1 else 0) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [(hinv d l).2]
    _ = F d := by simp

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M]
  [T2Space M] in
private theorem rawTensor_eval
    (g : SmoothRiemannianMetric I M) {x : M}
    (Ric : Tensor02At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (A B C D : TangentSpace I x) :
    rawTensor (I := I) g Ric Rm04 (vec4 (I := I) A B C D) =
      Rm04 (vec4 (I := I) A B C
        (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharp (I := I) g x
          (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x Ric D))) := by
  unfold rawTensor
  change Rm04 (fun i : Fin 4 ↦
      (if i = 3 then ricciSharpCLM (I := I) g Ric
        else ContinuousLinearMap.id Real (TangentSpace I x))
        (vec4 (I := I) A B C D i)) = _
  have hslots :
      (fun i : Fin 4 ↦
        (if i = 3 then ricciSharpCLM (I := I) g Ric
          else ContinuousLinearMap.id Real (TangentSpace I x))
          (vec4 (I := I) A B C D i)) =
        vec4 (I := I) A B C (ricciSharpCLM (I := I) g Ric D) := by
    funext i
    fin_cases i <;> simp [vec4]
  rw [hslots, ricciSharpCLM_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M]
  [T2Space M] in
private theorem rawTensor_apply
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (Ric : Tensor02At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (A B C D : TangentSpace I x) :
    rawTensor (I := I) g Ric Rm04 (vec4 (I := I) A B C D) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * Ric (vec2 (I := I) D (basis j)) *
          Rm04 (vec4 (I := I) A B C (basis i)) := by
  classical
  rw [rawTensor_eval]
  let β := DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x Ric D
  have hβ (j : Idx) :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) β (basis j) =
        Ric (vec2 (I := I) D (basis j)) := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply, tensor0S_curry_apply_cons]
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharp_eq_sum_inv (I := I) g x basis gInv hinv β]
  rw [tensor04_sum_last]
  simp_rw [hβ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I 1 M]
  [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I ∞ M] in
private theorem hessVar_apply {x : M}
    (N : Tensor04At (I := I) (M := M) x)
    (A B C D : TangentSpace I x) :
    hessVarTensor N (vec4 (I := I) A B C D) =
      -N (vec4 (I := I) A B C D) -
        N (vec4 (I := I) A C B D) +
        N (vec4 (I := I) A D B C) +
        N (vec4 (I := I) B A C D) +
        N (vec4 (I := I) B C A D) -
        N (vec4 (I := I) B D A C) := by
  have hAC :
      (fun i ↦ vec4 (I := I) A B C D (permAC i)) =
        vec4 (I := I) A C B D := by
    funext i
    fin_cases i <;> simp [permAC, vec4]
  have hADBC :
      (fun i ↦ vec4 (I := I) A B C D (permADBC i)) =
        vec4 (I := I) A D B C := by
    funext i
    fin_cases i <;> simp [permADBC, vec4]
  have hBA :
      (fun i ↦ vec4 (I := I) A B C D (permBA i)) =
        vec4 (I := I) B A C D := by
    funext i
    fin_cases i <;> simp [permBA, vec4]
  have hBCA :
      (fun i ↦ vec4 (I := I) A B C D (permBCA i)) =
        vec4 (I := I) B C A D := by
    funext i
    fin_cases i <;> simp [permBCA, vec4]
  have hBDAC :
      (fun i ↦ vec4 (I := I) A B C D (permBDAC i)) =
        vec4 (I := I) B D A C := by
    funext i
    fin_cases i <;> simp [permBDAC, vec4]
  change
    (-N (vec4 (I := I) A B C D) -
          N (fun i ↦ vec4 (I := I) A B C D (permAC i)) +
        N (fun i ↦ vec4 (I := I) A B C D (permADBC i)) +
        N (fun i ↦ vec4 (I := I) A B C D (permBA i)) +
        N (fun i ↦ vec4 (I := I) A B C D (permBCA i)) -
        N (fun i ↦ vec4 (I := I) A B C D (permBDAC i))) = _
  rw [hAC, hADBC, hBA, hBCA, hBDAC]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem gammaLower_eq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real)
    (d i j z : CoordinateIdx (𝕜 := Real) E) :
    (∑ p : CoordinateIdx (𝕜 := Real) E,
        nablaGammaDtFromNabla2RicInFrame
            (M := M) (coordInv (I := I) S x₀) (coordNab2Ric (I := I) S x₀)
            t x₀ d p i j *
          metricCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀)
            t x₀ z p) =
      -coordNab2Ric (I := I) S x₀ t x₀ d i j z -
        coordNab2Ric (I := I) S x₀ t x₀ d j i z +
        coordNab2Ric (I := I) S x₀ t x₀ d z i j := by
  let basis := coordinateFrameAtToBasis (I := I) x₀
  have h := invContract (I := I) (M := M) (S.metric t) basis
    (fun p l ↦ coordInv (I := I) S x₀ t x₀ p l)
    (by simpa [basis] using coordInvReal (I := I) S x₀ t)
    z (fun l ↦
      -coordNab2Ric (I := I) S x₀ t x₀ d i j l -
        coordNab2Ric (I := I) S x₀ t x₀ d j i l +
        coordNab2Ric (I := I) S x₀ t x₀ d l i j)
  simpa [nablaGammaDtFromNabla2RicInFrame, metricCompInFrame, basis,
    coordinateFrameAt_toBasis_apply] using h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem rawCoord_eq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real)
    (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    (∑ p : CoordinateIdx (𝕜 := Real) E,
        DifferentialGeometry.Geometry.Connection.Coordinates.christoffelCurvCoeffAt
            (I := I) (S.connection t) x₀ (m 0) (m 1) (m 2) p *
          ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀)
            t x₀ (m 3) p) =
      rawTensor (I := I) (S.metric t) (S.ricciAt t x₀)
        (S.rm04 t x₀)
        (fun q ↦ coordinateFrameAt (I := I) x₀ (m q) x₀) := by
  classical
  let A := coordinateFrameAt (I := I) x₀ (m 0) x₀
  let B := coordinateFrameAt (I := I) x₀ (m 1) x₀
  let C := coordinateFrameAt (I := I) x₀ (m 2) x₀
  let Dv := coordinateFrameAt (I := I) x₀ (m 3) x₀
  let β := DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
    (S.ricciAt t x₀) Dv
  have hcov := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.contMDiffCovariantDerivativeLocally_one (I := I) S t
  have hcoord :=
    DifferentialGeometry.Geometry.Curvature.eval_eq_christoffelCurvCoord
      (I := I) (S.connection t) hcov (S.rm13 t) x₀ β
      (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm13RealizesConnection (I := I) S t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connectionCurvatureCoordAt (I := I) S x₀ t)
      (m 0) (m 1) (m 2)
  have hβ (p : CoordinateIdx (𝕜 := Real) E) :
      β (fun _ : Fin 1 ↦ coordinateFrameAt (I := I) x₀ p x₀) =
        ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀)
          t x₀ (m 3) p := by
    rw [show β (fun _ : Fin 1 ↦ coordinateFrameAt (I := I) x₀ p x₀) =
        S.ricci t x₀
          (Fin.cons Dv (fun _ : Fin 1 ↦ coordinateFrameAt (I := I) x₀ p x₀)) by
      simp [β, tensor0S_curry_apply_cons]]
    unfold ricciCompInFrame
    congr 1
    funext q
    fin_cases q <;> rfl
  have hraise := riemannCurvature13_apply_eq_riemannCurvature04_raise
    (I := I) (S.metric t) (S.rm13 t x₀) (S.rm04 t x₀)
    (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04LowersRm13At (I := I) S t x₀) β A B C
  calc
    _ = ∑ p : CoordinateIdx (𝕜 := Real) E,
        DifferentialGeometry.Geometry.Connection.Coordinates.christoffelCurvCoeffAt
            (I := I) (S.connection t) x₀ (m 0) (m 1) (m 2) p *
          β (fun _ : Fin 1 ↦ coordinateFrameAt (I := I) x₀ p x₀) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hβ]
    _ = S.rm13 t x₀ β (vec3 (I := I) A B C) := by
      simpa [A, B, C] using hcoord.symm
    _ = S.rm04 t x₀
        (vec4 (I := I) A B C
          (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharp (I := I) (S.metric t) x₀ β)) := hraise
    _ = rawTensor (I := I) (S.metric t) (S.ricciAt t x₀)
        (S.rm04 t x₀)
        (fun q ↦ coordinateFrameAt (I := I) x₀ (m q) x₀) := by
      rw [show (fun q ↦ coordinateFrameAt (I := I) x₀ (m q) x₀) =
          vec4 (I := I) A B C Dv by
        funext q
        fin_cases q <;> rfl]
      rw [rawTensor_eval]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem rm04Var_eq_tensor
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real)
    (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    rm04VarRHS (I := I) S x₀ (coordNab2Ric (I := I) S x₀) t m =
      varTensor (I := I) (S.metric t) (solutionNabla2Ric (I := I) S t x₀)
        (S.ricciAt t x₀) (S.rm04 t x₀)
        (fun q ↦ coordinateFrameAt (I := I) x₀ (m q) x₀) := by
  classical
  let frame := coordinateFrameAt (I := I) x₀
  let ΓA := fun p : CoordinateIdx (𝕜 := Real) E ↦
    nablaGammaDtFromNabla2RicInFrame
      (M := M) (coordInv (I := I) S x₀) (coordNab2Ric (I := I) S x₀)
      t x₀ (m 0) p (m 1) (m 2)
  let ΓB := fun p : CoordinateIdx (𝕜 := Real) E ↦
    nablaGammaDtFromNabla2RicInFrame
      (M := M) (coordInv (I := I) S x₀) (coordNab2Ric (I := I) S x₀)
      t x₀ (m 1) p (m 0) (m 2)
  let G := fun p : CoordinateIdx (𝕜 := Real) E ↦
    metricCompInFrame (I := I) S frame t x₀ (m 3) p
  let R := fun p : CoordinateIdx (𝕜 := Real) E ↦
    DifferentialGeometry.Geometry.Connection.Coordinates.christoffelCurvCoeffAt
      (I := I) (S.connection t) x₀ (m 0) (m 1) (m 2) p
  let Rc := fun p : CoordinateIdx (𝕜 := Real) E ↦
    ricciCompInFrame (I := I) S frame t x₀ (m 3) p
  have hfirst :
      (∑ p, (ΓA p - ΓB p) * G p) =
        (∑ p, ΓA p * G p) - ∑ p, ΓB p * G p := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hrawsum :
      (∑ p, R p * ((-2 : Real) * Rc p)) =
        (-2 : Real) * ∑ p, R p * Rc p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hΓA := gammaLower_eq (I := I) S x₀ t (m 0) (m 1) (m 2) (m 3)
  have hΓB := gammaLower_eq (I := I) S x₀ t (m 1) (m 0) (m 2) (m 3)
  have hraw := rawCoord_eq (I := I) S x₀ t m
  have hvec :
      (fun q ↦ coordinateFrameAt (I := I) x₀ (m q) x₀) =
        vec4 (I := I)
          (coordinateFrameAt (I := I) x₀ (m 0) x₀)
          (coordinateFrameAt (I := I) x₀ (m 1) x₀)
          (coordinateFrameAt (I := I) x₀ (m 2) x₀)
          (coordinateFrameAt (I := I) x₀ (m 3) x₀) := by
    funext q
    fin_cases q <;> rfl
  calc
    _ = (∑ p, ΓA p * G p) - (∑ p, ΓB p * G p) -
        2 * ∑ p, R p * Rc p := by
      unfold rm04VarRHS
      rw [Finset.sum_add_distrib]
      change (∑ p, (ΓA p - ΓB p) * G p) +
          ∑ p, R p * ((-2 : Real) * Rc p) = _
      rw [hfirst, hrawsum]
      ring
    _ = (-coordNab2Ric (I := I) S x₀ t x₀ (m 0) (m 1) (m 2) (m 3) -
          coordNab2Ric (I := I) S x₀ t x₀ (m 0) (m 2) (m 1) (m 3) +
          coordNab2Ric (I := I) S x₀ t x₀ (m 0) (m 3) (m 1) (m 2) +
          coordNab2Ric (I := I) S x₀ t x₀ (m 1) (m 0) (m 2) (m 3) +
          coordNab2Ric (I := I) S x₀ t x₀ (m 1) (m 2) (m 0) (m 3) -
          coordNab2Ric (I := I) S x₀ t x₀ (m 1) (m 3) (m 0) (m 2)) -
        2 * rawTensor (I := I) (S.metric t) (S.ricciAt t x₀)
          (S.rm04 t x₀)
          (fun q ↦ coordinateFrameAt (I := I) x₀ (m q) x₀) := by
      rw [show (∑ p, ΓA p * G p) = _ by simpa [ΓA, G, frame] using hΓA]
      rw [show (∑ p, ΓB p * G p) = _ by simpa [ΓB, G, frame] using hΓB]
      rw [show (∑ p, R p * Rc p) = _ by simpa [R, Rc, frame] using hraw]
      ring
    _ = _ := by
      rw [hvec]
      change _ = hessVarTensor (solutionNabla2Ric (I := I) S t x₀)
          (vec4 (I := I)
            (coordinateFrameAt (I := I) x₀ (m 0) x₀)
            (coordinateFrameAt (I := I) x₀ (m 1) x₀)
            (coordinateFrameAt (I := I) x₀ (m 2) x₀)
            (coordinateFrameAt (I := I) x₀ (m 3) x₀)) -
        2 * rawTensor (I := I) (S.metric t) (S.ricciAt t x₀)
          (S.rm04 t x₀)
          (vec4 (I := I)
            (coordinateFrameAt (I := I) x₀ (m 0) x₀)
            (coordinateFrameAt (I := I) x₀ (m 1) x₀)
            (coordinateFrameAt (I := I) x₀ (m 2) x₀)
            (coordinateFrameAt (I := I) x₀ (m 3) x₀))
      rw [hessVar_apply]
      simp only [coordNab2_eq]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem varTensor_eq_ham
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric t) x basis
      (identityInvMetric (Idx := Idx)))
    (m : Fin 4 → Idx) :
    varTensor (I := I) (S.metric t) (solutionNabla2Ric (I := I) S t x)
        (S.ricciAt t x) (S.rm04 t x) (fun q ↦ basis (m q)) =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent (I := I)
          (metricTrace0S2TensorInBasis (I := I) basis
            (identityInvMetric (Idx := Idx))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 2 x))
          (fun i ↦ basis i) m +
        hamiltonRmReact
          (fun q : Fin 4 → Idx ↦
            S.rm04 t x (fun p ↦ basis (q p))) m := by
  classical
  have hstatic := hamiltonRm04Id (I := I) (M := M) (S.metric t) basis hinv m
  rw [show (fun q ↦ basis (m q)) =
      vec4 (I := I) (basis (m 0)) (basis (m 1)) (basis (m 2)) (basis (m 3)) by
    funext q
    fin_cases q <;> rfl]
  change hessVarTensor (solutionNabla2Ric (I := I) S t x)
      (vec4 (I := I) (basis (m 0)) (basis (m 1)) (basis (m 2)) (basis (m 3))) -
    2 * rawTensor (I := I) (S.metric t) (S.ricciAt t x)
      (S.rm04 t x)
      (vec4 (I := I) (basis (m 0)) (basis (m 1)) (basis (m 2)) (basis (m 3))) = _
  rw [hessVar_apply]
  rw [rawTensor_apply (I := I) (S.metric t) basis
    (identityInvMetric (Idx := Idx)) hinv]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul]
  have htraceInput (i : Idx) :
      metricTraceInput (I := I) (basis i) (basis i)
          (vec4 (I := I) (basis (m 0)) (basis (m 1)) (basis (m 2)) (basis (m 3))) =
        Fin.cons (basis i)
          (vec5 (I := I) (basis i) (basis (m 0)) (basis (m 1))
            (basis (m 2)) (basis (m 3))) := by
    funext q
    fin_cases q <;> rfl
  have hvec (q : Fin 4 → Idx) :
      (fun p ↦ basis (q p)) =
        vec4 (I := I) (basis (q 0)) (basis (q 1)) (basis (q 2)) (basis (q 3)) := by
    funext p
    fin_cases p <;> rfl
  simpa [solutionNabla2Ric, solutionNablaRic, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_succ,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRm04, metricRicci, metricTrace0S2InBasis,
    htraceInput, hvec, identityInvMetric, diagonalInvMetric, metricCov,
    DifferentialGeometry.Geometry.Curvature.metricRm04,
    DifferentialGeometry.Geometry.Curvature.metricRicci,
    DifferentialGeometry.Geometry.Curvature.metricRicciAt,
    DifferentialGeometry.Geometry.Curvature.metricCov] using hstatic


omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem rm04Var_of_solution
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x₀ : M)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (v : Fin 4 → TangentSpace I x₀) :
    HasDerivWithinAt
      (fun s : Real ↦ S.rm04 s x₀ v)
      (varTensor (I := I) (S.metric (t : Real))
        (solutionNabla2Ric (I := I) S (t : Real) x₀)
        (S.ricciAt (t : Real) x₀) (S.rm04 (t : Real) x₀) v)
      D.carrier (t : Real) := by
  classical
  let frame := coordinateFrameAt (I := I) x₀
  let nablaRic := nablaRicComp (I := I) S frame
  let nabla2Ric := coordNab2Ric (I := I) S x₀
  let rhs := christoffelEvolutionRHSInFrame
    (M := M) (coordInv (I := I) S x₀) nablaRic
  have hmetric := coordMetricMix (I := I) S hS x₀
    (coordMetricDeriv (I := I) S hS x₀)
  have hGamma :
      ChristoffelEvolutionEquationInFrameOn
        (I := I) S D (coordInv (I := I) S x₀) frame
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic := by
    simpa [frame, nablaRic] using coordGammaEvolution (I := I) S hS x₀ hmetric
  have hvar :
      ChristoffelVariationEquationInFrameOn
        (I := I) S D frame
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) rhs := by
    simpa [ChristoffelVariationEquationInFrameOn,
      ChristoffelEvolutionEquationInFrameOn, rhs, frame, nablaRic] using hGamma
  have hmix :
      ChristoffelVariationMixedDerivativeInFrameOnRegular
        (I := I) S D frame (coordinateFrameAt_isLocalFrame_one (I := I) x₀) rhs := by
    simpa [rhs, frame, nablaRic] using coordGammaMix (I := I) S hS x₀ hGamma
  have hnablaRegularity := coordNab2Regularity (I := I) S x₀
  have hgamma
      (d k i j : CoordinateIdx (𝕜 := Real) E) :
      christoffelVariationCovDerivCoordAt
          (I := I) (S.connection (t : Real)) rhs
          (t : Real) x₀ d k i j =
        nablaGammaDtFromNabla2RicInFrame
          (M := M) (coordInv (I := I) S x₀) nabla2Ric
          (t : Real) x₀ d k i j := by
    simpa [rhs, nablaRic, nabla2Ric] using
      christoffelVariationCovDerivCoordAt_eq_nablaGammaDtFromNabla2RicInFrame_of_coordinate_identities
        (I := I) S (coordInv (I := I) S x₀) nablaRic nabla2Ric
        x₀ t d k i j
        (fun a b ↦ coordInvMdiff (I := I) S x₀ (t : Real) a b)
        (fun a b c ↦ hnablaRegularity.first.mdiffAt
          (t : Real) x₀ (coordinateFrameAt_mem (I := I) x₀) a b c)
        (fun a b ↦ coordInvCovZero (I := I) S x₀ t d a b)
        (fun a b c e ↦ coordNab2At (I := I) S x₀ (t : Real) a b c e)
  have hcoord
      (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
      HasDerivWithinAt
        (fun s : Real ↦ S.rm04 s x₀
          (fun q ↦ coordinateFrameAt (I := I) x₀ (m q) x₀))
        (varTensor (I := I) (S.metric (t : Real))
          (solutionNabla2Ric (I := I) S (t : Real) x₀)
          (S.ricciAt (t : Real) x₀) (S.rm04 (t : Real) x₀)
          (fun q ↦ coordinateFrameAt (I := I) x₀ (m q) x₀))
        D.carrier (t : Real) := by
    have hbase : ∀ s, s ∈ D.carrier →
        solutionCurvatureComponents (I := I) S x₀ s x₀ m =
          ∑ p : CoordinateIdx (𝕜 := Real) E,
            DifferentialGeometry.Geometry.Connection.Coordinates.christoffelCurvCoeffAt
                (I := I) (S.connection s) x₀ (m 0) (m 1) (m 2) p *
              metricCompInFrame (I := I) S frame s x₀ (m 3) p := by
      intro s hs
      simpa [frame] using solutionCurvatureComponents_eq_lowered_connection_curvature_coefficients
        (I := I) S x₀ s (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm13RealizesConnection (I := I) S s)
        (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connectionCurvatureCoordAt (I := I) S x₀ s) m
    have hraw :
        HasDerivWithinAt
          (fun s : Real ↦ solutionCurvatureComponents (I := I) S x₀ s x₀ m)
          (∑ p : CoordinateIdx (𝕜 := Real) E,
            ((christoffelVariationCovDerivCoordAt
                  (I := I) (S.connection (t : Real)) rhs
                  (t : Real) x₀ (m 0) p (m 1) (m 2) -
                christoffelVariationCovDerivCoordAt
                  (I := I) (S.connection (t : Real)) rhs
                  (t : Real) x₀ (m 1) p (m 0) (m 2)) *
                metricCompInFrame (I := I) S frame
                  (t : Real) x₀ (m 3) p +
              DifferentialGeometry.Geometry.Connection.Coordinates.christoffelCurvCoeffAt
                  (I := I) (S.connection (t : Real))
                  x₀ (m 0) (m 1) (m 2) p *
                ((-2 : Real) * ricciCompInFrame
                  (I := I) S frame (t : Real) x₀ (m 3) p)))
          D.carrier (t : Real) := by
      have hterm : ∀ p ∈ (Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)),
          HasDerivWithinAt
            (fun s : Real ↦
              DifferentialGeometry.Geometry.Connection.Coordinates.christoffelCurvCoeffAt
                  (I := I) (S.connection s) x₀ (m 0) (m 1) (m 2) p *
                metricCompInFrame (I := I) S frame s x₀ (m 3) p)
            ((christoffelVariationCovDerivCoordAt
                  (I := I) (S.connection (t : Real)) rhs
                  (t : Real) x₀ (m 0) p (m 1) (m 2) -
                christoffelVariationCovDerivCoordAt
                  (I := I) (S.connection (t : Real)) rhs
                  (t : Real) x₀ (m 1) p (m 0) (m 2)) *
                metricCompInFrame (I := I) S frame
                  (t : Real) x₀ (m 3) p +
              DifferentialGeometry.Geometry.Connection.Coordinates.christoffelCurvCoeffAt
                  (I := I) (S.connection (t : Real))
                  x₀ (m 0) (m 1) (m 2) p *
                ((-2 : Real) * ricciCompInFrame
                  (I := I) S frame (t : Real) x₀ (m 3) p))
            D.carrier (t : Real) := by
        intro p _hp
        have hcurv :=
          christoffelCurvCoeffAt_hasDerivWithinAt_of_christoffelVariation
            (I := I) S rhs x₀ hvar hmix t
            (m 0) (m 1) (m 2) p
        have hmetricDt := metricCompInFrame_hasDerivWithinAt
          (I := I) S hS frame t x₀ (m 3) p
        exact hcurv.mul hmetricDt
      exact (HasDerivWithinAt.sum hterm).congr
        (fun s hs ↦ by rw [Finset.sum_apply]; exact hbase s hs)
        (by rw [Finset.sum_apply]; exact hbase (t : Real) (D.regular_subset t.2))
    have hderiv :
        (∑ p : CoordinateIdx (𝕜 := Real) E,
            ((christoffelVariationCovDerivCoordAt
                  (I := I) (S.connection (t : Real)) rhs
                  (t : Real) x₀ (m 0) p (m 1) (m 2) -
                christoffelVariationCovDerivCoordAt
                  (I := I) (S.connection (t : Real)) rhs
                  (t : Real) x₀ (m 1) p (m 0) (m 2)) *
                metricCompInFrame (I := I) S frame
                  (t : Real) x₀ (m 3) p +
              DifferentialGeometry.Geometry.Connection.Coordinates.christoffelCurvCoeffAt
                  (I := I) (S.connection (t : Real))
                  x₀ (m 0) (m 1) (m 2) p *
                ((-2 : Real) * ricciCompInFrame
                  (I := I) S frame (t : Real) x₀ (m 3) p))) =
          rm04VarRHS (I := I) S x₀ nabla2Ric (t : Real) m := by
      unfold rm04VarRHS
      refine Finset.sum_congr rfl fun p _hp ↦ ?_
      rw [hgamma (m 0) p (m 1) (m 2), hgamma (m 1) p (m 0) (m 2)]
    have h := hraw.congr_deriv
      (hderiv.trans (rm04Var_eq_tensor (I := I) S x₀ (t : Real) m))
    simpa only [solutionCurvatureComponents_apply] using h
  have htransport := DifferentialGeometry.Geometry.Metric.Family.hasDerivWithinAt_rm04_of_coordinate_derivatives (I := I) S x₀ t
    (fun m ↦ varTensor (I := I) (S.metric (t : Real))
      (solutionNabla2Ric (I := I) S (t : Real) x₀)
      (S.ricciAt (t : Real) x₀) (S.rm04 (t : Real) x₀)
      (fun q ↦ coordinateFrameAt (I := I) x₀ (m q) x₀))
    hcoord v
  refine htransport.congr_deriv ?_
  have hexp := DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0S_apply_eq_sum
    (I := I) (coordinateFrameAtToBasis (I := I) x₀)
    (varTensor (I := I) (S.metric (t : Real))
      (solutionNabla2Ric (I := I) S (t : Real) x₀)
      (S.ricciAt (t : Real) x₀) (S.rm04 (t : Real) x₀)) v
  simpa only [DifferentialGeometry.Geometry.TensorField.Coordinates.component0S_apply, coordinateFrameAt_toBasis_apply] using hexp.symm

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem rm04Base_of_solution_any
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      (S.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (m : Fin 4 → Idx) :
    HasDerivWithinAt
      (fun s : Real ↦ S.rm04 s x (fun q ↦ basis (m q)))
      (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent (I := I)
          (metricTrace0S2TensorInBasis (I := I) basis
            (identityInvMetric (Idx := Idx))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 x))
          (fun i ↦ basis i) m +
        hamiltonRmReact
          (fun q : Fin 4 → Idx ↦
            S.rm04 (t : Real) x (fun p ↦ basis (q p))) m)
      D.carrier (t : Real) := by
  have hvar := rm04Var_of_solution
    (I := I) S hS x t (fun q ↦ basis (m q))
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis
      (I := I) (S.metric (t : Real)) x basis
      (identityInvMetric (Idx := Idx)) := by
    exact metricInverseInBasis_identity_of_orthonormal
      (I := I) (S.metric (t : Real)) basis horth
  exact hvar.congr_deriv (varTensor_eq_ham (I := I) S (t : Real) x basis hinv m)

end DifferentialGeometry.RicciFlow
