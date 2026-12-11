module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature

public import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm.Product
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.ReactionBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.TimeDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields

@[expose] public section

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

private local instance tensor0SModelNormedSpace_local {s : ℕ} :
    NormedSpace ℝ (DifferentialGeometry.Geometry.TensorField.Tensor0SModel s ℝ E) :=
  DifferentialGeometry.Geometry.TensorField.tensor0SModelNormedSpace (𝕜 := Real) (E := E) s

private local instance tensor0SModelNormedAddCommGroup_local {s : ℕ} :
    NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.Tensor0SModel s ℝ E) := inferInstance

section Fields

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def nablaKRm04NormSqIntrinsic
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (k : ℕ) : Real -> M -> Real :=
  fun t x => normSq0S (I := I) (S.metric t) x (4 + k)
    (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x)

def nablaKRm04ReactionIntrinsic
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (k : ℕ)
    (basis : (x : M) -> Module.Basis Idx Real (TangentSpace I x))
    (gInv : Real -> M -> Idx -> Idx -> Real)
    (ric : Real -> M -> Idx -> Idx -> Real)
    (Tdot : Real -> (x : M) -> DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (4 + k) x) : Real -> M -> Real :=
  fun t x =>
    metricVariationContract (gInv t x) (ric t x)
        (fun I0 : Fin (4 + k) -> Idx =>
          tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x)
            (fun i => basis x i) I0)
        (fun J0 : Fin (4 + k) -> Idx =>
          tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x)
            (fun i => basis x i) J0) +
      2 * inner0S (I := I) (S.metric t) x (4 + k)
            (Tdot t x -
              metricTrace0S2TensorInBasis (I := I) (basis x) (gInv t x)
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t (k + 2) x))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x)

def nablaKReactionAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (k : ℕ) (t : Real) (x : M)
    {Idx : Type*} [Fintype Idx]
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv ric : Idx → Idx → Real)
    (Tdot : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (4 + k) x) : Real :=
  metricVariationContract gInv ric
      (fun I0 : Fin (4 + k) → Idx =>
        tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x)
          (fun i => basis i) I0)
      (fun J0 : Fin (4 + k) → Idx =>
        tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x)
          (fun i => basis i) J0) +
    2 * inner0S (I := I) (S.metric t) x (4 + k)
      (Tdot - metricTrace0S2TensorInBasis (I := I) basis gInv
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t (k + 2) x))
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x)

end Fields

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKNorm_smooth
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) :
    ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (nablaKRm04NormSqIntrinsic (I := I) S k t) := by
  with_unfolding_all
    exact normSq0S_smooth (I := I) (S.metric t)
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k)

noncomputable def nablaKNormDu
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 :=
  duSec (I := I) (nablaKRm04NormSqIntrinsic (I := I) S k t)
    (nablaKNorm_smooth (I := I) S t k)

omit [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem towerNorm_grad_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (k : Nat) (t : Real) (x : M) :
    (S.metric t).inner x
        (gradientFun (I := I) (S.metric t)
          (nablaKRm04NormSqIntrinsic (I := I) S k t) x)
        (gradientFun (I := I) (S.metric t)
          (nablaKRm04NormSqIntrinsic (I := I) S k t) x) <=
      4 * nablaKRm04NormSqIntrinsic (I := I) S k t x *
        nablaKRm04NormSqIntrinsic (I := I) S (k + 1) t x := by
  have hf := nablaKNorm_smooth (I := I) S t k
  have hdu : DuFieldRealizes (I := I)
      (nablaKRm04NormSqIntrinsic (I := I) S k t)
      (nablaKNormDu (I := I) S t k) := by
    simpa [nablaKNormDu] using
      (duSec_realizes (I := I)
        (nablaKRm04NormSqIntrinsic (I := I) S k t) hf)
  have hK := Bochner.Tensor.Norm.normSq0S_du_le (I := I)
    (cov := S.connection t) (g := S.metric t)
    (DifferentialGeometry.Geometry.Metric.Family.solution_isMetricCompatible (I := I) S t)
    (T := DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k)
    (nablaT := DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t (k + 1))
    (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_realizes (I := I) S t k)
    (du := nablaKNormDu (I := I) S t k) hdu x
  have hnext :
      normSq0S (I := I) (S.metric t) x (4 + k + 1)
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t (k + 1) x)
        = normSq0S (I := I) (S.metric t) x (4 + (k + 1))
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t (k + 1) x) := by
    with_unfolding_all rfl
  have hK' :
      normSq0S (I := I) (S.metric t) x 1
          (nablaKNormDu (I := I) S t k x) ≤
        4 * normSq0S (I := I) (S.metric t) x (4 + k)
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x) *
          normSq0S (I := I) (S.metric t) x (4 + (k + 1))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t (k + 1) x) := by
    calc
      _ ≤ 4 * normSq0S (I := I) (S.metric t) x (4 + k)
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x) *
          normSq0S (I := I) (S.metric t) x (4 + k + 1)
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t (k + 1) x) := hK
      _ = _ := congrArg
        (fun z : ℝ => 4 * normSq0S (I := I) (S.metric t) x (4 + k)
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x) * z) hnext
  with_unfolding_all
    simpa [nablaKNormDu, nablaKRm04NormSqIntrinsic, duSec_apply,
      normSq0S_eq_inner, ← Nat.add_assoc,
      inner0S_differential1FormFun_pair_eq_grad_inner] using hK'

noncomputable def nablaKNormHess
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
  hessianSec (I := I) (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t)
    (nablaKRm04NormSqIntrinsic (I := I) S k t)
    (nablaKNorm_smooth (I := I) S t k)

noncomputable def nablaKNormLap
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (k : ℕ) : Real → M → Real :=
  fun t x => laplacian (I := I) (S.connection t) (S.metric t)
    (nablaKRm04NormSqIntrinsic (I := I) S k t) x

section HeatEquation

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKNormHeatAt
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (k : ℕ)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Real → Idx → Idx → Real)
    (ric : Idx → Idx → Real)
    (Tdot : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (4 + k) x)
    (hinv : ∀ r : Real,
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric r) x basis (gInv r))
    (hT : ∀ I0 : Fin (4 + k) → Idx,
      HasDerivWithinAt
        (fun r : Real =>
          tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r k x)
            (fun i => basis i) I0)
        (tensor0SComponent (I := I) Tdot (fun i => basis i) I0)
        D.carrier (t : Real))
    (hgInvDt : ∀ i j : Idx,
      HasDerivWithinAt (fun r : Real => gInv r i j)
        (2 * (∑ p : Idx, ∑ q : Idx,
          gInv (t : Real) i p * gInv (t : Real) j q * ric p q))
        D.carrier (t : Real)) :
    HasDerivWithinAt
      (fun r : Real => nablaKRm04NormSqIntrinsic (I := I) S k r x)
      (nablaKNormLap (I := I) S k (t : Real) x +
        (-2 * nablaKRm04NormSqIntrinsic (I := I) S (k + 1) (t : Real) x +
          nablaKReactionAt (I := I) S k (t : Real) x basis
            (gInv (t : Real)) ric Tdot))
      D.carrier (t : Real) := by
  classical
  have hmc : IsMetricCompatible (I := I)
      (S.connection (t : Real)) (S.metric (t : Real)) :=
    DifferentialGeometry.Geometry.Metric.Family.solution_isMetricCompatible (I := I) S (t : Real)
  let X : Idx → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    fun i =>
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (basis i)).choose
  have hfields : SmoothBasisFieldsAt (I := I) basis X := by
    intro i
    dsimp [X]
    exact
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (basis i)).choose_spec
  have hf := nablaKNorm_smooth (I := I) S (t : Real) k
  have hdu : DuFieldRealizes (I := I)
      (nablaKRm04NormSqIntrinsic (I := I) S k (t : Real))
      (nablaKNormDu (I := I) S (t : Real) k) := by
    simpa [nablaKNormDu] using
      (duSec_realizes (I := I)
        (nablaKRm04NormSqIntrinsic (I := I) S k (t : Real)) hf)
  have hHess : HessianRealizesNablaDuAt (I := I)
      (S.connection (t : Real))
      (nablaKNormDu (I := I) S (t : Real) k)
      (nablaKNormHess (I := I) S (t : Real) k) x := by
    with_unfolding_all
      exact hessianSec_realizesAt (I := I)
        (S.connection (t : Real)) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S (t : Real))
        (nablaKRm04NormSqIntrinsic (I := I) S k (t : Real)) hf x
  have hlapReal :=
    scalarLap_smooth (I := I)
      (S.connection (t : Real)) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S (t : Real))
      (S.metric (t : Real)) hmc
      (x := x) (nablaKRm04NormSqIntrinsic (I := I) S k (t : Real)) hf
  have hlapBasis :=
    ScalarLaplacianRealizesTraceAt.toInBasis (I := I)
      (S.connection (t : Real)) (S.metric (t : Real))
      basis (gInv (t : Real)) (hinv (t : Real))
      (nablaKRm04NormSqIntrinsic (I := I) S k (t : Real))
      (nablaKNormHess (I := I) S (t : Real) k x) hlapReal
  have hlap :
      nablaKNormLap (I := I) S k (t : Real) x =
        metricTrace0S2InBasis (I := I) basis (gInv (t : Real))
          (nablaKNormHess (I := I) S (t : Real) k x) Fin.elim0 := by
    with_unfolding_all exact hlapBasis
  have hdt :=
    hasDerivWithinAt_normSq0S_of_metric_variation (I := I)
      (s := 4 + k) (x := x) (u := D.carrier) (t := (t : Real))
      (g := fun r : Real => S.metric r)
      (gInv := gInv)
      (gInvDt := fun i j => 2 * (∑ p : Idx, ∑ q : Idx,
        gInv (t : Real) i p * gInv (t : Real) j q * ric p q))
      (ric := ric)
      (T := fun r : Real => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r k x)
      (Tdt := fun I0 =>
        tensor0SComponent (I := I) Tdot (fun i => basis i) I0)
      (Tdot := Tdot)
      (basis := basis)
      hinv hgInvDt hT (fun I0 => rfl) (fun i j => rfl)
  have hsplit :=
    Bochner.Tensor.Norm.tensorNormBochnerSplit_mc (I := I) (s := 4 + k)
      (cov := S.connection (t : Real))
      (g := S.metric (t : Real))
      hmc (basis := basis) (gInv := gInv (t : Real)) (hinv (t : Real))
      (Xb := X) hfields
      (T := DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) k)
      (nablaT := DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 1))
      (nabla2T := DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2))
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_realizes (I := I) S (t : Real) k)
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_realizes (I := I) S (t : Real) (k + 1))
      (du := nablaKNormDu (I := I) S (t : Real) k)
      (normSecond := nablaKNormHess (I := I) S (t : Real) k)
      hdu hHess
  refine hdt.congr_deriv ?_
  rw [hlap, nablaKReactionAt, nablaKRm04NormSqIntrinsic]
  set A := metricVariationContract (gInv (t : Real)) ric
      (fun I0 : Fin (4 + k) → Idx =>
        tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) k x)
          (fun i => basis i) I0)
      (fun J0 : Fin (4 + k) → Idx =>
        tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) k x)
          (fun i => basis i) J0) with hA
  set Rm := DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) k x with hRm
  have hsub :
      inner0S (I := I) (S.metric (t : Real)) x (4 + k)
          (Tdot - metricTrace0S2TensorInBasis (I := I) basis (gInv (t : Real))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2) x)) Rm =
        inner0S (I := I) (S.metric (t : Real)) x (4 + k) Tdot Rm -
          inner0S (I := I) (S.metric (t : Real)) x (4 + k)
            (metricTrace0S2TensorInBasis (I := I) basis (gInv (t : Real))
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2) x)) Rm := by
    simp only [inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_sub, LinearMap.sub_apply]
  rw [hsub]
  set B := inner0S (I := I) (S.metric (t : Real)) x (4 + k) Tdot Rm with hB
  set C := inner0S (I := I) (S.metric (t : Real)) x (4 + k)
      (metricTrace0S2TensorInBasis (I := I) basis (gInv (t : Real))
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2) x)) Rm with hC
  have hsplit' :
      metricTrace0S2InBasis (I := I) basis (gInv (t : Real))
          (nablaKNormHess (I := I) S (t : Real) k x) Fin.elim0 =
        2 * C +
          2 * normSq0S (I := I) (S.metric (t : Real)) x (4 + (k + 1))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 1) x) := hsplit
  rw [hsplit']
  ring

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKRm04NormHeatEquationOn_intrinsic
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (k : ℕ)
    (basis : (x : M) -> Module.Basis Idx Real (TangentSpace I x))
    (gInv : Real -> M -> Idx -> Idx -> Real)
    (ric : Real -> M -> Idx -> Idx -> Real)
    (Xb : (x : M) -> Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (du : Real -> DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1)
    (normSecond : Real -> (y : M) ->
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (nablaKRmNormLap : Real -> M -> Real)
    (Tdot : Real -> (x : M) -> DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (4 + k) x)
    (hinv : ∀ (t : Real) (x : M),
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric t) x (basis x) (gInv t x))
    (hfields : ∀ x : M, SmoothBasisFieldsAt (I := I) (basis x) (Xb x))
    (hdu : ∀ t : Real,
      DuFieldRealizes (I := I)
        (fun y : M => normSq0S (I := I) (S.metric t) y (4 + k)
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k y)) (du t))
    (hHess : ∀ (t : Real) (x : M),
      HessianRealizesNablaDuAt (I := I) (S.connection t) (du t)
        (normSecond t) x)
    (hlapTrace : ∀ (t : Real) (x : M),
      nablaKRmNormLap t x =
        metricTrace0S2InBasis (I := I) (basis x) (gInv t x)
          (normSecond t x) Fin.elim0)
    (hT : ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M) (I0 : Fin (4 + k) -> Idx),
      HasDerivWithinAt
        (fun r : Real =>
          tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r k x)
            (fun i => basis x i) I0)
        (tensor0SComponent (I := I) (Tdot (t : Real) x) (fun i => basis x i) I0)
        D.carrier (t : Real))
    (hgInvDt : ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (x : M) (i j : Idx),
      HasDerivWithinAt (fun r : Real => gInv r x i j)
        (2 * (∑ p : Idx, ∑ q : Idx,
          gInv (t : Real) x i p * gInv (t : Real) x j q * ric (t : Real) x p q))
        D.carrier (t : Real)) :
    NablaRm04NormHeatEquationOn (D := D)
      (nablaKRm04NormSqIntrinsic (I := I) S k)
      nablaKRmNormLap
      (nablaKRm04NormSqIntrinsic (I := I) S (k + 1))
      (nablaKRm04ReactionIntrinsic (I := I) S k basis gInv ric Tdot) := by
  classical
  intro t x
  have hmc : IsMetricCompatible (I := I)
      (S.connection (t : Real)) (S.metric (t : Real)) :=
    DifferentialGeometry.Geometry.Metric.Family.solution_isMetricCompatible (I := I) S (t : Real)
  have hdt :=
    hasDerivWithinAt_normSq0S_of_metric_variation (I := I)
      (s := 4 + k) (x := x) (u := D.carrier) (t := (t : Real))
      (g := fun r : Real => S.metric r)
      (gInv := fun r : Real => gInv r x)
      (gInvDt := fun i j => 2 * (∑ p : Idx, ∑ q : Idx,
        gInv (t : Real) x i p * gInv (t : Real) x j q * ric (t : Real) x p q))
      (ric := ric (t : Real) x)
      (T := fun r : Real => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r k x)
      (Tdt := fun I0 =>
        tensor0SComponent (I := I) (Tdot (t : Real) x) (fun i => basis x i) I0)
      (Tdot := Tdot (t : Real) x)
      (basis := basis x)
      (fun r => hinv r x)
      (hgInvDt t x)
      (hT t x)
      (fun I0 => rfl)
      (fun i j => rfl)
  have hsplit :=
    Bochner.Tensor.Norm.tensorNormBochnerSplit_mc (I := I) (s := 4 + k)
      (cov := S.connection (t : Real))
      (g := S.metric (t : Real))
      hmc (basis := basis x) (gInv := gInv (t : Real) x) (hinv t x)
      (Xb := Xb x) (hfields x)
      (T := DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) k)
      (nablaT := DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 1))
      (nabla2T := DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2))
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_realizes (I := I) S (t : Real) k)
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_realizes (I := I) S (t : Real) (k + 1))
      (du := du (t : Real)) (normSecond := normSecond (t : Real))
      (hdu (t : Real)) (hHess (t : Real) x)
  refine hdt.congr_deriv ?_
  rw [hlapTrace (t : Real) x, nablaKRm04ReactionIntrinsic, nablaKRm04NormSqIntrinsic]
  set A := metricVariationContract (gInv (t : Real) x) (ric (t : Real) x)
      (fun I0 : Fin (4 + k) -> Idx =>
        tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) k x)
          (fun i => basis x i) I0)
      (fun J0 : Fin (4 + k) -> Idx =>
        tensor0SComponent (I := I) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) k x)
          (fun i => basis x i) J0) with hA
  set Rm := DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) k x with hRm
  have hsub :
      inner0S (I := I) (S.metric (t : Real)) x (4 + k)
          (Tdot (t : Real) x -
            metricTrace0S2TensorInBasis (I := I) (basis x) (gInv (t : Real) x)
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2) x)) Rm =
        inner0S (I := I) (S.metric (t : Real)) x (4 + k) (Tdot (t : Real) x) Rm -
          inner0S (I := I) (S.metric (t : Real)) x (4 + k)
            (metricTrace0S2TensorInBasis (I := I) (basis x) (gInv (t : Real) x)
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2) x)) Rm := by
    simp only [inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_sub, LinearMap.sub_apply]
  rw [hsub]
  set B := inner0S (I := I) (S.metric (t : Real)) x (4 + k) (Tdot (t : Real) x) Rm
    with hB
  set C := inner0S (I := I) (S.metric (t : Real)) x (4 + k)
      (metricTrace0S2TensorInBasis (I := I) (basis x) (gInv (t : Real) x)
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 2) x)) Rm with hC
  have hsplit' :
      metricTrace0S2InBasis (I := I) (basis x) (gInv (t : Real) x)
          (normSecond (t : Real) x) Fin.elim0 =
        2 * C +
          2 * normSq0S (I := I) (S.metric (t : Real)) x (4 + (k + 1))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) (k + 1) x) := hsplit
  rw [hsplit']
  ring

end HeatEquation

section IteratedTimeDeriv

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def iteratedRmCompDt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (frame : Idx → (x : M) → TangentSpace I x)
    (chr chrDt : Real → M → Idx → Idx → Idx → Real)
    (base : Real → M → (Fin 4 → Idx) → Real)
    (baseDt : Real → M → (Fin 4 → Idx) → Real) :
    (k : ℕ) → Real → M → (Fin (4 + k) → Idx) → Real
  | 0 => baseDt
  | (k + 1) => fun t x =>
      covDerivStepComp
        (frameDirectionalDerivatives (I := I) frame
          (fun y : M => iteratedRmCompDt frame chr chrDt base baseDt k t y) x)
        (chr t x)
        (iteratedRmCompDt frame chr chrDt base baseDt k t x) -
      covDerivStepDt (chrDt t x)
        (iteratedRmComp (I := I) frame chr base k t x)

omit [DecidableEq Idx] in
@[simp] theorem iteratedRmCompDt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (frame : Idx → (x : M) → TangentSpace I x)
    (chr chrDt : Real → M → Idx → Idx → Idx → Real)
    (base baseDt : Real → M → (Fin 4 → Idx) → Real) :
    iteratedRmCompDt (I := I) frame chr chrDt base baseDt 0 = baseDt := rfl

omit [DecidableEq Idx] in
theorem iteratedRmCompDt_succ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (frame : Idx → (x : M) → TangentSpace I x)
    (chr chrDt : Real → M → Idx → Idx → Idx → Real)
    (base baseDt : Real → M → (Fin 4 → Idx) → Real) (k : ℕ) (t : Real) (x : M) :
    iteratedRmCompDt (I := I) frame chr chrDt base baseDt (k + 1) t x =
      covDerivStepComp
        (frameDirectionalDerivatives (I := I) frame
          (fun y : M => iteratedRmCompDt (I := I) frame chr chrDt base baseDt k t y) x)
        (chr t x)
        (iteratedRmCompDt (I := I) frame chr chrDt base baseDt k t x) -
      covDerivStepDt (chrDt t x)
        (iteratedRmComp (I := I) frame chr base k t x) := rfl

omit [DecidableEq Idx] in
theorem iteratedRmComp_hasDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (frame : Idx → (x : M) → TangentSpace I x)
    (chr chrDt : Real → M → Idx → Idx → Idx → Real)
    (base baseDt : Real → M → (Fin 4 → Idx) → Real)
    {D : Set Real} {t : Real} (x : M)
    (hrm : ∀ m : Fin 4 → Idx,
      HasDerivWithinAt (fun s : Real => base s x m) (baseDt t x m) D t)
    (hchr : ∀ i a p : Idx,
      HasDerivWithinAt (fun s : Real => chr s x i a p) (chrDt t x i a p) D t)
    (hswap : ∀ (k : ℕ) (d : Idx) (m : Fin (4 + k) → Idx),
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
            (fun y : M => iteratedRmComp (I := I) frame chr base k s y m) x
            (frame d x))
        (mvfderiv (I := I)
          (fun y : M => iteratedRmCompDt (I := I) frame chr chrDt base baseDt k t y m) x
          (frame d x))
        D t) :
    ∀ (k : ℕ) (n : Fin (4 + k) → Idx),
      HasDerivWithinAt
        (fun s : Real => iteratedRmComp (I := I) frame chr base k s x n)
        (iteratedRmCompDt (I := I) frame chr chrDt base baseDt k t x n)
        D t := by
  intro k
  induction k with
  | zero =>
      intro n
      simpa [iteratedRmComp_zero, iteratedRmCompDt_zero] using hrm n
  | succ k ih =>
      intro n
      rw [show
          (fun s : Real => iteratedRmComp (I := I) frame chr base (k + 1) s x n) =
            fun s : Real =>
              covDerivStepComp
                (frameDirectionalDerivatives (I := I) frame
                  (fun y : M => iteratedRmComp (I := I) frame chr base k s y) x)
                (chr s x)
                (iteratedRmComp (I := I) frame chr base k s x) n from by
        funext s; rw [iteratedRmComp_succ]]
      rw [iteratedRmCompDt_succ]
      exact covDerivStepComp_hasDerivWithinAt
        (I := I) frame
        (iteratedRmComp (I := I) frame chr base k)
        (iteratedRmCompDt (I := I) frame chr chrDt base baseDt k)
        chr chrDt x n
        (fun m => ih m)
        hchr
        (fun m => hswap k (n 0) m)

end IteratedTimeDeriv

section Nonneg

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKRm04NormSqIntrinsic_nonneg
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (k : ℕ) (t : Real) (x : M) :
    0 ≤ nablaKRm04NormSqIntrinsic (I := I) S k t x := by
  unfold nablaKRm04NormSqIntrinsic
  rw [normSq0S_eq_inner]
  exact (tensor0SMetricData (I := I) (S.metric t) x (4 + k)).inner_nonneg
    (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t k x)

end Nonneg

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow

theorem nablaKNormLap_eq_laplacianAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional Real E] [CompleteSpace E]
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (k : Nat)
    (t : Real) (x : M) :
    nablaKNormLap (I := I) S k t x =
      Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
        (nablaKRm04NormSqIntrinsic (I := I) S k t) x := rfl

end DifferentialGeometry.RicciFlow
