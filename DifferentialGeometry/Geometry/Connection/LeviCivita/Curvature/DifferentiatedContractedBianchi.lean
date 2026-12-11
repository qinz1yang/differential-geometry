module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Linearity
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

public section

open DifferentialGeometry.Geometry.Connection.MetricTrace

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem levi_civita_contracted_bianchi_field
    (g : SmoothRiemannianMetric I M) :
    let cov := metricCov (I := I) (M := M) g
    let hcov := metricCov_smooth (I := I) (M := M) g
    let Ric := metricRicci (I := I) (M := M) g
    let nablaRic := totalNabla0S (I := I) 2 cov Ric
      (TensorNabla.Regularity.totalNabla0S_regularity (I := I) 2 cov hcov Ric)
    let scalar : M -> Real := fun x => metricTracePair0SAt (I := I) g (Ric x)
    let hscalar := trace02_smooth (I := I) g Ric
    metricTraceFirstTwoField (I := I) (M := M) g nablaRic =
      (1 / 2 : Real) • duSec (I := I) scalar hscalar := by
  classical
  dsimp only
  apply DFunLike.ext _ _
  intro x
  obtain ⟨basis, horth⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  let delta := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis delta :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  let cov := metricCov (I := I) (M := M) g
  let Ric := metricRicci (I := I) (M := M) g
  let scalar : M -> Real := fun y => metricTracePair0SAt (I := I) g (Ric y)
  let nablaRicAt := totalNabla0SFun (I := I) 2 cov Ric x
  let dScalar := differential1FormFun (I := I) scalar x
  obtain ⟨nablaRm04, hsecond, hRmSymm, hRicTrace, hScalar⟩ :=
    Curvature.Metric.exists_levi_civita_bianchi_trace_identities (I := I) (M := M) g basis delta hinv
  have hInv : forall i j, delta i j = delta j i := by
    intro i j
    simp [delta, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, eq_comm]
  have hcontract :
      ContractedBianchiOfSecondAt (I := I) basis delta nablaRm04 nablaRicAt dScalar :=
    contractOfSecond (I := I) basis delta nablaRm04 nablaRicAt dScalar
      hRmSymm hRicTrace hScalar hInv
  have hbianchi : ContractedBianchiAt (I := I) basis delta nablaRicAt dScalar :=
    contracted_bianchi_of_second (I := I) basis delta nablaRm04 nablaRicAt dScalar
      hcontract hsecond
  rw [metricTraceFirstTwoField_apply, totalNabla0S_apply]
  apply TensorField.Coordinates.ext0S_basis (I := I) basis
  intro idx
  simp only [TensorField.Coordinates.component0S_apply]
  rw [metricTraceFirstTwo0STensor_apply]
  rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis delta hinv]
  unfold metricTrace0S2InBasis
  have hslot : (fun _ : Fin 1 => basis (idx 0)) = (fun a : Fin 1 => basis (idx a)) := by
    funext q
    fin_cases q
    rfl
  have hinput (i j) :
      metricTraceInput (I := I) (basis i) (basis j) (fun a : Fin 1 => basis (idx a)) =
        vec3 (I := I) (basis i) (basis j) (basis (idx 0)) := by
    funext q
    fin_cases q <;> rfl
  simp_rw [hinput]
  have hb := hbianchi (basis (idx 0))
  simpa [cov, Ric, scalar, nablaRicAt, dScalar, TensorField.Tensor0SSpace.smul_apply,
    metricTraceInput_apply, hslot] using hb

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem levi_civita_nabla_contracted_bianchi
    (g : SmoothRiemannianMetric I M) {x : M}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (X Y : TangentSpace I x) :
    let cov := metricCov (I := I) (M := M) g
    let hcov := metricCov_smooth (I := I) (M := M) g
    let Ric := metricRicci (I := I) (M := M) g
    let nablaRic := totalNabla0S (I := I) 2 cov Ric
      (TensorNabla.Regularity.totalNabla0S_regularity (I := I) 2 cov hcov Ric)
    let nabla2Ric := totalNabla0SFun (I := I) 3 cov nablaRic x
    let scalar : M -> Real := fun y => metricTracePair0SAt (I := I) g (Ric y)
    let hscalar := trace02_smooth (I := I) g Ric
    let HessScalar := hessianSec (I := I) cov hcov scalar hscalar
    (∑ i : Idx, ∑ j : Idx,
      gInv i j * nabla2Ric (vec4 (I := I) X (basis i) (basis j) Y)) =
      (1 / 2 : Real) * HessScalar x (vec2 (I := I) X Y) := by
  classical
  dsimp only
  let cov := metricCov (I := I) (M := M) g
  let hcov := metricCov_smooth (I := I) (M := M) g
  let Ric := metricRicci (I := I) (M := M) g
  let nablaRic := totalNabla0S (I := I) 2 cov Ric
    (TensorNabla.Regularity.totalNabla0S_regularity (I := I) 2 cov hcov Ric)
  let scalar : M -> Real := fun y => metricTracePair0SAt (I := I) g (Ric y)
  let hscalar := trace02_smooth (I := I) g Ric
  let tail : Fin 1 -> TangentSpace I x := fun _ => Y
  have hmc : IsMetricCompatible (I := I) cov g := by
    simpa [cov, metricCov] using
      (leviCivitaConnection_isMetricCompatible (I := I) g)
  have htrace := nabla_metricTraceFirstTwo0S (I := I) (M := M) cov g hmc nablaRic
    basis gInv hinv X tail
  have hfield := levi_civita_contracted_bianchi_field (I := I) (M := M) g
  have hinput (i j) :
      Fin.cons X (metricTraceInput (I := I) (basis i) (basis j) tail) =
        vec4 (I := I) X (basis i) (basis j) Y := by
    funext q
    fin_cases q <;> rfl
  have htail : Fin.cons X tail = vec2 (I := I) X Y := by
    funext q
    fin_cases q <;> rfl
  simp_rw [hinput] at htrace
  calc
    (∑ i : Idx, ∑ j : Idx,
        gInv i j * totalNabla0SFun (I := I) 3 cov nablaRic x
          (vec4 (I := I) X (basis i) (basis j) Y)) =
      totalNabla0SFun (I := I) 1 cov
        (metricTraceFirstTwoField (I := I) (M := M) g nablaRic) x
        (Fin.cons X tail) := htrace.symm
    _ = totalNabla0SFun (I := I) 1 cov
        ((1 / 2 : Real) • duSec (I := I) scalar hscalar) x
        (Fin.cons X tail) := by rw [hfield]
    _ = (1 / 2 : Real) *
        hessianSec (I := I) cov hcov scalar hscalar x (vec2 (I := I) X Y) := by
      rw [totalNabla0SFun_smul]
      rw [htail]
      rfl

end DifferentialGeometry.Geometry.Connection
