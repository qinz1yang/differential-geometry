module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.RicciTrace
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Defs
public import DifferentialGeometry.Geometry.Curvature.Bochner.ContractedBianchi
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle _root_.Manifold DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Coordinates
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def hamiltonScalarHessianPerm : Equiv.Perm (Fin 4) where
  toFun q := if q = 0 then 2 else if q = 1 then 3 else if q = 2 then 0 else 1
  invFun q := if q = 0 then 2 else if q = 1 then 3 else if q = 2 then 0 else 1
  left_inv q := by
    fin_cases q <;> simp
  right_inv q := by
    fin_cases q <;> simp

private theorem sum_reorder_four
    {Idx : Type*} [Fintype Idx] {R : Type*} [AddCommMonoid R]
    (F : Idx -> Idx -> Idx -> Idx -> R) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, F i j k l) =
      ∑ k : Idx, ∑ i : Idx, ∑ l : Idx, ∑ j : Idx, F i j k l := by
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, F i j k l) =
        ∑ i : Idx, ∑ k : Idx, ∑ j : Idx, ∑ l : Idx, F i j k l := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    _ = ∑ k : Idx, ∑ i : Idx, ∑ j : Idx, ∑ l : Idx, F i j k l := by
      rw [Finset.sum_comm]
    _ = ∑ k : Idx, ∑ i : Idx, ∑ l : Idx, ∑ j : Idx, F i j k l := by
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]

variable [IsManifold I 1 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
private theorem metricNabla2Ric_coordinateFrameAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M)
    (d a i j : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx
      (𝕜 := Real) E) :
    metricNabla2Ric (I := I) (M := M) (S.metric t) x
        (vec4
          (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x d x)
          (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x a x)
          (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x i x)
          (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x j x)) =
      coordNab2Ric (I := I) S x t x d a i j := by
  let cov := S.connection t
  let Ric := S.ricci t
  let nablaRic := metricNablaRic (I := I) (M := M) (S.metric t)
  let nabla2Ric := metricNabla2Ric (I := I) (M := M) (S.metric t)
  have hsecond :
      DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 3 cov nablaRic nabla2Ric := by
    simpa [cov, Ric, nablaRic, nabla2Ric, metricNablaRic, metricNabla2Ric,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, metricCov, metricRicci] using
      (DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 3 cov nablaRic
        (DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          3 cov (by
            simpa [cov, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, metricCov] using
              metricCov_smooth (I := I) (M := M) (S.metric t)) nablaRic))
  have hnabla : ∀ y a i j,
      nablaRic y
          (vec3
            (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x a y)
            (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x i y)
            (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x j y)) =
        nablaRicComp (I := I) S
          (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x)
          t y a i j := by
    intro y p q r
    simp [nablaRic, metricNablaRic, nablaRicComp,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci,
      metricCov, metricRicci]
  exact coordNab2Can (I := I) S t x nablaRic nabla2Ric hsecond hnabla d a i j

noncomputable def hamiltonDivPAt
    (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor02At (I := I) (M := M) x :=
  roughLap0STensor (I := I) g (metricNabla2Ric (I := I) (M := M) g x) -
    metricTraceFirstTwo0STensor (I := I) g
      ((metricNabla2Ric (I := I) (M := M) g x).domDomCongr DifferentialGeometry.Geometry.Connection.MetricTrace.covariantFourTracePerm)

noncomputable def hamiltonScalarHessianAt
    (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor02At (I := I) (M := M) x :=
  metricTraceFirstTwo0STensor (I := I) g
    ((metricNabla2Ric (I := I) (M := M) g x).domDomCongr
      hamiltonScalarHessianPerm)

noncomputable def hamiltonRicciSquareAt
    (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor02At (I := I) (M := M) x :=
  metricTraceFirstTwo0STensor (I := I) g
    ((DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.product
      (metricRicci (I := I) (M := M) g x)
      (metricRicci (I := I) (M := M) g x)).domDomCongr DifferentialGeometry.Geometry.Curvature.ricciSquarePerm)

noncomputable def hamiltonCurvatureRicciAt
    (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor02At (I := I) (M := M) x :=
  metricTraceFirstTwo0STensor (I := I) g
    (metricTraceFirstTwo0STensor (I := I) g
      ((DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.product
        (metricRm04 (I := I) (M := M) g x)
        (metricRicci (I := I) (M := M) g x)).domDomCongr
          DifferentialGeometry.Geometry.Curvature.curvatureRicciPerm))

noncomputable def hamiltonMbarAt
    (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor02At (I := I) (M := M) x :=
  roughLap0STensor (I := I) g (metricNabla2Ric (I := I) (M := M) g x) -
      (1 / 2 : Real) • hamiltonScalarHessianAt (I := I) g x +
    2 • hamiltonCurvatureRicciAt (I := I) g x -
      hamiltonRicciSquareAt (I := I) g x

noncomputable def hamiltonMAt
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor02At (I := I) (M := M) x :=
  hamiltonMbarAt (I := I) g x +
    (1 / (2 * clock.elapsed) : Real) • metricRicci (I := I) (M := M) g x

omit [SigmaCompactSpace M] in
theorem hamiltonDivPAt_apply
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (A B : TangentSpace I x) :
    hamiltonDivPAt (I := I) g x (vec2 A B) =
      (∑ i : Idx, ∑ j : Idx,
          gInv i j * metricNabla2Ric (I := I) (M := M) g x
            (vec4 (basis i) (basis j) A B)) -
        ∑ i : Idx, ∑ j : Idx,
          gInv i j * metricNabla2Ric (I := I) (M := M) g x
            (vec4 (basis i) A B (basis j)) := by
  classical
  rw [hamiltonDivPAt, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply,
    roughLap0STensor_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hslots :
        metricTraceInput (I := I) (basis i) (basis j) (vec2 A B) =
          vec4 (basis i) (basis j) A B := by
      funext q
      fin_cases q <;> rfl
    rw [hslots]
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.domDomCongr_apply]
    have hslots :
        (fun q => metricTraceInput (I := I) (basis i) (basis j) (vec2 A B)
          (DifferentialGeometry.Geometry.Connection.MetricTrace.covariantFourTracePerm q)) = vec4 (basis i) A B (basis j) := by
      funext q
      fin_cases q <;> rfl
    rw [hslots]

omit [SigmaCompactSpace M] in
theorem hamiltonScalarHessianAt_apply
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (A B : TangentSpace I x) :
    hamiltonScalarHessianAt (I := I) g x (vec2 A B) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * metricNabla2Ric (I := I) (M := M) g x
          (vec4 A B (basis i) (basis j)) := by
  classical
  rw [hamiltonScalarHessianAt, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.domDomCongr_apply]
  have hslots :
      (fun q => metricTraceInput (I := I) (basis i) (basis j) (vec2 A B)
        (hamiltonScalarHessianPerm q)) = vec4 A B (basis i) (basis j) := by
    funext q
    fin_cases q <;> rfl
  rw [hslots]

omit [SigmaCompactSpace M] in
theorem hamiltonRicciSquareAt_apply
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (A B : TangentSpace I x) :
    hamiltonRicciSquareAt (I := I) g x (vec2 A B) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          (metricRicci (I := I) (M := M) g x (vec2 A (basis i)) *
            metricRicci (I := I) (M := M) g x (vec2 (basis j) B)) := by
  classical
  rw [hamiltonRicciSquareAt, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.domDomCongr_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.product_apply]
  have hleft :
      ((fun q => metricTraceInput (I := I) (basis i) (basis j) (vec2 A B)
        (DifferentialGeometry.Geometry.Curvature.ricciSquarePerm q)) ∘ Fin.castAdd 2) =
        vec2 A (basis i) := by
    funext q
    fin_cases q <;> rfl
  have hright :
      ((fun q => metricTraceInput (I := I) (basis i) (basis j) (vec2 A B)
        (DifferentialGeometry.Geometry.Curvature.ricciSquarePerm q)) ∘ Fin.natAdd 2) =
        vec2 (basis j) B := by
    funext q
    fin_cases q <;> rfl
  rw [hleft, hright]

omit [SigmaCompactSpace M] in
theorem hamiltonCurvatureRicciAt_apply
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (A B : TangentSpace I x) :
    hamiltonCurvatureRicciAt (I := I) g x (vec2 A B) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          (∑ k : Idx, ∑ l : Idx,
            gInv k l *
              (metricRm04 (I := I) (M := M) g x
                  (vec4 A (basis k) (basis i) B) *
                metricRicci (I := I) (M := M) g x
                  (vec2 (basis l) (basis j)))) := by
  classical
  rw [hamiltonCurvatureRicciAt, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.domDomCongr_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.product_apply]
  have hleft :
      ((fun q =>
        metricTraceInput (I := I) (basis k) (basis l)
          (metricTraceInput (I := I) (basis i) (basis j) (vec2 A B))
          (DifferentialGeometry.Geometry.Curvature.curvatureRicciPerm q)) ∘ Fin.castAdd 2) =
        vec4 A (basis k) (basis i) B := by
    funext q
    fin_cases q <;> rfl
  have hright :
      ((fun q =>
        metricTraceInput (I := I) (basis k) (basis l)
          (metricTraceInput (I := I) (basis i) (basis j) (vec2 A B))
          (DifferentialGeometry.Geometry.Curvature.curvatureRicciPerm q)) ∘ Fin.natAdd 4) =
        vec2 (basis l) (basis j) := by
    funext q
    fin_cases q <;> rfl
  rw [hleft, hright]

omit [SigmaCompactSpace M] in
theorem hamiltonCurvatureRicciAt_eq_raised_contraction
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (A B : TangentSpace I x) :
    hamiltonCurvatureRicciAt (I := I) g x (vec2 A B) =
      ∑ k : Idx, ∑ i : Idx,
        metricRm04 (I := I) (M := M) g x
            (vec4 A (basis k) (basis i) B) *
          raised02CompAt (I := I) basis gInv
            (metricRicci (I := I) (M := M) g x) k i := by
  rw [hamiltonCurvatureRicciAt_apply (I := I) g basis gInv hinv A B]
  calc
    (∑ i : Idx, ∑ j : Idx,
        gInv i j *
          (∑ k : Idx, ∑ l : Idx,
            gInv k l *
              (metricRm04 (I := I) (M := M) g x
                  (vec4 A (basis k) (basis i) B) *
                metricRicci (I := I) (M := M) g x
                  (vec2 (basis l) (basis j))))) =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        gInv i j *
          (gInv k l *
            (metricRm04 (I := I) (M := M) g x
                (vec4 A (basis k) (basis i) B) *
              metricRicci (I := I) (M := M) g x
                (vec2 (basis l) (basis j)))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
    _ = ∑ k : Idx, ∑ i : Idx, ∑ l : Idx, ∑ j : Idx,
        gInv i j *
          (gInv k l *
            (metricRm04 (I := I) (M := M) g x
                (vec4 A (basis k) (basis i) B) *
              metricRicci (I := I) (M := M) g x
                (vec2 (basis l) (basis j)))) :=
      sum_reorder_four (fun i j k l =>
        gInv i j *
          (gInv k l *
            (metricRm04 (I := I) (M := M) g x
                (vec4 A (basis k) (basis i) B) *
              metricRicci (I := I) (M := M) g x
                (vec2 (basis l) (basis j)))))
    _ = ∑ k : Idx, ∑ i : Idx,
        metricRm04 (I := I) (M := M) g x
            (vec4 A (basis k) (basis i) B) *
          raised02CompAt (I := I) basis gInv
            (metricRicci (I := I) (M := M) g x) k i := by
      unfold raised02CompAt
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring

omit [SigmaCompactSpace M] in
theorem hamiltonCurvatureRicciAt_eq_neg_rm04RicciContractionAt
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (a b : Idx) :
    hamiltonCurvatureRicciAt (I := I) g x (vec2 (basis a) (basis b)) =
      -rm04RicciContractionAt (I := I) basis
        (metricRm04 (I := I) (M := M) g x) gInv
        (metricRicci (I := I) (M := M) g x) a b := by
  let K := metricCurvatureSections (I := I) (M := M) g
  have hOutput : Rm04OutputSkewAt (I := I)
      (metricRm04 (I := I) (M := M) g x) := by
    simpa using
      (DifferentialGeometry.Geometry.Connection.rm04OutputSkewAt_of_leviCivita_realizes
        (I := I) g (metricRm04 (I := I) (M := M) g) K.rm04Realizes
        (x := x))
  rw [hamiltonCurvatureRicciAt_eq_raised_contraction
    (I := I) g basis gInv hinv (basis a) (basis b)]
  unfold rm04RicciContractionAt
  calc
    (∑ k : Idx, ∑ i : Idx,
        metricRm04 (I := I) (M := M) g x
            (vec4 (basis a) (basis k) (basis i) (basis b)) *
          raised02CompAt (I := I) basis gInv
            (metricRicci (I := I) (M := M) g x) k i) =
      ∑ k : Idx, ∑ i : Idx,
        (-metricRm04 (I := I) (M := M) g x
            (vec4 (basis a) (basis k) (basis b) (basis i))) *
          raised02CompAt (I := I) basis gInv
            (metricRicci (I := I) (M := M) g x) k i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hOutput (basis a) (basis k) (basis i) (basis b)]
    _ = -(∑ k : Idx, ∑ i : Idx,
        metricRm04 (I := I) (M := M) g x
            (vec4 (basis a) (basis k) (basis b) (basis i)) *
          raised02CompAt (I := I) basis gInv
            (metricRicci (I := I) (M := M) g x) k i) := by
      simp only [neg_mul, Finset.sum_neg_distrib]

omit [SigmaCompactSpace M] in
private theorem hamiltonScalarHessianAt_eq_hessianScalar
    (g : SmoothRiemannianMetric I M) (x : M) :
    hamiltonScalarHessianAt (I := I) g x =
      hessianScalar (I := I) (M := M) g x := by
  classical
  obtain ⟨basis, horth⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) (M := M) g x
  let delta : Fin (Module.finrank ℝ (TangentSpace I x)) →
      Fin (Module.finrank ℝ (TangentSpace I x)) → ℝ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric
  have hinv : MetricInverseInBasis (I := I) (M := M) g x basis delta :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal
      (I := I) g basis horth
  apply DifferentialGeometry.Geometry.TensorField.Coordinates.ext0S_basis (I := I) basis
  intro slots
  let a : Fin (Module.finrank ℝ (TangentSpace I x)) := slots 0
  let b : Fin (Module.finrank ℝ (TangentSpace I x)) := slots 1
  have hslots : (fun i : Fin 2 => basis (slots i)) = vec2 (basis a) (basis b) := by
    funext i
    fin_cases i <;> rfl
  simp only [DifferentialGeometry.Geometry.TensorField.Coordinates.component0S_apply, hslots]
  rw [hamiltonScalarHessianAt_apply (I := I) g basis delta hinv (basis a) (basis b)]
  rw [hessianScalar_apply_def]
  exact (DifferentialGeometry.Geometry.Connection.MetricTrace.hessian_metricTrace_eq_sum_secondCovariantDerivative (I := I) (M := M)
    (metricCov g) (metricCov_smooth (I := I) g) g
    (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible (I := I) g)
    (metricRicci (I := I) (M := M) g) basis delta hinv (basis a) (basis b)).symm

omit [SigmaCompactSpace M] in
private theorem hamiltonRicciSquareAt_eq_ricciSquare
    (g : SmoothRiemannianMetric I M) (x : M) :
    hamiltonRicciSquareAt (I := I) g x =
      ricciSquare (I := I) (M := M) g x := by
  unfold hamiltonRicciSquareAt ricciSquare
  rfl

omit [SigmaCompactSpace M] in
private theorem hamiltonCurvatureRicciAt_eq_rmRicciContraction
    (g : SmoothRiemannianMetric I M) (x : M) :
    hamiltonCurvatureRicciAt (I := I) g x =
      rmRicciContraction (I := I) (M := M) g x := by
  unfold hamiltonCurvatureRicciAt rmRicciContraction
  rfl


omit [SigmaCompactSpace M] in
theorem hamiltonDivPAt_eq_rough_laplacian
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M) :
    hamiltonDivPAt (I := I) (S.metric (t : Real)) x =
      roughLap0STensor (I := I) (S.metric (t : Real))
          (metricNabla2Ric (I := I) (M := M) (S.metric (t : Real)) x) -
        (1 / 2 : Real) •
          hamiltonScalarHessianAt (I := I) (S.metric (t : Real)) x -
        hamiltonRicciSquareAt (I := I) (S.metric (t : Real)) x +
        hamiltonCurvatureRicciAt (I := I) (S.metric (t : Real)) x := by
  let _ : IsSolutionOn (I := I) S D := hS
  rw [hamiltonDivPAt,
    metricTraceFirstTwo_nabla2Ric_eq_half_hessian_add_ricciSquare_sub_curvatureRicci
      (I := I) (M := M) (S.metric (t : ℝ)) x,
    hamiltonScalarHessianAt_eq_hessianScalar,
    hamiltonRicciSquareAt_eq_ricciSquare,
    hamiltonCurvatureRicciAt_eq_rmRicciContraction]
  module

omit [SigmaCompactSpace M] in
theorem hamiltonMbarAt_eq_hamiltonDivPAt_add
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M) :
    hamiltonMbarAt (I := I) (S.metric (t : Real)) x =
      hamiltonDivPAt (I := I) (S.metric (t : Real)) x +
        hamiltonCurvatureRicciAt (I := I) (S.metric (t : Real)) x := by
  rw [hamiltonMbarAt, hamiltonDivPAt_eq_rough_laplacian (I := I) S hS t x]
  module

omit [SigmaCompactSpace M] in
theorem hamiltonMAt_eq_hamiltonDivPAt_add
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular) (x : M) :
    hamiltonMAt (I := I) clock (S.metric clock.time) x =
      hamiltonDivPAt (I := I) (S.metric clock.time) x +
          hamiltonCurvatureRicciAt (I := I) (S.metric clock.time) x +
        (1 / (2 * clock.elapsed) : Real) •
          metricRicci (I := I) (M := M) (S.metric clock.time) x := by
  rw [hamiltonMAt,
    hamiltonMbarAt_eq_hamiltonDivPAt_add (I := I) S hS ⟨clock.time, ht⟩ x]

omit [SigmaCompactSpace M] in
theorem hamiltonMAt_apply
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (A B : TangentSpace I x) :
    hamiltonMAt (I := I) clock (S.metric clock.time) x (vec2 A B) =
      hamiltonDivPAt (I := I) (S.metric clock.time) x (vec2 A B) +
        hamiltonCurvatureRicciAt (I := I) (S.metric clock.time) x (vec2 A B) +
        (1 / (2 * clock.elapsed) : Real) *
          metricRicci (I := I) (M := M) (S.metric clock.time) x (vec2 A B) := by
  have h := hamiltonMAt_eq_hamiltonDivPAt_add (I := I) S hS clock ht x
  have hAB := congrArg (fun T => T (vec2 A B)) h
  simpa only [add_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, smul_eq_mul] using hAB

omit [SigmaCompactSpace M] in
theorem hamiltonMAt_apply_basis
    {D : Analysis.TimeInterval.RealTimeInterval}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M)
      (S.metric clock.time) x basis gInv)
    (a b : Idx) :
    hamiltonMAt (I := I) clock (S.metric clock.time) x
        (vec2 (basis a) (basis b)) =
      (∑ i : Idx, ∑ j : Idx,
        gInv i j * metricNabla2Ric (I := I) (M := M)
          (S.metric clock.time) x
          (vec4 (basis i) (basis j) (basis a) (basis b))) -
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * metricNabla2Ric (I := I) (M := M)
          (S.metric clock.time) x
          (vec4 (basis i) (basis a) (basis b) (basis j)) +
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          (∑ k : Idx, ∑ l : Idx,
            gInv k l *
              (metricRm04 (I := I) (M := M) (S.metric clock.time) x
                  (vec4 (basis a) (basis k) (basis i) (basis b)) *
                metricRicci (I := I) (M := M) (S.metric clock.time) x
                  (vec2 (basis l) (basis j)))) +
      (1 / (2 * clock.elapsed) : Real) *
        metricRicci (I := I) (M := M) (S.metric clock.time) x
          (vec2 (basis a) (basis b)) := by
  rw [hamiltonMAt_apply (I := I) S hS clock ht x
      (basis a) (basis b),
    hamiltonDivPAt_apply (I := I) (S.metric clock.time)
      basis gInv hinv (basis a) (basis b),
    hamiltonCurvatureRicciAt_apply (I := I)
      (S.metric clock.time) basis gInv hinv (basis a) (basis b)]

omit [SigmaCompactSpace M] in
theorem hamiltonMAt_metricTrace_eq
    [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (ht : clock.time ∈ D.regular) (x : M) :
    metricTracePair0SAt (I := I) (S.metric clock.time)
        (hamiltonMAt (I := I) clock (S.metric clock.time) x) =
      (1 / 2 : Real) *
        (deriv (fun s : Real => S.scalar s x) clock.time +
          S.scalar clock.time x / clock.elapsed) := by
  classical
  let basis := coordinateFrameAtToBasis (I := I) x
  let gInv : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real :=
    fun i j => coordInv (I := I) S x clock.time x i j
  have hinv : MetricInverseInBasis (I := I) (M := M)
      (S.metric clock.time) x basis gInv := by
    simpa [basis, gInv] using coordInvReal (I := I) S x clock.time
  have hrough :
      metricTracePair0SAt (I := I) (S.metric clock.time)
          (roughLap0STensor (I := I) (S.metric clock.time)
            (metricNabla2Ric (I := I) (M := M) (S.metric clock.time) x)) =
        scalarLaplacianTraceInFrame (M := M) (coordInv (I := I) S x)
          (coordRoughRic (I := I) S x (coordNab2Ric (I := I) S x))
          clock.time x := by
    rw [metricTracePair0SAt_eq_sum_basis (I := I)
      (S.metric clock.time) basis gInv hinv]
    unfold scalarLaplacianTraceInFrame coordRoughRic
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [roughLap0STensor_apply,
      metricTraceFirstTwo0SAt_eq_sum_basis (I := I)
        (S.metric clock.time) basis gInv hinv]
    unfold metricTrace0S2InBasis
    simp only [gInv, basis, coordinateFrameAt_toBasis_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hinput :
        metricTraceInput (I := I)
            (coordinateFrameAt (I := I) x i x)
            (coordinateFrameAt (I := I) x j x)
            (vec2
              (coordinateFrameAt (I := I) x a x)
              (coordinateFrameAt (I := I) x b x)) =
          vec4
            (coordinateFrameAt (I := I) x i x)
            (coordinateFrameAt (I := I) x j x)
            (coordinateFrameAt (I := I) x a x)
            (coordinateFrameAt (I := I) x b x) := by
      funext q
      fin_cases q <;> rfl
    rw [hinput, metricNabla2Ric_coordinateFrameAt (I := I) S clock.time x]
  have hhess :
      metricTracePair0SAt (I := I) (S.metric clock.time)
          (hamiltonScalarHessianAt (I := I) (S.metric clock.time) x) =
        scalarLaplacianTraceInFrame (M := M) (coordInv (I := I) S x)
          (coordRoughRic (I := I) S x (coordNab2Ric (I := I) S x))
          clock.time x := by
    rw [metricTracePair0SAt_eq_sum_basis (I := I)
      (S.metric clock.time) basis gInv hinv]
    calc
      (∑ a, ∑ b, gInv a b *
          hamiltonScalarHessianAt (I := I) (S.metric clock.time) x
            (vec2 (basis a) (basis b))) =
          ∑ a, ∑ b, coordInv (I := I) S x clock.time x a b *
            scalarHessianFromNabla2RicInFrame (M := M)
              (coordInv (I := I) S x) (coordNab2Ric (I := I) S x)
              clock.time x a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hamiltonScalarHessianAt_apply (I := I)
          (S.metric clock.time) basis gInv hinv (basis a) (basis b)]
        unfold scalarHessianFromNabla2RicInFrame
        simp only [gInv, basis, coordinateFrameAt_toBasis_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [metricNabla2Ric_coordinateFrameAt (I := I) S clock.time x]
      _ = scalarLaplacianTraceInFrame (M := M) (coordInv (I := I) S x)
          (roughLapRicInFrame (M := M) (coordInv (I := I) S x)
            (coordNab2Ric (I := I) S x)) clock.time x :=
        scalarHessianFromNabla2Ric_trace_eq_roughLapRic_trace
          (M := M) (coordInv (I := I) S x) (coordNab2Ric (I := I) S x)
            clock.time x
      _ = scalarLaplacianTraceInFrame (M := M) (coordInv (I := I) S x)
          (coordRoughRic (I := I) S x (coordNab2Ric (I := I) S x))
          clock.time x := by rfl
  have hnorm :
      ricciNormSqInFrame (I := I) S (coordInv (I := I) S x)
          (coordinateFrameAt (I := I) x) clock.time x =
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric clock.time) x 2
          (S.ricci clock.time x) := by
    exact ricciNormSq_basis (I := I) S (coordInv (I := I) S x)
      (coordinateFrameAt (I := I) x) basis hinv
      (by intro i; simp [basis, coordinateFrameAt_toBasis_apply])
  have hInvSym : ∀ i j : CoordinateIdx (𝕜 := Real) E,
      coordInv (I := I) S x clock.time x i j =
        coordInv (I := I) S x clock.time x j i :=
    MetricInverseInBasis.symmetric (I := I) (M := M) (S.metric clock.time) x
      basis gInv hinv
  have hRicSym : ∀ i j : CoordinateIdx (𝕜 := Real) E,
      ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x)
          clock.time x i j =
        ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x)
          clock.time x j i := by
    intro i j
    have h := metricRicciSymm (I := I) (M := M)
      (S.metric clock.time) basis gInv hinv i j
    simpa [ricciCompInFrame, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
      basis, coordinateFrameAt_toBasis_apply] using h
  have hsquareComp : ∀ a b : CoordinateIdx (𝕜 := Real) E,
      hamiltonRicciSquareAt (I := I) (S.metric clock.time) x
          (vec2 (basis a) (basis b)) =
        ricciQuadraticCompInFrame (I := I) S (coordInv (I := I) S x)
          (coordinateFrameAt (I := I) x) clock.time x a b := by
    intro a b
    rw [hamiltonRicciSquareAt_apply (I := I) (S.metric clock.time)
      basis gInv hinv (basis a) (basis b)]
    simp only [ricciQuadraticCompInFrame, ricciOneUpCompInFrame,
      ricciCompInFrame, gInv, basis, Finset.sum_mul,
      coordinateFrameAt_toBasis_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
    calc
      (∑ i, ∑ j,
          coordInv (I := I) S x clock.time x i j *
            (metricRicciAt (I := I) (M := M) (S.metric clock.time) x
                (vec2 (coordinateFrameAt (I := I) x a x)
                  (coordinateFrameAt (I := I) x i x)) *
              metricRicciAt (I := I) (M := M) (S.metric clock.time) x
                (vec2 (coordinateFrameAt (I := I) x j x)
                  (coordinateFrameAt (I := I) x b x)))) =
        ∑ j, ∑ i,
          coordInv (I := I) S x clock.time x i j *
            (metricRicciAt (I := I) (M := M) (S.metric clock.time) x
                (vec2 (coordinateFrameAt (I := I) x a x)
                  (coordinateFrameAt (I := I) x i x)) *
              metricRicciAt (I := I) (M := M) (S.metric clock.time) x
                (vec2 (coordinateFrameAt (I := I) x j x)
                  (coordinateFrameAt (I := I) x b x))) := by rw [Finset.sum_comm]
      _ = ∑ i, ∑ j,
          coordInv (I := I) S x clock.time x i j *
              metricRicciAt (I := I) (M := M) (S.metric clock.time) x
                (vec2 (coordinateFrameAt (I := I) x a x)
                  (coordinateFrameAt (I := I) x j x)) *
            metricRicciAt (I := I) (M := M) (S.metric clock.time) x
              (vec2 (coordinateFrameAt (I := I) x i x)
                (coordinateFrameAt (I := I) x b x)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hInvSym j i]
        ring
  have hsquare :
      metricTracePair0SAt (I := I) (S.metric clock.time)
          (hamiltonRicciSquareAt (I := I) (S.metric clock.time) x) =
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric clock.time) x 2
          (S.ricci clock.time x) := by
    rw [metricTracePair0SAt_eq_sum_basis (I := I)
      (S.metric clock.time) basis gInv hinv]
    simp_rw [hsquareComp]
    rw [scalarTrace_ricciQuadraticTerm_eq_ricciNormSq_at
      (I := I) S (coordInv (I := I) S x) (coordinateFrameAt (I := I) x)
        clock.time x hInvSym hRicSym]
    exact hnorm
  have hcurv :
      metricTracePair0SAt (I := I) (S.metric clock.time)
          (hamiltonCurvatureRicciAt (I := I) (S.metric clock.time) x) =
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric clock.time) x 2
          (S.ricci clock.time x) := by
    let K := metricCurvatureSections (I := I) (M := M) (S.metric clock.time)
    have hLower : Rm04LowersRm13At (I := I) (S.metric clock.time) x
        (metricRm13 (I := I) (M := M) (S.metric clock.time) x)
        (metricRm04 (I := I) (M := M) (S.metric clock.time) x) :=
      rm04LowersRm13At_of_realizes (I := I) (S.metric clock.time)
        (metricCov (I := I) (M := M) (S.metric clock.time))
        (metricRm13 (I := I) (M := M) (S.metric clock.time))
        (metricRm04 (I := I) (M := M) (S.metric clock.time))
        K.rm13Realizes K.rm04Realizes x
    have hTrace : RicciRealizesRm04FirstTraceAt (I := I)
        (metricRicci (I := I) (M := M) (S.metric clock.time) x)
        (metricRm04 (I := I) (M := M) (S.metric clock.time) x)
        gInv basis := by
      exact ricciFirstTraceAt_of_curvatureTensor_section (I := I)
        (S.metric clock.time) basis gInv hinv
        (metricRicci (I := I) (M := M) (S.metric clock.time))
        (metricRm13 (I := I) (M := M) (S.metric clock.time))
        (metricRm04 (I := I) (M := M) (S.metric clock.time))
        K.ricciRealizes hLower
    have hOutput : Rm04OutputSkewAt (I := I)
        (metricRm04 (I := I) (M := M) (S.metric clock.time) x) := by
      exact DifferentialGeometry.Geometry.Connection.rm04OutputSkewAt_of_leviCivita_realizes
        (I := I) (S.metric clock.time)
        (metricRm04 (I := I) (M := M) (S.metric clock.time))
        K.rm04Realizes
    have hmain := metricTrace_rm04RicciContractionAt_eq_neg_inner
      (I := I) basis
      (metricRm04 (I := I) (M := M) (S.metric clock.time) x)
      gInv (metricRicci (I := I) (M := M) (S.metric clock.time) x)
      hTrace hOutput
    have hmain' :
        (∑ a, ∑ b, gInv a b *
          rm04RicciContractionAt (I := I) basis
            (metricRm04 (I := I) (M := M) (S.metric clock.time) x)
            gInv (metricRicci (I := I) (M := M) (S.metric clock.time) x)
            a b) =
          -ricciNormSqInFrame (I := I) S (coordInv (I := I) S x)
            (coordinateFrameAt (I := I) x) clock.time x := by
      simpa [gInv, basis, raised02CompAt, raisedRicciCompInFrame,
        DifferentialGeometry.Geometry.Curvature.raisedRicciComponentsInFrame,
        ricciNormSqInFrame, ricciCompInFrame, ricciTwoTensorField,
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
        coordinateFrameAt_toBasis_apply] using hmain
    rw [metricTracePair0SAt_eq_sum_basis (I := I)
      (S.metric clock.time) basis gInv hinv]
    calc
      (∑ a, ∑ b, gInv a b *
          hamiltonCurvatureRicciAt (I := I) (S.metric clock.time) x
            (vec2 (basis a) (basis b))) =
        -(∑ a, ∑ b, gInv a b *
          rm04RicciContractionAt (I := I) basis
            (metricRm04 (I := I) (M := M) (S.metric clock.time) x)
            gInv (metricRicci (I := I) (M := M) (S.metric clock.time) x)
            a b) := by
          simp_rw [hamiltonCurvatureRicciAt_eq_neg_rm04RicciContractionAt
            (I := I) (S.metric clock.time) basis gInv hinv]
          simp only [mul_neg, Finset.sum_neg_distrib]
      _ = ricciNormSqInFrame (I := I) S (coordInv (I := I) S x)
          (coordinateFrameAt (I := I) x) clock.time x := by rw [hmain']; ring
      _ = DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric clock.time) x 2
          (S.ricci clock.time x) := hnorm
  have hlap := scalarLaplacianTraceInFrame_coord_eq_laplacianAt
    (I := I) S x (⟨clock.time, ht⟩)
  have hevolWithin := scalarEvolution_of_isSolution (I := I) S hS
    (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) (fun _ => rfl) (fun _ => rfl) ⟨clock.time, ht⟩ x
  have hevol := hevolWithin.hasDerivAt (D.regular_mem_nhds ht)
  have hderiv :
      deriv (fun s : Real => S.scalar s x) clock.time =
        Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) clock.time
            (S.scalar clock.time) x +
          2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric clock.time) x 2
            (S.ricci clock.time x) := hevol.deriv
  have hric :
      metricRicci (I := I) (M := M) (S.metric clock.time) x =
        S.ricciAt clock.time x := by
    rfl
  unfold hamiltonMAt hamiltonMbarAt
  simp only [two_smul, metricTracePair0SAt_add, metricTracePair0SAt_sub,
    metricTracePair0SAt_smul]
  rw [hrough, hhess, hcurv, hsquare, hlap, hderiv, hric,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply]
  ring

omit [SigmaCompactSpace M] in
private theorem hamiltonRicciSquareAt_symm
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (a b : Idx) :
    hamiltonRicciSquareAt (I := I) g x (vec2 (basis a) (basis b)) =
      hamiltonRicciSquareAt (I := I) g x (vec2 (basis b) (basis a)) := by
  classical
  have hInv : ∀ i j, gInv i j = gInv j i :=
    MetricInverseInBasis.symmetric (I := I) (M := M) g x basis gInv hinv
  have hRic : ∀ i j,
      metricRicci (I := I) (M := M) g x (vec2 (basis i) (basis j)) =
        metricRicci (I := I) (M := M) g x (vec2 (basis j) (basis i)) :=
    metricRicciSymm (I := I) (M := M) g basis gInv hinv
  rw [hamiltonRicciSquareAt_apply (I := I) g basis gInv hinv,
    hamiltonRicciSquareAt_apply (I := I) g basis gInv hinv]
  calc
    (∑ i : Idx, ∑ j : Idx,
        gInv i j *
          (metricRicci (I := I) (M := M) g x (vec2 (basis a) (basis i)) *
            metricRicci (I := I) (M := M) g x (vec2 (basis j) (basis b)))) =
      ∑ j : Idx, ∑ i : Idx,
        gInv i j *
          (metricRicci (I := I) (M := M) g x (vec2 (basis a) (basis i)) *
            metricRicci (I := I) (M := M) g x (vec2 (basis j) (basis b))) := by
      rw [Finset.sum_comm]
    _ = ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          (metricRicci (I := I) (M := M) g x (vec2 (basis b) (basis i)) *
            metricRicci (I := I) (M := M) g x (vec2 (basis j) (basis a))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hInv j i, hRic a j, hRic i b]
      ring

omit [SigmaCompactSpace M] in
private theorem hamiltonCurvatureRicciAt_symm
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (a b : Idx) :
    hamiltonCurvatureRicciAt (I := I) g x (vec2 (basis a) (basis b)) =
      hamiltonCurvatureRicciAt (I := I) g x (vec2 (basis b) (basis a)) := by
  let K := metricCurvatureSections (I := I) (M := M) g
  have hPair : ∀ W X Y Z : TangentSpace I x,
      metricRm04 (I := I) (M := M) g x (vec4 W X Y Z) =
        metricRm04 (I := I) (M := M) g x (vec4 Y Z W X) := by
    simpa using
      (DifferentialGeometry.Geometry.Connection.rm04PairSymmAt_of_leviCivita_realizes
        (I := I) g (metricRm04 (I := I) (M := M) g) K.rm04Realizes (x := x))
  have hRic : ∀ i j,
      metricRicci (I := I) (M := M) g x (vec2 (basis i) (basis j)) =
        metricRicci (I := I) (M := M) g x (vec2 (basis j) (basis i)) :=
    metricRicciSymm (I := I) (M := M) g basis gInv hinv
  have hInv : ∀ i j, gInv i j = gInv j i :=
    MetricInverseInBasis.symmetric (I := I) (M := M) g x basis gInv hinv
  rw [hamiltonCurvatureRicciAt_eq_neg_rm04RicciContractionAt
      (I := I) g basis gInv hinv a b,
    hamiltonCurvatureRicciAt_eq_neg_rm04RicciContractionAt
      (I := I) g basis gInv hinv b a,
    rm04RicciContractionAt_symm (I := I) basis
      (metricRm04 (I := I) (M := M) g x) gInv
      (metricRicci (I := I) (M := M) g x) hPair hRic hInv a b]

omit [SigmaCompactSpace M] in
theorem hamiltonMbarAt_symm
    (g : SmoothRiemannianMetric I M) (x : M)
    (A B : TangentSpace I x) :
    hamiltonMbarAt (I := I) g x (vec2 A B) =
      hamiltonMbarAt (I := I) g x (vec2 B A) := by
  classical
  let basis := DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis
    (I := I) x
  let gInv : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
    fun i j =>
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent
        (I := I) g x i j (extChartAt I x x)
  have hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv := by
    simpa [basis, gInv] using
      (DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
        (I := I) g x)
  have hcomp : ∀ a b,
      hamiltonMbarAt (I := I) g x (vec2 (basis a) (basis b)) =
        hamiltonMbarAt (I := I) g x (vec2 (basis b) (basis a)) := by
    intro a b
    have hrough :
        roughLap0STensor (I := I) g (metricNabla2Ric (I := I) (M := M) g x)
            (vec2 (basis a) (basis b)) =
          roughLap0STensor (I := I) g (metricNabla2Ric (I := I) (M := M) g x)
            (vec2 (basis b) (basis a)) := by
      rw [roughLap0STensor_apply, roughLap0STensor_apply,
        metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv,
        metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
      unfold metricTrace0S2InBasis
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hleft :
          metricTraceInput (I := I) (basis i) (basis j) (vec2 (basis a) (basis b)) =
            vec4 (basis i) (basis j) (basis a) (basis b) := by
        funext q
        fin_cases q <;> rfl
      have hright :
          metricTraceInput (I := I) (basis i) (basis j) (vec2 (basis b) (basis a)) =
            vec4 (basis i) (basis j) (basis b) (basis a) := by
        funext q
        fin_cases q <;> rfl
      rw [hleft, hright, metricNabla2Ric_last_two_symm (I := I) (M := M)]
    have hhess :
        hamiltonScalarHessianAt (I := I) g x (vec2 (basis a) (basis b)) =
          hamiltonScalarHessianAt (I := I) g x (vec2 (basis b) (basis a)) := by
      rw [hamiltonScalarHessianAt_apply (I := I) g basis gInv hinv,
        hamiltonScalarHessianAt_apply (I := I) g basis gInv hinv]
      simpa [metricNabla2Ric, metricNablaRic, metricCov, metricRicci] using
        (DifferentialGeometry.Geometry.Curvature.Metric.scalar_curvature_hessian_trace_symmetric
          (I := I) (M := M) g basis gInv hinv a b)
    have hsquare := hamiltonRicciSquareAt_symm (I := I) g basis gInv hinv a b
    have hcurv := hamiltonCurvatureRicciAt_symm (I := I) g basis gInv hinv a b
    simp only [hamiltonMbarAt, two_smul, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply,
      add_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, smul_eq_mul]
    rw [hrough, hhess, hcurv, hsquare]
  have hsymm :=
    DifferentialGeometry.Geometry.Coordinates.NablaComponents.tensor0S_two_symm_of_coordFrame
      (I := I) basis (hamiltonMbarAt (I := I) g x) hcomp A B
  have hleft : (fun q : Fin 2 => if q = 0 then A else B) = vec2 A B := by
    funext q
    fin_cases q <;> rfl
  have hright : (fun q : Fin 2 => if q = 0 then B else A) = vec2 B A := by
    funext q
    fin_cases q <;> rfl
  rw [hleft, hright] at hsymm
  exact hsymm

omit [SigmaCompactSpace M] in
theorem hamiltonMAt_symm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (clock : Analysis.Multilinear.Alternating.HarnackClock) (x : M)
    (A B : TangentSpace I x) :
    hamiltonMAt (I := I) clock (S.metric clock.time) x (vec2 A B) =
      hamiltonMAt (I := I) clock (S.metric clock.time) x (vec2 B A) := by
  have hRic :
      metricRicci (I := I) (M := M) (S.metric clock.time) x (vec2 A B) =
        metricRicci (I := I) (M := M) (S.metric clock.time) x (vec2 B A) := by
    simpa using
      metricRicciAt_symm (I := I) (M := M) (S.metric clock.time) x A B
  simp only [hamiltonMAt, add_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply]
  rw [hamiltonMbarAt_symm (I := I), hRic]

end DifferentialGeometry.RicciFlow
