module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.Divergence
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.Nabla0SFunAgreement
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.Tensor0SScalarLiftCovariantDerivativeAgreement
public import DifferentialGeometry.Geometry.Operator.MetricTraceOrthonormalFrame
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity

@[expose] public section

noncomputable section

set_option autoImplicit false

open Bundle DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Elliptic


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]
variable [CompactSpace M] [I.Boundaryless]

section Lift

variable {s : ℕ}

def ccLift0S (g : SmoothRiemannianMetric I M)
    (T : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    SmoothCcTensor g 0 s where
  toSection := unitScalarRSLiftCₛ (I := I) (M := M) T
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem ccLift0S_toSection (g : SmoothRiemannianMetric I M)
    (T : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) :
    (ccLift0S (I := I) g T).toSection x =
      unitScalarRSLiftSection (I := I) (M := M) (fun y : M => T y) x := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem ccLift0S_unit (g : SmoothRiemannianMetric I M)
    (T : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) :
    (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        (ccLift0S (I := I) g T).toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) = T x :=
  unitScalarRSLiftSection_apply_unit (I := I) (M := M) (fun y : M => T y) x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem ccLift0S_unitModel (g : SmoothRiemannianMetric I M)
    (T : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) :
    Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g s (ccLift0S (I := I) g T) x =
      Tensor0SSpace.toModel (T x) := by
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        (ccLift0S (I := I) g T).toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) = Tensor0SSpace.toModel (T x)
  rw [ccLift0S_unit]

end Lift

section Identification

variable {s : ℕ}

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem covDerivLift_unit (g : SmoothRiemannianMetric I M)
    (T : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x : M) (v : TangentSpace I x) (slots : Fin s → TangentSpace I x) :
    (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 s (leviCivitaConnection (I := I) g)
          (fun y : M => (ccLift0S (I := I) g T).toSection y) x v)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) slots =
      metricNabla0S (I := I) g T x (Fin.cons v slots) := by
  classical
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x v
  subst hX
  have hsec : (fun y : M =>
      (show Tensor0SSpace 0 I y →L[Real] Tensor0SSpace s I y from
        (ccLift0S (I := I) g T).toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) =
      (fun y : M => T y) := by
    funext y
    exact ccLift0S_unit (I := I) g T y
  have key :
      (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 s (leviCivitaConnection (I := I) g)
          (fun y : M => (ccLift0S (I := I) g T).toSection y) x (X x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s
        (leviCivitaConnection (I := I) g) X T x := by
    have hunit := covDeriv_unit_eval_eq (I := I) (M := M) g s
      (ccLift0S (I := I) g T).toSection x (X x)
    rw [hunit]
    rw [hsec]
    exact (nabla0SFun_eq_tensor0SCovariantDerivative (I := I) g s X T x).symm
  have hslot :
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s
          (leviCivitaConnection (I := I) g) X T x slots =
        metricNabla0S (I := I) g T x (Fin.cons (X x) slots) :=
    (TensorNabla.Iterated.totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s
      (leviCivitaConnection (I := I) g) X T x slots).symm
  exact (congrArg (fun A : Tensor0SSpace s I x => A slots) key).trans hslot

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem tensor0SSum_apply {x : M} {s : ℕ} {ι : Type*} (t : Finset ι)
    (F : ι → Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (m : Fin s → TangentSpace I x) :
    (∑ i ∈ t, F i) m = ∑ i ∈ t, F i m := by
  classical
  refine Finset.cons_induction_on t ?_ ?_
  · rfl
  · intro a u ha ih
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    rfl

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem orthoBasisAt (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ frame : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x),
      (∀ i, frame i = smoothOrthoFrame (I := I) g x i x) ∧
      (∀ i j, g.inner x (frame i) (frame j) = if i = j then (1 : Real) else 0) := by
  classical
  have hON : ∀ i j, g.inner x
      (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x j x) =
      if i = j then (1 : Real) else 0 :=
    fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  have hli : LinearIndependent Real
      (fun i : Fin (Module.finrank Real E) => smoothOrthoFrame (I := I) g x i x) := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk
    have hzero : g.inner x (smoothOrthoFrame (I := I) g x k x)
        (∑ j ∈ fs, c j • smoothOrthoFrame (I := I) g x j x) = 0 := by
      rw [hsum]; simp
    rw [map_sum] at hzero
    have hpull : ∀ j ∈ fs,
        g.inner x (smoothOrthoFrame (I := I) g x k x)
          (c j • smoothOrthoFrame (I := I) g x j x) =
        c j * (if k = j then (1 : Real) else 0) := by
      intro j _
      rw [(g.inner x (smoothOrthoFrame (I := I) g x k x)).map_smul
        (c j) (smoothOrthoFrame (I := I) g x j x), smul_eq_mul, hON k j]
    rw [Finset.sum_congr rfl hpull] at hzero
    rw [Finset.sum_eq_single_of_mem k hk] at hzero
    · rw [ite_eq_left rfl, mul_one] at hzero
      exact hzero
    · intro j _ hjk
      rw [ite_eq_right (fun h => hjk h.symm), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank Real E)) =
      Module.finrank Real (TangentSpace I x) := by
    change Fintype.card (Fin (Module.finrank Real E)) = Module.finrank Real E
    exact Fintype.card_fin _
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard, ?_, ?_⟩
  · intro i
    change (basisOfLinearIndependentOfCardEqFinrank hli hcard :
      Fin (Module.finrank Real E) → TangentSpace I x) i =
        smoothOrthoFrame (I := I) g x i x
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  · intro i j
    rw [show (basisOfLinearIndependentOfCardEqFinrank hli hcard :
          Fin (Module.finrank Real E) → TangentSpace I x) i =
            smoothOrthoFrame (I := I) g x i x from by
          rw [coe_basisOfLinearIndependentOfCardEqFinrank],
      show (basisOfLinearIndependentOfCardEqFinrank hli hcard :
          Fin (Module.finrank Real E) → TangentSpace I x) j =
            smoothOrthoFrame (I := I) g x j x from by
          rw [coe_basisOfLinearIndependentOfCardEqFinrank]]
    exact hON i j

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem traceFirstTwo_eq_frame_sum (g : SmoothRiemannianMetric I M) {x : M}
    (frame : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x))
    (hON : ∀ i j, g.inner x (frame i) (frame j) = if i = j then (1 : Real) else 0)
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x)
    (slots : Fin s → TangentSpace I x) :
    metricTraceFirstTwo0SAt (I := I) g A slots =
      ∑ i : Fin (Module.finrank Real E), A (Fin.cons (frame i) (Fin.cons (frame i) slots)) := by
  classical
  rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g frame
    (fun a k => if a = k then (1 : Real) else 0)
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g frame hON) A slots]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · change (if i = i then (1 : Real) else 0) *
        A (metricTraceInput (I := I) (frame i) (frame i) slots) = _
    rw [ite_eq_left rfl, one_mul]
    rfl
  · intro j _ hji
    change (if i = j then (1 : Real) else 0) *
        A (metricTraceInput (I := I) (frame i) (frame j) slots) = 0
    rw [ite_eq_right (fun h => hji h.symm), zero_mul]

omit [I.Boundaryless] in
theorem covDivLift_unit (g : SmoothRiemannianMetric I M)
    (V : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1)) (x : M) :
    (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        (covDivergence (I := I) (M := M) g s (ccLift0S (I := I) g V)).toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      covDiv0SField (I := I) g V x := by
  classical
  obtain ⟨frame, hfr, hON⟩ := orthoBasisAt (I := I) g x
  have hraw : (covDivergence (I := I) (M := M) g s (ccLift0S (I := I) g V)).toSection x =
      ∑ i : Fin (Module.finrank Real E),
        (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
          covDivergenceBilinear (I := I) (M := M) g s (ccLift0S (I := I) g V) x
            (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x)) := rfl
  rw [hraw, sum_apply]
  refine DFunLike.ext _ _ fun slots => ?_
  have hterm : ∀ i : Fin (Module.finrank Real E),
      (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        covDivergenceBilinear (I := I) (M := M) g s (ccLift0S (I := I) g V) x
          (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) slots =
      metricNabla0S (I := I) g V x
        (Fin.cons (frame i) (Fin.cons (frame i) slots)) := by
    intro i
    have hsmooth : MDifferentiableAt I (I.prod 𝓘(Real, E))
        (fun z : M => TotalSpace.mk' E (E := fun w : M => TangentSpace I w) z
          (smoothOrthoFrame (I := I) g x i z)) x :=
      (smoothOrthoFrame_smooth (I := I) g x i).contMDiffAt.mdifferentiableAt (by simp)
    rw [codiffPsi_apply (I := I) (M := M) g s (ccLift0S (I := I) g V) x hsmooth hsmooth]
    have hcontract :
        (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
          DifferentialGeometry.Geometry.TensorField.Algebra.contractCovariant 0 s x (smoothOrthoFrame (I := I) g x i x)
            (TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 (s + 1) (leviCivitaConnection (I := I) g)
              (fun z : M => (ccLift0S (I := I) g V).toSection z) x
              (smoothOrthoFrame (I := I) g x i x)))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) slots =
        (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace (s + 1) I x from
          TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 (s + 1) (leviCivitaConnection (I := I) g)
            (fun z : M => (ccLift0S (I := I) g V).toSection z) x
            (smoothOrthoFrame (I := I) g x i x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
          (Fin.cons (smoothOrthoFrame (I := I) g x i x) slots) := rfl
    rw [hcontract, hfr i]
    exact covDerivLift_unit (I := I) g V x (smoothOrthoFrame (I := I) g x i x)
      (Fin.cons (smoothOrthoFrame (I := I) g x i x) slots)
  rw [tensor0SSum_apply (I := I) (M := M) Finset.univ
    (fun i : Fin (Module.finrank Real E) =>
      (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        covDivergenceBilinear (I := I) (M := M) g s (ccLift0S (I := I) g V) x
          (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) slots]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [covDiv0SField, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply]
  exact (traceFirstTwo_eq_frame_sum (I := I) g frame hON
    (metricNabla0S (I := I) g V x) slots).symm

omit [I.Boundaryless] in
theorem covDivLift_eq (g : SmoothRiemannianMetric I M)
    (V : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1)) :
    covDivergence (I := I) (M := M) g s (ccLift0S (I := I) g V) =
      ccLift0S (I := I) g (covDiv0SField (I := I) g V) := by
  refine Spectral.Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  rw [ccLift0S_unitModel]
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
        (covDivergence (I := I) (M := M) g s (ccLift0S (I := I) g V)).toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) =
    Tensor0SSpace.toModel (covDiv0SField (I := I) g V x)
  rw [covDivLift_unit]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem covGradLift_eq (g : SmoothRiemannianMetric I M)
    (T : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    covGrad (I := I) (M := M) g 0 s (ccLift0S (I := I) g T) =
      ccLift0S (I := I) g (metricNabla0S (I := I) g T) := by
  classical
  refine Spectral.Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  rw [ccLift0S_unitModel]
  refine ContinuousMultilinearMap.ext fun v => ?_
  let vt : Fin (s + 1) → TangentSpace I x :=
    fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)
  have hcons : vt = Fin.cons (vt 0) (Matrix.vecTail vt) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro k
      simp [Matrix.vecTail]
  change Tensor0SSpace.eval
      ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace (s + 1) I x from
        (covGrad (I := I) (M := M) g 0 s (ccLift0S (I := I) g T)).toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) vt =
    Tensor0SSpace.eval (metricNabla0S (I := I) g T x) vt
  rw [covGrad_apply_unit_eval (I := I) (M := M) g s
    (ccLift0S (I := I) g T) x vt]
  rw [tensorCovDerivAt_def (I := I) (M := M) g 0 s (ccLift0S (I := I) g T) x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x (vt 0)),
    ContinuousLinearEquiv.symm_apply_apply]
  have hval := covDerivLift_unit (I := I) g T x (vt 0) (Matrix.vecTail vt)
  refine hval.trans ?_
  conv_rhs => rw [hcons]
  rfl

end Identification

section Payoff

variable {s : ℕ}

theorem l2Inner_nabla_eq_neg_div (g : SmoothRiemannianMetric I M)
    (T : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (V : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1)) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
        (ccLift0S (I := I) g (metricNabla0S (I := I) g T)).toFun
        (ccLift0S (I := I) g V).toFun =
      - Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
          (ccLift0S (I := I) g T).toFun
          (ccLift0S (I := I) g (covDiv0SField (I := I) g V)).toFun := by
  rw [← covGradLift_eq (I := I) g T, ← covDivLift_eq (I := I) g V]
  exact tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence (I := I) (M := M) g s
    (ccLift0S (I := I) g T) (ccLift0S (I := I) g V)

theorem l2Inner_nabla_self_eq_neg_lap (g : SmoothRiemannianMetric I M)
    (T : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
        (ccLift0S (I := I) g (metricNabla0S (I := I) g T)).toFun
        (ccLift0S (I := I) g (metricNabla0S (I := I) g T)).toFun =
      - Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
          (ccLift0S (I := I) g T).toFun
          (ccLift0S (I := I) g (roughLap0SField (I := I) g T)).toFun :=
  l2Inner_nabla_eq_neg_div (I := I) g T (metricNabla0S (I := I) g T)

end Payoff

end DifferentialGeometry.Analysis.Elliptic

end

section WeightedDivergenceSource

open _root_.Manifold

open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise tensorInnerPointwise_add_left tensorInnerPointwise_smul_left tensorInnerPointwise_symm)
open DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS (tensorInnerPointwise_eq_inner0S)

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Elliptic

open Bundle Manifold MeasureTheory Set Filter
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS
open scoped Manifold _root_.Topology ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
private theorem covariant_derivative_lift_unit (g : SmoothRiemannianMetric I M)
    {s : ℕ} (T : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    (x : M) (v : TangentSpace I x) (slots : Fin s → TangentSpace I x) :
    (tensorRSCovariantDerivative I M 0 s (leviCivitaConnection (I := I) g)
      (fun y => unitScalarRSLiftCₛ (I := I) T y) x v)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x) slots =
        metricNabla0S (I := I) g T x (Fin.cons v slots) := by
  have hlift := tensor0SCovariantDerivative_eq_tensorRSCovariantDerivative (I := I) g s T x v
  rw [← hlift]
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x v
  subst hX
  have hnabla := nabla0SFun_eq_tensor0SCovariantDerivative (I := I) g s X T x
  rw [← hnabla]
  exact (TensorNabla.Iterated.totalNabla0SFun_apply_section (I := I) s (leviCivitaConnection (I := I) g)
    X T x slots).symm

omit [BoundarylessManifold I M] in
private theorem covariant_derivative_unit_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    (Tc : Cₛ^∞⟮I; TensorRSModel 0 s ℝ E, fun y : M => TensorRSSpace 0 s I y⟯)
    {x : M} (h : ∀ᶠ y in 𝓝 x, Tc y = unitScalarRSLiftCₛ (I := I) T y)
    (v : TangentSpace I x) (slots : Fin s → TangentSpace I x) :
    (tensorRSCovariantDerivative I M 0 s (leviCivitaConnection (I := I) g) Tc x v)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x) slots =
        metricNabla0S (I := I) g T x (Fin.cons v slots) := by
  have hcov := tensorRSCovariantDerivative_congr_of_eventuallyEq (I := I) g 0 s h
    (Tc.contMDiff.mdifferentiableAt (by simp))
    ((unitScalarRSLiftCₛ (I := I) T).contMDiff.mdifferentiableAt (by simp))
  rw [hcov]
  exact covariant_derivative_lift_unit g T x v slots

variable [I.Boundaryless]

omit [BoundarylessManifold I M] [I.Boundaryless] in
private theorem covGrad_unit_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    (Tc : SmoothCcTensor g 0 s)
    {x : M} (h : ∀ᶠ y in 𝓝 x, Tc.toSection y = unitScalarRSLiftCₛ (I := I) T y) :
    (covGrad (I := I) g 0 s Tc).toSection x (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x) =
      metricNabla0S (I := I) g T x := by
  apply tensor0SSpace_ext
  intro slots
  rw [covGrad_toSection_apply]
  change Tensor0SSpace.eval
    ((Reindexing.CovariantSlot.covGradBundleEquiv (I := I) 0 s x
      (tensorRSCovariantDerivative I M 0 s (leviCivitaConnection (I := I) g) Tc.toSection x))
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x)) slots = _
  rw [Reindexing.covGradBundleEquiv_apply_eval]
  have hv := covariant_derivative_unit_of_eventuallyEq g T Tc.toSection h
    (slots 0) (Matrix.vecTail slots)
  change (((tensorRSCovariantDerivative I M 0 s (leviCivitaConnection (I := I) g)
    Tc.toSection x) (slots 0)) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x)) (Matrix.vecTail slots) = _
  rw [hv]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Matrix.vecTail]

variable [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private theorem covDivergence_unit_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (V : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) (s + 1))
    (Vc : SmoothCcTensor g 0 (s + 1))
    {x : M} (h : ∀ᶠ y in 𝓝 x, Vc.toSection y = unitScalarRSLiftCₛ (I := I) V y) :
    (covDivergence (I := I) g s Vc).toSection x (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x) =
      covDiv0SField (I := I) g V x := by
  classical
  apply tensor0SSpace_ext
  intro slots
  rw [covDiv0SField, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_smoothOrthoFrame]
  change ((∑ i : Fin (Module.finrank ℝ E),
    covDivergenceBilinear (I := I) g s Vc x
      (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x))
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x)) slots = _
  rw [sum_apply, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hsmooth := (smoothOrthoFrame_smooth (I := I) g x i).contMDiffAt.mdifferentiableAt (x := x)
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [codiffPsi_apply (I := I) g s Vc x hsmooth hsmooth]
  exact covariant_derivative_unit_of_eventuallyEq g V Vc.toSection h
    (smoothOrthoFrame (I := I) g x i x)
    (Fin.cons (smoothOrthoFrame (I := I) g x i x) slots)

omit [BoundarylessManifold I M] in
private theorem integral_weighted_covDivergence_eq_neg_covGrad
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (χ : C^∞⟮I, M; ℝ⟯) (T : SmoothCcTensor g 0 s) (V : SmoothCcTensor g 0 (s + 1)) :
    (∫ x, χ x * tensorInnerPointwise (I := I) g 0 s x
      ((covDivergence (I := I) g s V).toFun x) (T.toFun x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -(∫ x, χ x * tensorInnerPointwise (I := I) g 0 (s + 1) x
        ((covGrad (I := I) g 0 s T).toFun x) (V.toFun x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      ∫ x, tensorInnerPointwise (I := I) g 0 (s + 1) x
        ((Spectral.Tensor.CovGrad.Bridge.prependCovGradSlot (I := I) g 0 s χ T).toFun x) (V.toFun x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let A := covGrad (I := I) g 0 s (Spectral.Tensor.CovGrad.Product.scalarSmul (I := I) g 0 s χ T)
  let B := Spectral.Tensor.CovGrad.Product.scalarSmul (I := I) g 0 (s + 1) χ (covGrad (I := I) g 0 s T)
  let C := Spectral.Tensor.CovGrad.Bridge.prependCovGradSlot (I := I) g 0 s χ T
  have hA : A = B + C := by
    change A = B + (A - B)
    abel
  have hsplit : ∀ x, tensorInnerPointwise (I := I) g 0 (s + 1) x (A.toFun x) (V.toFun x) =
      χ x * tensorInnerPointwise (I := I) g 0 (s + 1) x
        ((covGrad (I := I) g 0 s T).toFun x) (V.toFun x) +
      tensorInnerPointwise (I := I) g 0 (s + 1) x (C.toFun x) (V.toFun x) := by
    intro x
    rw [hA]
    change tensorInnerPointwise (I := I) g 0 (s + 1) x
      (TensorRSSpace.toModel (B.toSection x + C.toSection x)) _ = _
    rw [TensorRSSpace.toModel_add, tensorInnerPointwise_add_left,
      show TensorRSSpace.toModel (B.toSection x) = B.toFun x from rfl,
      show B = Spectral.Tensor.CovGrad.Product.scalarSmul (I := I) g 0 (s + 1) χ (covGrad (I := I) g 0 s T) from rfl,
      Spectral.Tensor.CovGrad.Product.scalarSmul_toFun_apply, tensorInnerPointwise_smul_left]
    rfl
  have hi := B.integrable_inner_cross V
  have hi' : Integrable (fun x => χ x * tensorInnerPointwise (I := I) g 0 (s + 1) x
      ((covGrad (I := I) g 0 s T).toFun x) (V.toFun x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine hi.congr (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    rw [show B = Spectral.Tensor.CovGrad.Product.scalarSmul (I := I) g 0 (s + 1) χ (covGrad (I := I) g 0 s T) from rfl,
      Spectral.Tensor.CovGrad.Product.scalarSmul_toFun_apply, tensorInnerPointwise_smul_left]
  have hgreen := tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence (I := I) g s
    (Spectral.Tensor.CovGrad.Product.scalarSmul (I := I) g 0 s χ T) V
  change (∫ x, tensorInnerPointwise (I := I) g 0 (s + 1) x (A.toFun x) (V.toFun x)
    ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = _ at hgreen
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
    integral_add hi' (C.integrable_inner_cross V), Integration.L2.Pairing.tensorL2Inner] at hgreen
  have hpull : ∀ x, tensorInnerPointwise (I := I) g 0 s x
      ((Spectral.Tensor.CovGrad.Product.scalarSmul (I := I) g 0 s χ T).toFun x)
      ((covDivergence (I := I) g s V).toFun x) =
      χ x * tensorInnerPointwise (I := I) g 0 s x
        ((covDivergence (I := I) g s V).toFun x) (T.toFun x) := by
    intro x
    rw [Spectral.Tensor.CovGrad.Product.scalarSmul_toFun_apply, tensorInnerPointwise_smul_left,
      tensorInnerPointwise_symm]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpull)] at hgreen
  linarith

omit [BoundarylessManifold I M] in
theorem integral_weighted_covDiv0SField_eq_neg_metricNabla0S_of_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ))
    (T : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    (V : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) (s + 1)) :
    let dχT := fun x => (Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 0 s x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => T y) x)))
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x)
    (∫ x, χ x * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s (covDiv0SField (I := I) g V x) (T x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -(∫ x, χ x * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) (metricNabla0S (I := I) g T x) (V x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      ∫ x, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) (dχT x) (V x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  dsimp only
  obtain ⟨Tc, hTc, hTeq⟩ := (unitScalarRSLiftCₛ (I := I) T).exists_compactly_supported_eq_nhdsSet hχ
  obtain ⟨Vc, hVc, hVeq⟩ := (unitScalarRSLiftCₛ (I := I) V).exists_compactly_supported_eq_nhdsSet hχ
  have hsupport {k : ℕ} (S : Cₛ^∞⟮I; TensorRSModel 0 k ℝ E,
      (fun x : M => TensorRSSpace 0 k I x)⟯)
      (hS : IsCompact (closure {x : M | S x ≠ 0})) :
      HasCompactSupport (fun x => TensorRSSpace.toModel (S x)) := by
    apply HasCompactSupport.of_support_subset_isCompact hS
    intro x hx
    apply subset_closure
    intro hzero
    exact hx (by simp [hzero, TensorRSSpace.toModel_zero])
  let T₀ : SmoothCcTensor g 0 s := ⟨Tc, hsupport Tc hTc⟩
  let V₀ : SmoothCcTensor g 0 (s + 1) := ⟨Vc, hsupport Vc hVc⟩
  have hdiv : ∀ x, χ x * tensorInnerPointwise (I := I) g 0 s x
      ((covDivergence (I := I) g s V₀).toFun x) (T₀.toFun x) =
      χ x * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s (covDiv0SField (I := I) g V x) (T x) := by
    intro x
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hT : ∀ᶠ y in 𝓝 x, Tc y = unitScalarRSLiftCₛ (I := I) T y :=
        (nhds_le_nhdsSet hx) hTeq
      have hV : ∀ᶠ y in 𝓝 x, Vc y = unitScalarRSLiftCₛ (I := I) V y :=
        (nhds_le_nhdsSet hx) hVeq
      rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
        tensorInnerPointwise_eq_inner0S, covDivergence_unit_of_eventuallyEq g V V₀ hV]
      rw [show T₀.toSection x = unitScalarRSLiftCₛ (I := I) T x from hT.self_of_nhds,
        unitScalarRSLiftCₛ_apply, unitScalarRSLiftSection_apply_unit]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hgrad : ∀ x, χ x * tensorInnerPointwise (I := I) g 0 (s + 1) x
      ((covGrad (I := I) g 0 s T₀).toFun x) (V₀.toFun x) =
      χ x * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) (metricNabla0S (I := I) g T x) (V x) := by
    intro x
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hT : ∀ᶠ y in 𝓝 x, Tc y = unitScalarRSLiftCₛ (I := I) T y :=
        (nhds_le_nhdsSet hx) hTeq
      have hV : ∀ᶠ y in 𝓝 x, Vc y = unitScalarRSLiftCₛ (I := I) V y :=
        (nhds_le_nhdsSet hx) hVeq
      rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
        tensorInnerPointwise_eq_inner0S, covGrad_unit_of_eventuallyEq g T T₀ hT]
      rw [show V₀.toSection x = unitScalarRSLiftCₛ (I := I) V x from hV.self_of_nhds,
        unitScalarRSLiftCₛ_apply, unitScalarRSLiftSection_apply_unit]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hcross : ∀ x, tensorInnerPointwise (I := I) g 0 (s + 1) x
      ((Spectral.Tensor.CovGrad.Bridge.prependCovGradSlot (I := I) g 0 s χ T₀).toFun x) (V₀.toFun x) =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1)
        ((Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 0 s x
          ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
            (unitScalarRSLiftSection (I := I) (M := M) (fun y => T y) x)))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x)) (V x) := by
    intro x
    rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
      tensorInnerPointwise_eq_inner0S, Spectral.Tensor.CovGrad.Bridge.prependCovGradSlot_toSection_apply]
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hT : ∀ᶠ y in 𝓝 x, Tc y = unitScalarRSLiftCₛ (I := I) T y :=
        (nhds_le_nhdsSet hx) hTeq
      have hV : ∀ᶠ y in 𝓝 x, Vc y = unitScalarRSLiftCₛ (I := I) V y :=
        (nhds_le_nhdsSet hx) hVeq
      rw [show T₀.toSection x = unitScalarRSLiftCₛ (I := I) T x from hT.self_of_nhds,
        show V₀.toSection x = unitScalarRSLiftCₛ (I := I) V x from hV.self_of_nhds,
        unitScalarRSLiftCₛ_apply, unitScalarRSLiftCₛ_apply,
        unitScalarRSLiftSection_apply_unit]
    · have hzero : mvfderiv (I := I) (χ : M → ℝ) x = 0 := by
        have hev : (χ : M → ℝ) =ᶠ[𝓝 x] (fun _ => 0) :=
          notMem_tsupport_iff_eventuallyEq.mp hx
        have hmfd_zero : mfderiv I 𝓘(ℝ, ℝ) (χ : M → ℝ) x = 0 := by
          rw [hev.mfderiv_eq, mfderiv_const]
          rfl
        simp [mvfderiv, hmfd_zero]
      have hz (W : Tensor0SSpace (s + 1) I x) : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) 0 W = 0 := by
        have hh := _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_left (I := I) g x (s + 1)
          (0 : ℝ) (0 : Tensor0SSpace (s + 1) I x) W
        simpa only [zero_smul, zero_mul] using hh
      simp only [hzero, ContinuousLinearMap.zero_smulRight, map_zero,
        TensorRSSpace.zero_apply, hz]
  have hgreen := integral_weighted_covDivergence_eq_neg_covGrad g s χ T₀ V₀
  rw [integral_congr_ae (Filter.Eventually.of_forall hdiv),
    integral_congr_ae (Filter.Eventually.of_forall hgrad),
    integral_congr_ae (Filter.Eventually.of_forall hcross)] at hgreen
  exact hgreen

omit [BoundarylessManifold I M] in
theorem integral_sq_weighted_covDiv0SField_eq_neg_metricNabla0S_of_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ))
    (T : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    (V : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) (s + 1)) :
    let dχT := fun x => (Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 0 s x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => T y) x)))
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x)
    (∫ x, χ x ^ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s (covDiv0SField (I := I) g V x) (T x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -(∫ x, χ x ^ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) (metricNabla0S (I := I) g T x) (V x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      2 * ∫ x, χ x * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) (dχT x) (V x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  dsimp only
  have hder (x : M) : mvfderiv (I := I) ((χ * χ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x =
      (2 * χ x) • mvfderiv (I := I) (χ : M → ℝ) x := by
    ext v
    change mvfderiv (I := I) (fun y => χ y * χ y) x v = _
    rw [DifferentialGeometry.mvfderiv_mul_at v
      (χ.contMDiff.mdifferentiableAt (by simp)) (χ.contMDiff.mdifferentiableAt (by simp)),
      smul_apply]
    change χ x * _ + χ x * _ = (2 * χ x) * _
    ring
  have hcross (x : M) :
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1)
        ((Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 0 s x
          ((mvfderiv (I := I) ((χ * χ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x).smulRight
            (unitScalarRSLiftSection (I := I) (M := M) (fun y => T y) x)))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x)) (V x) =
        2 * (χ x * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1)
          ((Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 0 s x
            ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
              (unitScalarRSLiftSection (I := I) (M := M) (fun y => T y) x)))
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x)) (V x)) := by
    rw [hder]
    have hs : ((2 * χ x) • mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => T y) x) =
        (2 * χ x) • (mvfderiv (I := I) (χ : M → ℝ) x).smulRight
          (unitScalarRSLiftSection (I := I) (M := M) (fun y => T y) x) := by
      ext v
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
        smul_smul, smul_eq_mul]
    rw [hs, map_smul, _root_.smul_apply, _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_left]
    ring
  have hgreen := integral_weighted_covDiv0SField_eq_neg_metricNabla0S_of_hasCompactSupport
    g s (χ * χ) hχ.mul_right T V
  dsimp only at hgreen
  rw [integral_congr_ae (Filter.Eventually.of_forall hcross), integral_const_mul] at hgreen
  simpa only [pow_two, ContMDiffMap.coe_mul, Pi.mul_apply] using hgreen

end DifferentialGeometry.Analysis.Elliptic
end

end WeightedDivergenceSource

section WeightedFluxSource

open _root_.Manifold

open DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS (tensorInnerPointwise_eq_inner0S)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_smul_left)

noncomputable section

namespace DifferentialGeometry.Analysis.Elliptic

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Operator (metricNabla0S covDiv0SField)
open scoped Manifold _root_.Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]

theorem integral_sq_weighted_covDiv0SField_le_of_hasCompactSupport
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ))
    (S : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    (U : Coordinates.Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) (s + 1))
    {d : M → ℝ} (hd : Continuous d) {C_U ε : ℝ} (hε : 0 < ε)
    (hU : ∀ x ∈ tsupport (χ : M → ℝ), DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (U x) ≤ C_U * d x) :
    let A := metricNabla0S (I := I) g S
    let B := fun x => (Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 0 s x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    2 * (∫ x, χ x ^ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
      (covDiv0SField (I := I) g U x) (S x) ∂μ) ≤
      ε * (∫ x, χ x ^ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (A x) ∂μ) +
      (ε⁻¹ + 2) * C_U * (∫ x, χ x ^ 2 * d x ∂μ) +
      2 * (∫ x, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (B x) ∂μ) := by
  classical
  dsimp only
  let A := metricNabla0S (I := I) g S
  let B := fun x => (Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 0 s x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => S y) x)))
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable (fun x => χ x ^ 2 * f x) μ := by
    apply DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      ((χ.contMDiff.continuous.pow 2).mul hf)
    apply HasCompactSupport.mono hχ
    intro x hx hzero
    apply hx
    simp [hzero]
  have hAA := hi (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_cont (I := I) g A)
  have hAUcont : Continuous (fun x => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) (A x) (U x)) := by
    have heq : (fun x => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) (A x) (U x)) =
        fun x => (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) ((A + U) x) -
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (A x) -
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (U x)) * (1 / 2 : ℝ) := by
      funext x
      change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) (A x) (U x) =
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (A x + U x) - _ - _) * _
      rw [_root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_add]
      ring
    rw [heq]
    exact (((DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_cont (I := I) g (A + U)).sub
      (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_cont (I := I) g A)).sub (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_cont (I := I) g U)).mul continuous_const
  have hAU := hi hAUcont
  have hdens := hi hd
  obtain ⟨Sc, hSc, hSeq⟩ := (unitScalarRSLiftCₛ (I := I) S).exists_compactly_supported_eq_nhdsSet hχ
  obtain ⟨Uc, hUc, hUeq⟩ := (unitScalarRSLiftCₛ (I := I) U).exists_compactly_supported_eq_nhdsSet hχ
  have hsupport {k : ℕ} (F : Cₛ^∞⟮I; TensorRSModel 0 k ℝ E,
      fun x : M => TensorRSSpace 0 k I x⟯)
      (hF : IsCompact (closure {x : M | F x ≠ 0})) :
      HasCompactSupport (fun x => TensorRSSpace.toModel (F x)) := by
    apply HasCompactSupport.of_support_subset_isCompact hF
    intro x hx
    apply subset_closure
    intro hzero
    exact hx (by simp [hzero, TensorRSSpace.toModel_zero])
  let S₀ : SmoothCcTensor g 0 s := ⟨Sc, hsupport Sc hSc⟩
  let U₀ : SmoothCcTensor g 0 (s + 1) := ⟨Uc, hsupport Uc hUc⟩
  let B₀ := Spectral.Tensor.CovGrad.Bridge.prependCovGradSlot (I := I) g 0 s χ S₀
  have hB (x : M) : B₀.toSection x (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x) = B x := by
    rw [show B₀ = Spectral.Tensor.CovGrad.Bridge.prependCovGradSlot (I := I) g 0 s χ S₀ from rfl,
      Spectral.Tensor.CovGrad.Bridge.prependCovGradSlot_toSection_apply]
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hS : ∀ᶠ y in 𝓝 x, Sc y = unitScalarRSLiftCₛ (I := I) S y :=
        (nhds_le_nhdsSet hx) hSeq
      rw [show S₀.toSection x = unitScalarRSLiftCₛ (I := I) S x from hS.self_of_nhds]
      rfl
    · have hzero : mvfderiv (I := I) (χ : M → ℝ) x = 0 := by
        have hev : (χ : M → ℝ) =ᶠ[𝓝 x] (fun _ => 0) :=
          notMem_tsupport_iff_eventuallyEq.mp hx
        have hmfd_zero : mfderiv I 𝓘(ℝ, ℝ) (χ : M → ℝ) x = 0 := by
          rw [hev.mfderiv_eq, mfderiv_const]
          rfl
        simp [mvfderiv, hmfd_zero]
      simp only [B, hzero, ContinuousLinearMap.zero_smulRight, map_zero]
  have hBB : Integrable (fun x => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (B x)) μ := by
    refine (B₀.integrable_inner_cross B₀).congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [SmoothCcTensor.toFun_apply, tensorInnerPointwise_eq_inner0S, hB, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner]
  have hBU : Integrable (fun x => χ x * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) (B x) (U x)) μ := by
    have hp := (Spectral.Tensor.CovGrad.Product.scalarSmul (I := I) g 0 (s + 1) χ B₀).integrable_inner_cross U₀
    refine hp.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Spectral.Tensor.CovGrad.Product.scalarSmul_toFun_apply, tensorInnerPointwise_smul_left]
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hU : ∀ᶠ y in 𝓝 x, Uc y = unitScalarRSLiftCₛ (I := I) U y :=
        (nhds_le_nhdsSet hx) hUeq
      rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply, tensorInnerPointwise_eq_inner0S, hB,
        show U₀.toSection x = unitScalarRSLiftCₛ (I := I) U x from hU.self_of_nhds,
        unitScalarRSLiftCₛ_apply, unitScalarRSLiftSection_apply_unit]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hpoint (x : M) :
      -(2 * (χ x ^ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) (A x) (U x))) -
        4 * (χ x * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) (B x) (U x)) ≤
      ε * (χ x ^ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (A x)) +
        ((ε⁻¹ + 2) * C_U) * (χ x ^ 2 * d x) +
        2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (B x) := by
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · have hyoung (D F : Tensor0SSpace (s + 1) I x) {c : ℝ} (hc : 0 < c) :
          -(2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) D F) ≤
            c * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) D +
              c⁻¹ * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) F := by
        have hp := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (I := I) g x (s + 1) (c • D + F)
        rw [_root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_add, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner,
          _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_left,
          _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_right, ← DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner,
          _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_left] at hp
        have hdiv := div_nonneg hp hc.le
        have heq (a b r : ℝ) : (c * (c * a) + 2 * (c * b) + r) / c =
            c * a + c⁻¹ * r + 2 * b := by
          field_simp
          ring
        rw [heq] at hdiv
        linarith
      have hsmul (c : ℝ) (D : Tensor0SSpace (s + 1) I x) :
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (c • D) =
            c ^ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) D := by
        rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner, _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_left,
          _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_right, ← DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner]
        ring
      have hmain := hyoung (χ x • A x) (χ x • U x) hε
      rw [_root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_left,
        _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_right, hsmul, hsmul] at hmain
      have hboundary := hyoung (B x) (χ x • U x) (c := 1) (by norm_num)
      rw [_root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_right, hsmul] at hboundary
      norm_num only [inv_one, one_mul] at hboundary
      have hbound := mul_le_mul_of_nonneg_left (hU x hx)
        (show 0 ≤ (ε⁻¹ + 2) * χ x ^ 2 by positivity)
      nlinarith only [hmain, hboundary, hbound]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0),
        zero_mul, mul_zero, neg_zero, sub_zero, zero_add]
      exact mul_nonneg (by norm_num) (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (I := I) g x (s + 1) (B x))
  have hmono := integral_mono (((hAU.const_mul 2).neg).sub (hBU.const_mul 4))
    (((hAA.const_mul ε).add (hdens.const_mul ((ε⁻¹ + 2) * C_U))).add (hBB.const_mul 2)) hpoint
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hmono
  have hleft := integral_sub ((hAU.const_mul 2).neg) (hBU.const_mul 4)
  have hright := integral_add
    ((hAA.const_mul ε).add (hdens.const_mul ((ε⁻¹ + 2) * C_U))) (hBB.const_mul 2)
  have hright' := integral_add (hAA.const_mul ε) (hdens.const_mul ((ε⁻¹ + 2) * C_U))
  simp only [Pi.neg_apply, Pi.add_apply] at hleft hright hright'
  rw [hleft, hright, hright', integral_neg, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have hgreen := integral_sq_weighted_covDiv0SField_eq_neg_metricNabla0S_of_hasCompactSupport
    (I := I) g s χ hχ S U
  change (∫ x, χ x ^ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
      (covDiv0SField (I := I) g U x) (S x) ∂μ) =
    -(∫ x, χ x ^ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) (A x) (U x) ∂μ) -
      2 * (∫ x, χ x * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x (s + 1) (B x) (U x) ∂μ) at hgreen
  change 2 * (∫ x, χ x ^ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x s
      (covDiv0SField (I := I) g U x) (S x) ∂μ) ≤
    ε * (∫ x, χ x ^ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (A x) ∂μ) +
      (ε⁻¹ + 2) * C_U * (∫ x, χ x ^ 2 * d x ∂μ) +
      2 * (∫ x, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (s + 1) (B x) ∂μ)
  linarith

end DifferentialGeometry.Analysis.Elliptic
end

end WeightedFluxSource
