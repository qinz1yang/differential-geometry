import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.Evolution
import DifferentialGeometry.Geometry.Metric.SolutionBasic

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem scalarSmoothOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) :
    ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) (S.scalar t) := by
  change ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
    (fun x => metricScalarAt (I := I) (M := M) (S.family.metric t) x)
  exact metricScalar_smooth (I := I) (M := M) (S.family.metric t)

omit [SigmaCompactSpace M] in
theorem scalarContOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    ContinuousOn (fun q : Real × M => S.scalar q.1 q.2)
      (D.carrier ×ˢ (Set.univ : Set M)) := by
  exact hS.scalarCont

omit [SigmaCompactSpace M] in
theorem scalarTimeOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {K : Set Real} {t : Real} (ht : t ∈ K) (hK : K ⊆ D.carrier)
    (x : M) :
    DifferentiableWithinAt Real (fun s : Real => S.scalar s x) K t := by
  exact hS.scalarTime ht hK x

omit [SigmaCompactSpace M] in
theorem scalarRegularityOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    CanonicalScalarRegularOn (I := I) (M := M) S := by
  classical
  refine
    { scalar_continuousOn := ?_
      scalar_time_within := ?_
      scalar_space := ?_
      scalar_grad := ?_
      scalar_mul_grad := ?_
      scalar_sq_space := ?_
      scalar_sq_grad := ?_
      scalar_sq_div_space := ?_
      scalar_sq_div_grad := ?_
      scalar_grad_sub_const := ?_
      scalar_grad_const_mul_sub_const := ?_ }
  · exact scalarContOfSolution (I := I) S hS
  · intro K t ht hK x
    exact scalarTimeOfSolution (I := I) S hS ht hK x
  · intro t ht x
    exact ((scalarSmoothOfSolution (I := I) S t).contMDiffAt).mdifferentiableAt
      (by simp)
  · intro t ht x
    exact DifferentialGeometry.Geometry.Operator.gradientFun_mdiffAt (I := I) (S.family.metric t)
      (scalarSmoothOfSolution (I := I) S t) x
  · intro t ht x
    have hsmooth := scalarSmoothOfSolution (I := I) S t
    have hspace : ∀ y : M,
        MDifferentiableAt I 𝓘(Real, Real) (S.scalar t) y := by
      intro y
      exact hsmooth.contMDiffAt.mdifferentiableAt (by simp)
    have hgrad : ∀ y : M,
        MDiffAt (T% fun z : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.family.metric t)
            (S.scalar t) z) y := by
      intro y
      exact DifferentialGeometry.Geometry.Operator.gradientFun_mdiffAt (I := I)
        (S.family.metric t) hsmooth y
    exact DifferentialGeometry.Geometry.Operator.scalar_mul_grad_mdiffAt (I := I)
      (S.family.metric t)
      hspace hgrad
  · intro t ht x
    have hsmooth := scalarSmoothOfSolution (I := I) S t
    have hsq : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => S.scalar t y ^ 2) := by
      have hmul : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun y : M => S.scalar t y * S.scalar t y) :=
        hsmooth.mul hsmooth
      simpa [pow_two] using hmul
    exact hsq.contMDiffAt.mdifferentiableAt (by simp)
  · intro t ht x
    have hsmooth := scalarSmoothOfSolution (I := I) S t
    have hsq : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => S.scalar t y ^ 2) := by
      have hmul : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun y : M => S.scalar t y * S.scalar t y) :=
        hsmooth.mul hsmooth
      simpa [pow_two] using hmul
    exact DifferentialGeometry.Geometry.Operator.gradientFun_mdiffAt (I := I) (S.family.metric t)
      hsq x
  · intro t ht x
    have hsmooth := scalarSmoothOfSolution (I := I) S t
    have hsq : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => S.scalar t y ^ 2) := by
      have hmul : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun y : M => S.scalar t y * S.scalar t y) :=
        hsmooth.mul hsmooth
      simpa [pow_two] using hmul
    have hsqDiv : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => S.scalar t y ^ 2 / 3) := by
      have hconst : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun _ : M => (3 : Real)⁻¹) := contMDiff_const
      exact (hsq.mul hconst).congr (fun _ => by simp [div_eq_mul_inv])
    exact hsqDiv.contMDiffAt.mdifferentiableAt (by simp)
  · intro t ht x
    have hsmooth := scalarSmoothOfSolution (I := I) S t
    have hsq : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => S.scalar t y ^ 2) := by
      have hmul : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun y : M => S.scalar t y * S.scalar t y) :=
        hsmooth.mul hsmooth
      simpa [pow_two] using hmul
    have hsqDiv : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => S.scalar t y ^ 2 / 3) := by
      have hconst : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun _ : M => (3 : Real)⁻¹) := contMDiff_const
      exact (hsq.mul hconst).congr (fun _ => by simp [div_eq_mul_inv])
    exact DifferentialGeometry.Geometry.Operator.gradientFun_mdiffAt (I := I) (S.family.metric t)
      hsqDiv x
  · intro t ht c x
    have hsmooth := scalarSmoothOfSolution (I := I) S t
    have hshift : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun z : M => S.scalar t z - c) :=
      hsmooth.sub contMDiff_const
    exact DifferentialGeometry.Geometry.Operator.gradientFun_mdiffAt (I := I) (S.family.metric t)
      hshift x
  · intro t ht a c x
    have hsmooth := scalarSmoothOfSolution (I := I) S t
    have hshift : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun z : M => S.scalar t z - c) :=
      hsmooth.sub contMDiff_const
    have hscaled : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun z : M => a * (S.scalar t z - c)) :=
      contMDiff_const.mul hshift
    exact DifferentialGeometry.Geometry.Operator.gradientFun_mdiffAt (I := I) (S.family.metric t)
      hscaled x

omit [SigmaCompactSpace M] in
theorem scalarContinuousOnOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    ScalarContinuousOn (I := I) (M := M) S := by
  exact CanonicalScalarRegularOn.toScalarContinuousOn (I := I) (M := M)
    (scalarRegularityOfSolution (I := I) S hS)

omit [SigmaCompactSpace M] in
theorem ricciRegularityOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    CanonicalRicciRegularOn (I := I) (M := M) S := by
  exact
    { ricci_cont := hS.ricciCont
      riemann_tensor_family_continuousOnSet := hS.rm04Cont
      ricci_norm_space := hS.ricciNormSpace
      ricci_norm_grad := hS.ricciNormGrad }

omit [T2Space M] [SigmaCompactSpace M] in
theorem invSymmOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x0 : M) :
    ∀ t i j,
      coordInv (I := I) S x0 t x0 i j =
        coordInv (I := I) S x0 t x0 j i := by
  intro t i j
  simpa [coordInv] using
    DifferentialGeometry.Tensor.Coordinates.gInvChart_symm (I := I) (S.family.metric t) x0
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_mem (I := I) x0) i j

omit [SigmaCompactSpace M] in
theorem ricciSymmOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x0 : M) :
    ∀ t i j,
      ricciCompInFrame (I := I) S
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) t x0 i j =
        ricciCompInFrame (I := I) S
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) t x0 j i := by
  intro t i j
  have hinv := coordInvReal (I := I) S x0 t
  have hsym :=
    DifferentialGeometry.Geometry.Curvature.metricRicciSymm (I := I) (M := M) (S.family.metric t)
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x0)
      (fun a b => coordInv (I := I) S x0 t x0 a b) hinv i j
  simpa [ricciCompInFrame, SolutionOn.ricciAt, SolutionFamily.ricciAt] using hsym

omit [SigmaCompactSpace M] in
theorem rough_laplacian_ricci_component_of_coordinate_realization
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) (x : M)
    (nabla2A :
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 4)
    (hnab2 : ∀ a b i j,
      nabla2A x
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x a x)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x b x)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x)) =
        coordNab2Ric (I := I) S x t x a b i j)
    (i j : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    DifferentialGeometry.Geometry.Operator.roughLap0STensor (I := I) (S.family.metric t)
      (nabla2A x)
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x)) =
      coordRoughRic (I := I) S x (coordNab2Ric (I := I) S x) t x i j := by
  classical
  let basis := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E →
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E → Real :=
    fun a b => coordInv (I := I) S x t x a b
  have htrace :=
    DifferentialGeometry.Geometry.Operator.metricTraceFirstTwo0SAt_eq_sum_basis
      (I := I) (S.family.metric t) basis gInv
      (coordInvReal (I := I) S x t) (nabla2A x)
      (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x))
  calc
    DifferentialGeometry.Geometry.Operator.roughLap0STensor (I := I) (S.family.metric t)
      (nabla2A x)
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x)) =
        DifferentialGeometry.Geometry.Operator.metricTraceFirstTwo0SAt (I := I)
          (S.family.metric t)
          (nabla2A x)
          (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x)) := by
          rw [DifferentialGeometry.Geometry.Operator.roughLap0STensor_apply]
    _ =
        DifferentialGeometry.Geometry.Operator.metricTrace0S2InBasis (I := I) basis gInv
          (nabla2A x)
          (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x)) := htrace
    _ = coordRoughRic (I := I) S x (coordNab2Ric (I := I) S x) t x i j := by
          unfold DifferentialGeometry.Geometry.Operator.metricTrace0S2InBasis coordRoughRic basis
            gInv
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          have hinput :
              DifferentialGeometry.Geometry.Operator.metricTraceInput (I := I)
                  ((DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x) a)
                  ((DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x) b)
                  (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x)) =
                DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
                  (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x a x)
                  (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x b x)
                  (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
                  (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x) := by
            rw [DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply,
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply]
            funext q
            fin_cases q <;> rfl
          rw [hinput, hnab2 a b i j]

omit [SigmaCompactSpace M] in
theorem ricciLapOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    ∀ t x,
      ricciNormLap (I := I) S t x =
        2 *
            roughLapRicciInnerInFrame
              (I := I) S (coordRoughRic (I := I) S x (coordNab2Ric (I := I) S x))
              (coordInv (I := I) S x)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x) t x +
          2 * ricciGradSq (I := I) S t x := by
  classical
  intro t x
  let Idx := DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E
  let G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real :=
    flowG (I := I) S
  let basis : (x : M) -> Module.Basis Idx Real (TangentSpace I x) :=
    fun x => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x
  let frame : Idx -> (x : M) -> TangentSpace I x :=
    fun i x => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x
  let gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx :=
    fun t x i j => coordInv (I := I) S x t x i j
  have hcov : ∀ t : Real,
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (S.base.connection t) (∞ : WithTop ℕ∞) := by
    intro t
    simpa [SolutionFamily.connection, metricCov] using
      metricCov_smooth (I := I) (M := M) (S.base.metric t)
  let derivs : (t : Real) ->
      CanonicalSpatialDerivs0S (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) (S.base.connection t) (S.ricci t) :=
    fun t =>
      CanonicalSpatialDerivs0S.ofSmoothConnection
        (E := E) (H := H) (I := I) (M := M)
        (S.base.connection t) (hcov t) (S.ricci t)
  let A : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
    fun t => S.ricci t
  let nablaA : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 3 :=
    fun t => (derivs t).nablaA
  let nabla2A : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 4 :=
    fun t => (derivs t).nabla2A
  let roughA : Real -> (x : M) -> DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) x :=
    fun t x => DifferentialGeometry.Geometry.Operator.roughLap0STensor (I := I) (S.base.metric t)
                 (nabla2A t x)
  let f : Real -> M -> Real :=
    fun t y => DifferentialGeometry.Geometry.Curvature.tensorNormSqAt (I := I) (S.base.metric t) y
                 (A t y)
  have hf : ∀ t : Real,
      ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) (f t) := by
    intro t
    simpa [f, A] using
      DifferentialGeometry.Geometry.Curvature.smooth (I := I) (M := M) (S.base.metric t)
        (S.ricci t)
  let du : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 1 :=
    fun t => DifferentialGeometry.Geometry.Operator.duSec (I := I) (f t) (hf t)
  let normSecond : Real -> (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y :=
    fun t y => DifferentialGeometry.Geometry.Operator.hessianSec (I := I) (S.base.connection t)
                 (hcov t)
      (f t) (hf t) y
  let X : (x : M) -> Idx ->
      ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    fun x i =>
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (basis x i)).choose
  have hframe : ∀ x i, basis x i = frame i x := by
    intro x i
    exact DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply (I := I) x i
  have hinv : ∀ t x,
      Tensor0SBundle.MetricInverseInBasis (I := I) (M := M) (G.metric t) x
        (basis x) (gInv t x) := by
    intro t x
    simpa [G, basis, gInv, flowG] using coordInvReal (I := I) S x t
  have hfields : ∀ x, DifferentialGeometry.Geometry.Operator.SmoothBasisFieldsAt (I := I)
    (basis x) (X x) := by
    intro x i
    dsimp [X]
    exact
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (basis x i)).choose_spec
  have hlapTrace : ∀ t x,
      ricciNormLap (I := I) S t x =
        DifferentialGeometry.Geometry.Operator.metricTrace0S2InBasis (I := I) (basis x) (gInv t x)
          (normSecond t x) Fin.elim0 := by
    intro t x
    have hlap :=
      DifferentialGeometry.Geometry.Operator.scalarLap_smooth (I := I) (x := x)
        (S.base.connection t) (hcov t)
        (S.base.metric t) (G.metricCompatible t) (f t) (hf t)
    have hbasis :=
      DifferentialGeometry.Geometry.Operator.ScalarLaplacianRealizesTraceAt.toInBasis
        (I := I) (S.base.connection t) (S.base.metric t) (basis x)
        (gInv t x) (hinv t x) (f t) (normSecond t x) hlap
    have hfricci : f t = ricciNorm (I := I) S t := by
      funext y
      rfl
    unfold DifferentialGeometry.Geometry.Operator.ScalarLaplacianRealizesTraceAtInBasis at hbasis
    rw [ricciNormLap, DifferentialGeometry.Geometry.Curvature.laplacianAt, ← hfricci]
    simpa only [flowG, G, normSecond] using hbasis
  have hA : ∀ t,
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) 2 (G.connection t) (A t) (nablaA t) := by
    intro t
    simpa [G, flowG, A, nablaA, derivs] using (derivs t).first
  have h2 : ∀ t,
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) 3 (G.connection t) (nablaA t) (nabla2A t) := by
    intro t
    simpa [G, flowG, nablaA, nabla2A, derivs] using (derivs t).second
  have hdu : ∀ t,
      DifferentialGeometry.Geometry.Operator.DuFieldRealizes (I := I) (f t) (du t) := by
    intro t
    simpa [du] using DifferentialGeometry.Geometry.Operator.duSec_realizes (I := I) (f t) (hf t)
  have hHess : ∀ t x,
      DifferentialGeometry.Geometry.Operator.HessianRealizesNablaDuAt (I := I) (G.connection t)
        (du t)
        (normSecond t) x := by
    intro t x
    simpa [G, flowG, du, normSecond] using
      DifferentialGeometry.Geometry.Operator.hessianSec_realizesAt (I := I) (S.base.connection t)
        (hcov t)
        (f t) (hf t) x
  have hrough : ∀ t x,
      DifferentialGeometry.Geometry.Operator.RoughLap0SRealizesMetricTraceInBasis (I := I)
        (basis x) (gInv t x) (s := 2) (roughA t x) (nabla2A t x) := by
    intro t x tail
    exact
      DifferentialGeometry.Geometry.Operator.rough_lap_0s_apply_basis (I := I) (S.base.metric t)
        (basis x) (gInv t x) (nabla2A t x) (roughA t x)
        (DifferentialGeometry.Geometry.Operator.roughLap0STensor_realizes (I := I)
          (S.base.metric t)
          (nabla2A t x))
        (by simpa [G, flowG] using hinv t x) tail
  have hAComp : ∀ t x i j,
      A t x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame i x) (frame j x)) =
        ricciTwoTensorField (I := I) S t x (frame i x) (frame j x) := by
    intro t x i j
    simp [A, ricciTwoTensorField]
  have hnablaComp : ∀ t x a i j,
      nablaA t x (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a x) (frame i x)
        (frame j x)) =
        nablaRicComp (I := I) S frame t x a i j := by
    intro t x a i j
    simp [nablaA, derivs, nablaRicComp, frame,
      CanonicalSpatialDerivs0S.ofSmoothConnection]
  let roughLapRic : Real -> M -> Idx -> Idx -> Real :=
    fun t x => coordRoughRic (I := I) S x (coordNab2Ric (I := I) S x) t x
  have hroughComp : ∀ t x i j,
      roughA t x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame i x) (frame j x)) =
        roughLapRic t x i j := by
    intro t x i j
    have hnablaFixed : ∀ y a b c,
        nablaA t y
            (DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x a y)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x b y)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x c y)) =
          nablaRicComp (I := I) S
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x) t y a b c := by
      intro y a b c
      simp [nablaA, derivs, nablaRicComp,
        CanonicalSpatialDerivs0S.ofSmoothConnection]
    have hnab2 :=
      coordNab2Can
        (I := I) S t x (nablaA t) (nabla2A t)
        (by simpa [G, flowG] using h2 t)
        hnablaFixed
    simpa [roughA, roughLapRic, frame] using
      rough_laplacian_ricci_component_of_coordinate_realization
        (I := I) S t x (nabla2A t) hnab2 i j
  have h_lap :
      DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
        (I := I) (M := M) (Time := Real) (ricciNormLap (I := I) S)
        roughLapRic (ricciTwoTensorField (I := I) S) gInv frame
        (nablaRicComp (I := I) S frame) := by
    exact
      DifferentialGeometry.Geometry.Curvature.ricci_lap_mc (I := I) (M := M) (Time := Real) G
        (ricciNormLap (I := I) S) roughLapRic (ricciTwoTensorField (I := I) S)
        gInv frame (nablaRicComp (I := I) S frame) basis X A roughA
        nablaA nabla2A du normSecond hframe hinv hfields hlapTrace hA h2 hdu
        hHess hrough hAComp hroughComp hnablaComp
  have hcomp :=
    ricciNormLaplacianComponentsOn_of_normSq_laplacian_expansion
      (I := I) S gInv frame roughLapRic (ricciNormLap (I := I) S)
      (nablaRicComp (I := I) S frame) h_lap
  have hnabla :=
    nabla_ricci_norm_sq_in_frame_eq_gradient_norm_sq
      (I := I) S gInv frame (basis x) (hinv t x)
      (hframe x)
  have hval := hcomp t x
  rw [hnabla] at hval
  simpa [roughLapRic, gInv, frame] using hval

omit [SigmaCompactSpace M] in
theorem smoothOfSolution
    [I.Boundaryless]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    IsSmoothSolutionOn (I := I) (M := M) S := by
  exact
    { isSolution := hS
      scalarContinuousOn := scalarContinuousOnOfSolution (I := I) S hS
      scalarRegular := scalarRegularityOfSolution (I := I) S hS
      ricciRegular := ricciRegularityOfSolution (I := I) S hS
      scalarEvolution := scalarEvolution_of_isSolution (I := I) S hS
      invEvolution := coordInvEvolution (I := I) S hS
      ricciEvolution := coordRicciEvolution (I := I) S hS
      invSymm := invSymmOfSolution (I := I) S
      ricciSymm := ricciSymmOfSolution (I := I) S
      ricciLap := ricciLapOfSolution (I := I) S }

end DifferentialGeometry.RicciFlow
