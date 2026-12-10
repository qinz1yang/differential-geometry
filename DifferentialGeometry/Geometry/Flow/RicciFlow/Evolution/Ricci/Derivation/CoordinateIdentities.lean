module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Metric.Family.CurvatureCoordinates

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.ChristoffelCoordinates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.Commutator
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.CoordinateRegularity
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open DifferentialGeometry.Geometry.Coordinates
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

section CoordinateFrameRicciEvolution

omit [SigmaCompactSpace M] in
theorem coordNab2Regularity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) :
    Nabla2RicciComponentsRegularInFrameOnLocal
      (I := I) S (coordinateFrameAt (I := I) x₀)
      (coordinateFrameSet (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
      (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))
      (coordNab2Ric (I := I) S x₀) := by
  constructor
  · exact
      { realizes := coordNablaRealOn (I := I) S x₀
        mdiffAt := coordNablaRegularityOn (I := I) S x₀ }
  · exact coordNab2On (I := I) S x₀

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [IsManifold I 1 M] in
theorem coordInvSymmOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M)
    (t : Real) {x : M} (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    coordInv (I := I) S x₀ t x i j =
      coordInv (I := I) S x₀ t x j i := by
  have hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  have hinvAt :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis
        (I := I) (M := M) (S.metric t) x
        (hframe.toBasisAt hx)
        (fun a b : CoordinateIdx (𝕜 := Real) E =>
          coordInv (I := I) S x₀ t x a b) :=
    metricInverseInBasis_of_local
      (I := I) S (coordInv (I := I) S x₀)
      (coordinateFrameAt (I := I) x₀) hframe
      (coordInvLocal (I := I) S x₀) t hx
  exact
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis.symmetric
      (I := I) (M := M) (S.metric t) x
      (hframe.toBasisAt hx)
      (fun a b : CoordinateIdx (𝕜 := Real) E =>
        coordInv (I := I) S x₀ t x a b)
      hinvAt i j

omit [SigmaCompactSpace M] in
theorem coordRicSymmOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M)
    (t : Real) {x : M} (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) t x i j =
      ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) t x j i := by
  have hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  have hinvAt :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis
        (I := I) (M := M) (S.metric t) x
        (hframe.toBasisAt hx)
        (fun a b : CoordinateIdx (𝕜 := Real) E =>
          coordInv (I := I) S x₀ t x a b) :=
    metricInverseInBasis_of_local
      (I := I) S (coordInv (I := I) S x₀)
      (coordinateFrameAt (I := I) x₀) hframe
      (coordInvLocal (I := I) S x₀) t hx
  have hsym :=
    DifferentialGeometry.Geometry.Curvature.metricRicciSymm (I := I) (M := M) (S.metric t)
      (hframe.toBasisAt hx)
      (fun a b : CoordinateIdx (𝕜 := Real) E =>
        coordInv (I := I) S x₀ t x a b)
      hinvAt i j
  simpa [ricciCompInFrame, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
    IsLocalFrameOn.toBasisAt_coe] using hsym

omit [SigmaCompactSpace M] in
theorem canNablaSymmAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M) :
    DifferentialGeometry.Geometry.Curvature.NablaRicSymmAt (I := I)
      (totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 (S.connection t) (S.ricci t) x) := by
  classical
  intro A B C
  obtain ⟨Xsec, hXsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x A
  have hRicSymm :
      ∀ y : M, ∀ U V : TangentSpace I y,
        S.ricci t y (fun q : Fin 2 => if q = 0 then U else V) =
          S.ricci t y (fun q : Fin 2 => if q = 0 then V else U) := by
    intro y U V
    let basis := coordinateFrameAtToBasis (I := I) y
    have hcomp :
        ∀ p q : CoordinateIdx (𝕜 := Real) E,
          S.ricci t y
              (fun r : Fin 2 => if r = 0 then basis p else basis q) =
            S.ricci t y
              (fun r : Fin 2 => if r = 0 then basis q else basis p) := by
      intro p q
      have hinv := coordInvReal (I := I) S y t
      have h :=
        DifferentialGeometry.Geometry.Curvature.metricRicciSymm (I := I) (M := M)
          (S.metric t)
          basis (fun m n : CoordinateIdx (𝕜 := Real) E =>
            coordInv (I := I) S y t y m n)
          hinv p q
      have hbasis : ∀ i, basis i = coordinateFrameAt (I := I) y i y := by
        intro i
        simp only [basis, coordinateFrameAt_toBasis_apply]
      have hslots (U V : TangentSpace I y) :
          (fun r : Fin 2 => if r = 0 then U else V) =
            DifferentialGeometry.Geometry.Curvature.vec2 (I := I) U V := by
        funext r
        fin_cases r <;> rfl
      rw [hbasis p, hbasis q, hslots, hslots]
      change DifferentialGeometry.Geometry.Curvature.metricRicciAt
          (I := I) (M := M) (S.metric t) y
          (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
            (coordinateFrameAt (I := I) y p y) (coordinateFrameAt (I := I) y q y)) =
        DifferentialGeometry.Geometry.Curvature.metricRicciAt
          (I := I) (M := M) (S.metric t) y
          (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
            (coordinateFrameAt (I := I) y q y) (coordinateFrameAt (I := I) y p y))
      simpa only [hbasis p, hbasis q] using h
    exact
      DifferentialGeometry.Geometry.Coordinates.NablaComponents.tensor0S_two_symm_of_coordFrame
        (I := I) basis (S.ricci t y) hcomp U V
  have hsymm :=
    DifferentialGeometry.Geometry.Coordinates.NablaComponents.nabla0SFun_two_symm_of_symm
      (I := I) (S.connection t) Xsec (S.ricci t) x hRicSymm B C
  have hleft :=
    totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 (S.connection t) Xsec (S.ricci t) x
      (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) B C)
  have hright :=
    totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 (S.connection t) Xsec (S.ricci t) x
      (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) C B)
  rw [← hXsec]
  rw [show
      DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (Xsec x) B C =
        Fin.cons (Xsec x) (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) B C) by
        ext q
        fin_cases q <;> rfl]
  rw [show
      DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (Xsec x) C B =
        Fin.cons (Xsec x) (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) C B) by
        ext q
        fin_cases q <;> rfl]
  rw [hleft, hright]
  exact hsymm

omit [SigmaCompactSpace M] in
theorem coordNablaSymmOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M)
    (t : Real) (x : M)
    (a i j : CoordinateIdx (𝕜 := Real) E) :
    nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀) t x a i j =
      nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀) t x a j i := by
  let frame := coordinateFrameAt (I := I) x₀
  simpa [nablaRicComp, frame] using
    canNablaSymmAt (I := I) S t x (frame a x) (frame i x) (frame j x)

omit [SigmaCompactSpace M] in
theorem canBianchiAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real) {x : M}
    (hx : x ∈ coordinateFrameSet (I := I) x₀) :
    let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
    let basis := hframe.toBasisAt hx
    let gInvAt : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
      fun a b => coordInv (I := I) S x₀ t x a b
    let nablaRicT :=
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 (S.connection t) (S.ricci t) x
    let dScalar := DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I)
      (S.scalar t) x
    ∃ nablaRm04 :
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x,
      DifferentialGeometry.Geometry.Curvature.SecondBianchiAt (I := I) nablaRm04 ∧
        DifferentialGeometry.Geometry.Curvature.NablaRmSymmAt (I := I) nablaRm04 ∧
          DifferentialGeometry.Geometry.Curvature.NablaRicTraceAt (I := I) basis gInvAt nablaRm04
            nablaRicT ∧
            DifferentialGeometry.Geometry.Curvature.DScalarTraceAt (I := I) basis gInvAt nablaRicT
              dScalar := by
  classical
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  let basis := hframe.toBasisAt hx
  let gInvAt : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun a b => coordInv (I := I) S x₀ t x a b
  have hinv :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis
        (I := I) (M := M) (S.metric t) x basis gInvAt := by
    have h :=
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.gInvBasisAt (I := I) (S.metric t) x₀ hx
    change DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis
      (I := I) (M := M) (S.metric t) x basis gInvAt at h
    exact h
  have hmetric :=
    DifferentialGeometry.Geometry.Curvature.Metric.exists_levi_civita_bianchi_trace_identities (I := I) (M := M)
      (g := S.metric t) basis gInvAt hinv
  change ∃ nablaRm04,
      DifferentialGeometry.Geometry.Curvature.SecondBianchiAt (I := I) nablaRm04 ∧
      DifferentialGeometry.Geometry.Curvature.NablaRmSymmAt (I := I) nablaRm04 ∧
      DifferentialGeometry.Geometry.Curvature.NablaRicTraceAt (I := I) basis gInvAt
        nablaRm04
        (totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 (S.connection t) (S.ricci t) x) ∧
      DifferentialGeometry.Geometry.Curvature.DScalarTraceAt (I := I) basis gInvAt
        (totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 (S.connection t) (S.ricci t) x)
        (DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I)
          (S.scalar t) x) at hmetric
  simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, metricCov, metricRm04, metricRicci, metricScalarAt,
    DifferentialGeometry.Geometry.Curvature.metricCov,
      DifferentialGeometry.Geometry.Curvature.metricRm04,
      DifferentialGeometry.Geometry.Curvature.metricRicci,
    DifferentialGeometry.Geometry.Curvature.metricScalarAt, basis, hframe, gInvAt] using hmetric

omit [SigmaCompactSpace M] in
theorem coordBianchiTr
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) :
    ContractedBianchiTraceInFrameOnLocal
      (D := D) (M := M) (coordInv (I := I) S x₀)
      (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x₀))
      (coordinateFrameSet (I := I) x₀) := by
  classical
  intro t x hx j
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  let basis := hframe.toBasisAt hx
  let gInvAt : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun a b => coordInv (I := I) S x₀ (t : Real) x a b
  let nablaRicT :=
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 (S.connection (t : Real)) (S.ricci (t : Real)) x
  let dScalar := DifferentialGeometry.Geometry.Operator.differential1FormFun (I := I)
    (S.scalar (t : Real)) x
  obtain ⟨nablaRm04, hsecond, hRmSymm, hRicTrace, hScalar⟩ :=
    canBianchiAt (I := I) S x₀ (t : Real) hx
  have hInv : ∀ a b : CoordinateIdx (𝕜 := Real) E, gInvAt a b = gInvAt b a := by
    intro a b
    simpa [gInvAt] using
      coordInvSymmOn (I := I) S x₀ (t : Real) hx a b
  have hcontract :
      DifferentialGeometry.Geometry.Curvature.ContractedBianchiOfSecondAt (I := I) basis gInvAt
        nablaRm04
        nablaRicT dScalar :=
    DifferentialGeometry.Geometry.Curvature.contractOfSecond (I := I) basis gInvAt nablaRm04
      nablaRicT dScalar hRmSymm hRicTrace hScalar hInv
  have hBianchi :
      DifferentialGeometry.Geometry.Curvature.ContractedBianchiAt (I := I) basis gInvAt nablaRicT
        dScalar :=
    DifferentialGeometry.Geometry.Curvature.contracted_bianchi_of_second (I := I) basis gInvAt
      nablaRm04
      nablaRicT dScalar hcontract hsecond
  have hNablaSymm : DifferentialGeometry.Geometry.Curvature.NablaRicSymmAt (I := I) nablaRicT := by
    simpa [nablaRicT] using canNablaSymmAt (I := I) S (t : Real) x
  have htraces :=
    DifferentialGeometry.Geometry.Curvature.contractTracesAt (I := I) basis gInvAt nablaRicT
      dScalar
      hBianchi hScalar hNablaSymm hInv j
  simpa [basis, gInvAt, nablaRicT, nablaRicComp, hframe,
    IsLocalFrameOn.toBasisAt_coe] using htraces

omit [SigmaCompactSpace M] in
theorem coordBianchiOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) :
    DifferentiatedContractedBianchiInFrameOnLocal
      (D := D) (M := M) (coordInv (I := I) S x₀)
      (coordNab2Ric (I := I) S x₀) (coordinateFrameSet (I := I) x₀) := by
  let u : Set M := coordinateFrameSet (I := I) x₀
  let frame := coordinateFrameAt (I := I) x₀
  let gInv := coordInv (I := I) S x₀
  let nablaRic := nablaRicComp (I := I) S frame
  let nabla2Ric := coordNab2Ric (I := I) S x₀
  have htrace :
      ContractedBianchiTraceInFrameOnLocal
        (D := D) (M := M) gInv nablaRic u := by
    simpa [gInv, nablaRic, frame, u] using
      coordBianchiTr (I := I) S x₀
  exact
    differentiatedContractedBianchiInFrameOnLocal_of_regular
      (I := I) S gInv frame
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
      (coordinateFrameSet_open (I := I) x₀)
      nablaRic nabla2Ric
      (by
        intro t x hx a b
        simpa [gInv] using
          coordInvMdiffOn (I := I) S x₀ (t : Real) x hx a b)
      (by
        intro t x hx a b c
        simpa [nablaRic, frame] using
          coordNablaRegularityOn (I := I) S x₀ (t : Real) x hx a b c)
      (by
        intro t x hx d k l
        simpa [gInv, frame] using
          coordInvCovZeroOn (I := I) S x₀ t x hx d k l)
      (by
        intro t x hx d a i j
        simpa [nabla2Ric, nablaRic, frame] using
          (coordNab2On (I := I) S x₀) (t : Real) x hx d a i j)
      htrace

omit [SigmaCompactSpace M] in
theorem canHessAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    scalarHessianFromNabla2RicInFrame (M := M)
        (coordInv (I := I) S x₀) (coordNab2Ric (I := I) S x₀)
        t x₀ i j =
      scalarHessianFromNabla2RicInFrame (M := M)
        (coordInv (I := I) S x₀) (coordNab2Ric (I := I) S x₀)
        t x₀ j i := by
  classical
  let basis := coordinateFrameAtToBasis (I := I) x₀
  let gInvAt : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun a b => coordInv (I := I) S x₀ t x₀ a b
  have hinv :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis
        (I := I) (M := M) (S.metric t) x₀ basis gInvAt := by
    simpa [basis, gInvAt] using coordInvReal (I := I) S x₀ t
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (S.connection t) (∞ : WithTop ℕ∞) := by
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov] using
      metricCov_smooth (I := I) (M := M) (S.metric t)
  let derivs :=
    CanonicalSpatialDerivs0S.ofSmoothConnection
      (E := E) (H := H) (I := I) (M := M)
      (S.connection t) hcov (S.ricci t)
  have hnabla : ∀ y a i j,
      (derivs.nablaA y)
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
            (coordinateFrameAt (I := I) x₀ a y)
            (coordinateFrameAt (I := I) x₀ i y)
            (coordinateFrameAt (I := I) x₀ j y)) =
        nablaRicComp (I := I) S
          (coordinateFrameAt (I := I) x₀) t y a i j := by
    intro y a i j
    simp [nablaRicComp, derivs, CanonicalSpatialDerivs0S.ofSmoothConnection]
  have hcan := coordNab2Can (I := I) S t x₀
    derivs.nablaA derivs.nabla2A derivs.second hnabla
  have hmetric :=
    DifferentialGeometry.Geometry.Curvature.Metric.scalar_curvature_hessian_trace_symmetric (I := I) (M := M)
      (g := S.metric t) basis gInvAt hinv i j
  have hmetric' :
      (∑ k : CoordinateIdx (𝕜 := Real) E,
        ∑ l : CoordinateIdx (𝕜 := Real) E,
          gInvAt k l *
            derivs.nabla2A x₀
              (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
                (coordinateFrameAt (I := I) x₀ i x₀)
                (coordinateFrameAt (I := I) x₀ j x₀)
                (coordinateFrameAt (I := I) x₀ k x₀)
                (coordinateFrameAt (I := I) x₀ l x₀))) =
      ∑ k : CoordinateIdx (𝕜 := Real) E,
        ∑ l : CoordinateIdx (𝕜 := Real) E,
          gInvAt k l *
            derivs.nabla2A x₀
              (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
                (coordinateFrameAt (I := I) x₀ j x₀)
                (coordinateFrameAt (I := I) x₀ i x₀)
                (coordinateFrameAt (I := I) x₀ k x₀)
                (coordinateFrameAt (I := I) x₀ l x₀)) := by
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci, metricCov, metricRicci,
        DifferentialGeometry.Geometry.Curvature.metricCov,
      DifferentialGeometry.Geometry.Curvature.metricRicci, basis, gInvAt, derivs,
      CanonicalSpatialDerivs0S.ofSmoothConnection,
      coordinateFrameAt_toBasis_apply] using hmetric
  calc
    scalarHessianFromNabla2RicInFrame (M := M)
        (coordInv (I := I) S x₀) (coordNab2Ric (I := I) S x₀)
        t x₀ i j
        =
      ∑ k : CoordinateIdx (𝕜 := Real) E,
        ∑ l : CoordinateIdx (𝕜 := Real) E,
          gInvAt k l *
            derivs.nabla2A x₀
              (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
                (coordinateFrameAt (I := I) x₀ i x₀)
                (coordinateFrameAt (I := I) x₀ j x₀)
                (coordinateFrameAt (I := I) x₀ k x₀)
                (coordinateFrameAt (I := I) x₀ l x₀)) := by
          unfold scalarHessianFromNabla2RicInFrame
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hcan i j k l]
    _ =
      ∑ k : CoordinateIdx (𝕜 := Real) E,
        ∑ l : CoordinateIdx (𝕜 := Real) E,
          gInvAt k l *
            derivs.nabla2A x₀
              (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
                (coordinateFrameAt (I := I) x₀ j x₀)
                (coordinateFrameAt (I := I) x₀ i x₀)
                (coordinateFrameAt (I := I) x₀ k x₀)
                (coordinateFrameAt (I := I) x₀ l x₀)) := hmetric'
    _ =
      scalarHessianFromNabla2RicInFrame (M := M)
        (coordInv (I := I) S x₀) (coordNab2Ric (I := I) S x₀)
        t x₀ j i := by
          unfold scalarHessianFromNabla2RicInFrame
          refine (Finset.sum_congr rfl fun k _ => ?_).symm
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hcan j i k l]

omit [SigmaCompactSpace M] in
theorem coordHessOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) :
    HessSymmLocal
      (D := D) (M := M) (coordInv (I := I) S x₀)
      (coordNab2Ric (I := I) S x₀) ({x₀} : Set M) := by
  intro t x hx i j
  have hx' : x = x₀ := by simpa using hx
  subst x
  exact canHessAt (I := I) S x₀ (t : Real) i j

omit [SigmaCompactSpace M] in
theorem coordCommAt
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) :
    RicciContractedCommutatorsInFrameOnLocal
      (I := I) S D S.rm04 (coordInv (I := I) S x₀)
      (coordinateFrameAt (I := I) x₀) ({x₀} : Set M)
      (coordNab2Ric (I := I) S x₀) := by
  classical
  let u : Set M := coordinateFrameSet (I := I) x₀
  let gInv := coordInv (I := I) S x₀
  let frame := coordinateFrameAt (I := I) x₀
  let nabla2Ric := coordNab2Ric (I := I) S x₀
  have hbianchiOn :
      DifferentiatedContractedBianchiInFrameOnLocal
        (D := D) (M := M) gInv nabla2Ric u := by
    simpa [gInv, nabla2Ric, u] using coordBianchiOn (I := I) S x₀
  have hHessOn :
      HessSymmLocal (D := D) (M := M) gInv nabla2Ric ({x₀} : Set M) := by
    simpa [gInv, nabla2Ric] using coordHessOn (I := I) S x₀
  have hbianchi :
      DifferentiatedContractedBianchiInFrameOnLocal
        (D := D) (M := M) gInv nabla2Ric ({x₀} : Set M) := by
    intro t x hx i j
    have hx' : x = x₀ := by simpa using hx
    subst x
    exact hbianchiOn t x₀ (coordinateFrameAt_mem (I := I) x₀) i j
  have hHess :
      HessSymmLocal (D := D) (M := M) gInv nabla2Ric ({x₀} : Set M) := by
    exact hHessOn
  have hsecond :
      RicciSecCommLocal (I := I) S D S.rm04 gInv frame ({x₀} : Set M)
        nabla2Ric := by
    let derivs :
        (s : Real) ->
          CanonicalSpatialDerivs0S (𝕜 := Real) (E := E) (H := H) (I := I)
            (M := M) (S.connection s) (S.ricci s) :=
      fun s => by
        have hcov :
            CovariantDerivative.ContMDiffCovariantDerivativeLocally
              (S.connection s) (∞ : WithTop ℕ∞) := by
          simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov] using
            metricCov_smooth (I := I) (M := M) (S.metric s)
        exact
          CanonicalSpatialDerivs0S.ofSmoothConnection
            (E := E) (H := H) (I := I) (M := M)
            (S.connection s) hcov (S.ricci s)
    let nabla2Tensor : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I)
      (M := M) :=
      fun s => (derivs s).nabla2A
    have hframeSing :
        IsLocalFrameOn I E (1 : WithTop ℕ∞) frame ({x₀} : Set M) := by
      refine (coordinateFrameAt_isLocalFrame_one (I := I) x₀).mono ?_
      intro x hx
      have hx' : x = x₀ := by simpa using hx
      subst x
      exact coordinateFrameAt_mem (I := I) x₀
    have hinvSing :
        InvMetricLocal (I := I) S gInv frame ({x₀} : Set M) := by
      intro t x hx i j
      have hx' : x = x₀ := by simpa using hx
      subst x
      simpa [gInv, frame] using
        (coordInvLocal (I := I) S x₀) t x₀
          (coordinateFrameAt_mem (I := I) x₀) i j
    have hNabla2 :
        Nab2RicLocal (I := I) frame ({x₀} : Set M) nabla2Tensor nabla2Ric := by
      intro t x hx d a i j
      have hx' : x = x₀ := by simpa using hx
      subst x
      have hnabla : ∀ y a i j,
          (derivs t).nablaA y
              (DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
                (coordinateFrameAt (I := I) x₀ a y)
                (coordinateFrameAt (I := I) x₀ i y)
                (coordinateFrameAt (I := I) x₀ j y)) =
            nablaRicComp (I := I) S
              (coordinateFrameAt (I := I) x₀) t y a i j := by
        intro y a i j
        simp [nablaRicComp, derivs, CanonicalSpatialDerivs0S.ofSmoothConnection]
      have hcan :=
        coordNab2Can (I := I) S t x₀ (derivs t).nablaA
          (derivs t).nabla2A (derivs t).second hnabla d a i j
      simpa [nabla2Ric, nabla2Tensor, frame, DifferentialGeometry.Geometry.Curvature.rm04Comp,
        DifferentialGeometry.Geometry.Curvature.rm04Comp] using hcan.symm
    have hRicciId :
        ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
          DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Tensor0SRicciIdentityAt (I := I)
            (S.rm13 (t : Real))
            (S.ricci (t : Real) x) (nabla2Tensor (t : Real) x) := by
      intro t x
      have hcov :
          CovariantDerivative.ContMDiffCovariantDerivativeLocally
            (S.connection (t : Real)) (1 : WithTop ℕ∞) :=
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.contMDiffCovariantDerivativeLocally_one (I := I) S (t : Real)
      have hfirst :
          DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Nabla0SSectionRealizes (I := I) 2
            (S.connection (t : Real)) (S.ricci (t : Real))
            (derivs (t : Real)).nablaA := by
        intro y X slots
        exact (derivs (t : Real)).first X y slots
      have h20 :
          DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.SecondNablaRealizesAt (I := I) 2
            (S.connection (t : Real)) (S.ricci (t : Real))
            (derivs (t : Real)).nablaA x (nabla2Tensor (t : Real) x) := by
        constructor
        · exact hfirst
        · intro X slots
          exact (derivs (t : Real)).second X x slots
      refine
        DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.tensor0S_ricciIdentity_of_torsionFree
          (I := I) (S.connection (t : Real)) hcov (S.rm13 (t : Real))
          (S.ricci (t : Real)) (derivs (t : Real)).nablaA
          (S.ricci (t : Real) x) ((derivs (t : Real)).nablaA x)
          (nabla2Tensor (t : Real) x)
          ?_ rfl rfl h20 ?_
      · exact DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm13RealizesConnection (I := I) S (t : Real)
      · have htf :=
          DifferentialGeometry.Geometry.Connection.torsionFree_of_isLeviCivita
            (I := I) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.isLeviCivita_regular (I := I) S t)
        simpa [DifferentialGeometry.Geometry.Connection.IsTorsionFreeAt] using htf x
    have hRicTrace13 :
        ∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
          DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I)
            (S.ricci (t : Real)) (S.rm13 (t : Real)) := by
      intro t
      exact DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciTensorRealizesRm13Trace (I := I) S (t : Real)
    have hRm13 :
        ∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
          DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
            (S.connection (t : Real)) (S.rm13 (t : Real)) := by
      intro t
      exact DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm13RealizesConnection (I := I) S (t : Real)
    have hLower :
        ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
          DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
            (S.metric (t : Real)) x
            (S.rm13 (t : Real) x) (S.rm04 (t : Real) x) := by
      intro t x
      have h :=
        DifferentialGeometry.Geometry.Curvature.rm04LowersRm13At_of_realizes
          (I := I) (S.metric (t : Real)) (S.connection (t : Real))
          (S.rm13 (t : Real)) (S.rm04 (t : Real))
          (metricCurvatureSections (I := I) (M := M) (S.metric (t : Real))).rm13Realizes
          (metricCurvatureSections (I := I) (M := M) (S.metric (t : Real))).rm04Realizes
          x
      simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm13,
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricCov] using h
    have hPair :=
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04_pair_symm_regular (I := I) S S.rm13 S.rm04
        hRm13 hLower
    have hOutput :=
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04_output_skew_regular (I := I) S S.rm13 S.rm04
        hRm13 hLower
    have hRic :
        ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
          x ∈ ({x₀} : Set M) -> ∀ i j : CoordinateIdx (𝕜 := Real) E,
            ricciCompInFrame (I := I) S frame (t : Real) x i j =
              ricciCompInFrame (I := I) S frame (t : Real) x j i := by
      intro t x hx i j
      have hx' : x = x₀ := by simpa using hx
      subst x
      have hsym :=
        DifferentialGeometry.Geometry.Curvature.metricRicciSymm (I := I) (M := M)
          (S.metric (t : Real))
          (coordinateFrameAtToBasis (I := I) x₀)
          (fun a b => gInv (t : Real) x₀ a b)
          (by simpa [gInv] using coordInvReal (I := I) S x₀ (t : Real)) i j
      simpa [ricciCompInFrame, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, frame]
        using hsym
    exact
      ricciSecCommLocalId (I := I) S S.rm13 S.rm04 gInv frame
        hframeSing hinvSing nabla2Tensor nabla2Ric hNabla2 hRicciId
        hRicTrace13 hLower hPair hOutput hRic
  exact
    ricciCommLocal (I := I) S S.rm04 gInv frame ({x₀} : Set M)
      nabla2Ric hbianchi hHess hsecond

omit [SigmaCompactSpace M] in
theorem ricciEvolutionEquationInFrameOnLocal_of_coordinate_identities
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv :
      Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M
        (CoordinateIdx (𝕜 := Real) E))
    (nablaRic :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (nabla2Ric :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (x₀ : M)
    (hGamma :
      ChristoffelEvolutionEquationInFrameOn (I := I) S D gInv
        (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic)
    (hginv_mdiff :
      ∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
        ∀ a b : CoordinateIdx (𝕜 := Real) E,
          MDifferentiableAt I 𝓘(Real, Real)
            (fun y : M => gInv (t : Real) y a b) x₀)
    (hN_mdiff :
      ∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
        ∀ a b c : CoordinateIdx (𝕜 := Real) E,
          MDifferentiableAt I 𝓘(Real, Real)
            (fun y : M => nablaRic (t : Real) y a b c) x₀)
    (hginv_zero :
      ∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
        ∀ d k l : CoordinateIdx (𝕜 := Real) E,
          inverseMetricCovDerivCompInFrame (I := I) gInv
            (S.connection (t : Real)) (coordinateFrameAt (I := I) x₀)
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            (t : Real) x₀ d k l = 0)
    (hnabla2_at :
      ∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
        ∀ a b c e : CoordinateIdx (𝕜 := Real) E,
          nabla2Ric (t : Real) x₀ a b c e =
            ricciSecondCovDerivCompInFrame
              (I := I) S (coordinateFrameAt (I := I) x₀)
              (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic
              (t : Real) x₀ a b c e)
    (hRicTrace : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I) (S.ricci s)
        (Rm13 s))
    (hRm : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.connection s) (Rm13 s))
    (hcurv : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.ConnectionCurvatureCoordAt (I := I)
        (S.connection s) x₀)
    (hmix :
      ChristoffelVariationMixedDerivativeInFrameOnRegular (I := I) S D
        (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
        (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic))
    (hcomm : RicciContractedCommutatorsInFrameOnLocal
      (I := I) S D Rm04 gInv (coordinateFrameAt (I := I) x₀)
      ({x₀} : Set M) nabla2Ric) :
    RicciEvolutionEquationInFrameOnLocal (I := I) S D Rm04 gInv
      (coordinateFrameAt (I := I) x₀) ({x₀} : Set M)
      (roughLapRicInFrame (M := M) gInv nabla2Ric) :=
  ricciEvolutionLocal
    (I := I) S Rm04 gInv (coordinateFrameAt (I := I) x₀) ({x₀} : Set M)
    nabla2Ric
    (ricciVariationFormulaInFrameOnLocal_of_coordinate_identities
      (I := I) S gInv nablaRic nabla2Ric Rm13 x₀ hGamma
      hginv_mdiff hN_mdiff hginv_zero hnabla2_at
      hRicTrace hRm hcurv hmix)
    hcomm

omit [SigmaCompactSpace M] in
theorem ricciEvolutionEquationInCoordFrameAt_of_christoffelEvolution_nabla2_commutators
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv :
      Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M
        (CoordinateIdx (𝕜 := Real) E))
    (gInvDt :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (nablaRic :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (nabla2Ric :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (x₀ : M)
    (hmetricRegularity :
      MetricFrameSpacetimeRegularityInFrameOnLocal
        (I := I) S D gInv gInvDt (coordinateFrameAt (I := I) x₀)
        (coordinateFrameSet (I := I) x₀))
    (hnablaRegularity :
      Nabla2RicciComponentsRegularInFrameOnLocal
        (I := I) S (coordinateFrameAt (I := I) x₀)
        (coordinateFrameSet (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic nabla2Ric)
    (hRicTrace : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I) (S.ricci s)
        (Rm13 s))
    (hRm : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.connection s) (Rm13 s))
    (hcurv : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.ConnectionCurvatureCoordAt (I := I)
        (S.connection s) x₀)
    (hmix :
      ChristoffelVariationMixedDerivativeInFrameOnRegular (I := I) S D
        (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
        (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic))
    (hcomm : RicciContractedCommutatorsInFrame
      (I := I) S D Rm04 gInv (coordinateFrameAt (I := I) x₀) nabla2Ric) :
    RicciEvolutionEquationInFrameOnLocal (I := I) S D Rm04 gInv
      (coordinateFrameAt (I := I) x₀) ({x₀} : Set M)
      (roughLapRicInFrame (M := M) gInv nabla2Ric) :=
  ricciEvolutionEquationInFrameOnLocal_of_variation_commutators
    (I := I) S Rm04 gInv (coordinateFrameAt (I := I) x₀) ({x₀} : Set M)
    nabla2Ric
    (ricciVariationFormulaInCoordFrameAt_of_christoffelEvolution_nabla2
      (I := I) S hS gInv gInvDt nablaRic nabla2Ric Rm13 x₀ hmetricRegularity
      hnablaRegularity hRicTrace hRm hcurv hmix)
    hcomm

omit [SigmaCompactSpace M] in
theorem evolution_ricci_coordFrameAt_of_christoffelEvolution_nabla2_commutators
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (Rm13 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv :
      Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M
        (CoordinateIdx (𝕜 := Real) E))
    (gInvDt :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (nablaRic :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (nabla2Ric :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (x₀ : M)
    (hmetricRegularity :
      MetricFrameSpacetimeRegularityInFrameOnLocal
        (I := I) S D gInv gInvDt (coordinateFrameAt (I := I) x₀)
        (coordinateFrameSet (I := I) x₀))
    (hnablaRegularity :
      Nabla2RicciComponentsRegularInFrameOnLocal
        (I := I) S (coordinateFrameAt (I := I) x₀)
        (coordinateFrameSet (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic nabla2Ric)
    (hRicTrace : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.ricciTensorRealizesRm13Trace (I := I) (S.ricci s)
        (Rm13 s))
    (hRm : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.connection s) (Rm13 s))
    (hcurv : ∀ s : Real, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.ConnectionCurvatureCoordAt (I := I)
        (S.connection s) x₀)
    (hmix :
      ChristoffelVariationMixedDerivativeInFrameOnRegular (I := I) S D
        (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
        (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic))
    (hcomm : RicciContractedCommutatorsInFrame
      (I := I) S D Rm04 gInv (coordinateFrameAt (I := I) x₀) nabla2Ric)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real =>
        ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) s x₀ i j)
      (roughLapRicInFrame (M := M) gInv nabla2Ric (t : Real) x₀ i j -
        2 * rmRicciContractionCompInFrame (I := I) S Rm04 gInv
          (coordinateFrameAt (I := I) x₀) (t : Real) x₀ i j -
        2 * ricciQuadraticCompInFrame (I := I) S gInv
          (coordinateFrameAt (I := I) x₀) (t : Real) x₀ i j)
      D.carrier
      (t : Real) := by
  have h :=
    ricciEvolutionEquationInCoordFrameAt_of_christoffelEvolution_nabla2_commutators
      (I := I) S hS Rm13 Rm04 gInv gInvDt nablaRic nabla2Ric x₀ hmetricRegularity
      hnablaRegularity hRicTrace hRm hcurv hmix hcomm
  have hAt := h t x₀ (by simp) i j
  simpa [ricciEvolutionRHSInFrame] using hAt

omit [SigmaCompactSpace M] in
theorem coordRicciEvolution
    [I.Boundaryless]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x₀ : M)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real =>
        ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) s x₀ i j)
      (ricciEvolutionRHSInFrame
        (I := I) S S.rm04 (coordInv (I := I) S x₀)
        (coordinateFrameAt (I := I) x₀)
        (coordRoughRic (I := I) S x₀ (coordNab2Ric (I := I) S x₀))
        (t : Real) x₀ i j)
      D.carrier
      t := by
  let frame : CoordinateIdx (𝕜 := Real) E -> (x : M) -> TangentSpace I x :=
    coordinateFrameAt (I := I) x₀
  let gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M
    (CoordinateIdx (𝕜 := Real) E) :=
    coordInv (I := I) S x₀
  let nablaRic :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real :=
    nablaRicComp (I := I) S frame
  let nabla2Ric :
      Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    coordNab2Ric (I := I) S x₀
  have hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S D frame (coordinateFrameSet (I := I) x₀)
        (fun t x d a b =>
          (-2 : Real) * nablaRic t x d a b) := by
    simpa [frame, nablaRic] using
      coordMetricMix (I := I) S hS x₀
        (coordMetricDeriv (I := I) S hS x₀)
  have hGamma :
      ChristoffelEvolutionEquationInFrameOn
        (I := I) S D gInv frame
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic := by
    simpa [gInv, frame, nablaRic] using
      coordGammaEvolution (I := I) S hS x₀ hmetric
  have hginv_mdiff :
      ∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
        ∀ a b : CoordinateIdx (𝕜 := Real) E,
          MDifferentiableAt I 𝓘(Real, Real)
            (fun y : M => gInv (t : Real) y a b) x₀ := by
    intro τ a b
    simpa [gInv] using coordInvMdiff (I := I) S x₀ (τ : Real) a b
  have hN_mdiff :
      ∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
        ∀ a b c : CoordinateIdx (𝕜 := Real) E,
          MDifferentiableAt I 𝓘(Real, Real)
            (fun y : M => nablaRic (t : Real) y a b c) x₀ := by
    intro τ a b c
    simpa [nablaRic, frame] using
      coordNablaRegularity (I := I) S x₀ (τ : Real) a b c
  have hginv_zero :
      ∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
        ∀ d k l : CoordinateIdx (𝕜 := Real) E,
          inverseMetricCovDerivCompInFrame (I := I) gInv
            (S.connection (t : Real)) frame
            (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
            (t : Real) x₀ d k l = 0 := by
    intro τ d k l
    simpa [gInv, frame] using coordInvCovZero (I := I) S x₀ τ d k l
  have hnabla2_at :
      ∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
        ∀ a b c e : CoordinateIdx (𝕜 := Real) E,
          nabla2Ric (t : Real) x₀ a b c e =
            ricciSecondCovDerivCompInFrame
              (I := I) S frame
              (coordinateFrameAt_isLocalFrame_one (I := I) x₀) nablaRic
              (t : Real) x₀ a b c e := by
    intro τ a b c e
    simpa [nabla2Ric, nablaRic, frame] using
      coordNab2At (I := I) S x₀ (τ : Real) a b c e
  have hmix :
      ChristoffelVariationMixedDerivativeInFrameOnRegular
          (I := I) S D frame
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
          (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic) := by
    simpa [gInv, frame, nablaRic] using
      coordGammaMix (I := I) S hS x₀ hGamma
  have hcomm :
      RicciContractedCommutatorsInFrameOnLocal
        (I := I) S D S.rm04 gInv frame ({x₀} : Set M) nabla2Ric := by
    simpa [gInv, frame, nabla2Ric] using
      coordCommAt (I := I) S x₀
  have hEvolution :
      RicciEvolutionEquationInFrameOnLocal
        (I := I) S D S.rm04 gInv frame ({x₀} : Set M)
        (roughLapRicInFrame (M := M) gInv nabla2Ric) :=
    ricciEvolutionEquationInFrameOnLocal_of_coordinate_identities
      (I := I) S S.rm13 S.rm04 gInv nablaRic nabla2Ric x₀
      hGamma hginv_mdiff hN_mdiff hginv_zero hnabla2_at
      (fun s _ => DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciTensorRealizesRm13Trace (I := I) S s)
      (fun s _ => DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm13RealizesConnection (I := I) S s)
      (fun s _ => DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connectionCurvatureCoordAt (I := I) S x₀ s)
      hmix hcomm
  have hAt := hEvolution t x₀ (by simp) i j
  have hrough : roughLapRicInFrame (M := M) gInv nabla2Ric =
      coordRoughRic (I := I) S x₀ (coordNab2Ric (I := I) S x₀) := by
    funext s x a b
    rfl
  rw [hrough] at hAt
  simpa [gInv, frame, nabla2Ric, ricciEvolutionRHSInFrame] using hAt

end CoordinateFrameRicciEvolution

end Components

end DifferentialGeometry.RicciFlow
