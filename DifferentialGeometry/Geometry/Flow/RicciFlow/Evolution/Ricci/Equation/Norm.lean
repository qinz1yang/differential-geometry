module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.RicciNorm
public import DifferentialGeometry.Geometry.Operator.Laplacian.Calculus
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.Contraction
import all DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.Contraction

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped _root_.Manifold ContDiff BigOperators

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates (slot4ikjl fin4ikjl sumFin4Slot)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]

structure TraceFreeRicciNormSqLaplacianRegularity
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) : Prop where
  ricci_space :
    ∀ t : Real, t ∈ D.carrier -> ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real) (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t) y
  ricci_grad :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.metric t)
          (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t) y) x
  scalar_space :
    ∀ t : Real, t ∈ D.carrier -> ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real) (S.scalar t) y
  scalar_grad :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.metric t)
          (S.scalar t) y) x
  scalar_sq_space :
    ∀ t : Real, t ∈ D.carrier -> ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun z : M => S.scalar t z ^ 2) y
  scalar_sq_grad :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.metric t)
          (fun z : M => S.scalar t z ^ 2) y) x
  scalar_sq_div_space :
    ∀ t : Real, t ∈ D.carrier -> ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun z : M => S.scalar t z ^ 2 / 3) y
  scalar_sq_div_grad :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.metric t)
          (fun z : M => S.scalar t z ^ 2 / 3) y) x

theorem trace_free_ricci_norm_sq_laplacian_regularity
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSmoothSolutionOn (I := I) (M := M) S D) :
    TraceFreeRicciNormSqLaplacianRegularity (I := I) S D := by
  exact
    { ricci_space := hS.ricciRegular.ricci_norm_space
      ricci_grad := hS.ricciRegular.ricci_norm_grad
      scalar_space := hS.scalarRegular.scalar_space
      scalar_grad := hS.scalarRegular.scalar_grad
      scalar_sq_space := hS.scalarRegular.scalar_sq_space
      scalar_sq_grad := hS.scalarRegular.scalar_sq_grad
      scalar_sq_div_space := hS.scalarRegular.scalar_sq_div_space
      scalar_sq_div_grad := hS.scalarRegular.scalar_sq_div_grad }

theorem trace_free_ricci_norm_sq_laplacian_identity
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSmoothSolutionOn (I := I) (M := M) S D) :
    ∀ t, t ∈ D.carrier -> ∀ x,
      DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
          (fun y : M =>
            DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t y - S.scalar t y ^ 2 / 3) x =
        DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S t x -
          (2 * S.scalar t x *
              DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
                (S.scalar t) x +
            2 * (S.metric t).inner x
              (DifferentialGeometry.Geometry.Operator.Family.gradientAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
                (S.scalar t) x)
              (DifferentialGeometry.Geometry.Operator.Family.gradientAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
                (S.scalar t) x)) / 3 := by
  intro t ht x
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real :=
    DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S
  have hreg := trace_free_ricci_norm_sq_laplacian_regularity (I := I) S hS
  have hmain :=
    DifferentialGeometry.Geometry.Operator.laplacianAt_sub_sq_of_regular
      (I := I) G t (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t) (S.scalar t) (1 / 3) x
      (hreg.ricci_space t ht) (hreg.scalar_space t ht)
      (hreg.ricci_grad t ht x) (hreg.scalar_grad t ht x)
  have harg : (fun y : M =>
        DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t y - S.scalar t y ^ 2 / 3) =
      (fun y : M =>
        DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t y - (1 / 3) * S.scalar t y ^ 2) := by
    funext y
    ring
  rw [harg, hmain]
  simp only [G, DifferentialGeometry.Geometry.Metric.Family.ricciNormLap, DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Operator.Family.gradientAt_eq
    ]
  ring

private structure RicciHeatData
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) where
  roughLapInner : Real -> M -> Real
  timeDeriv :
    RicciNormTimeDerivativeComponentsOn
      (D := D) (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) roughLapInner (DifferentialGeometry.Geometry.Metric.Family.ricciReact (I := I) S)
  laplacian :
    RicciNormLaplacianComponentsOn
      (DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S) roughLapInner (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S)

private theorem ricciHeat_of_data
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (h : RicciHeatData (I := I) S D) :
    RicciNormHeatEquationOn
      (D := D) (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S)
      (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciReact (I := I) S) := by
  exact
    ricciNormHeatEquationOn_of_components
      (D := D)
      (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S)
      (DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S)
      h.roughLapInner
      (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S)
      (DifferentialGeometry.Geometry.Metric.Family.ricciReact (I := I) S)
      h.timeDeriv
      h.laplacian

private abbrev generalSlot4ikjl {Idx : Type*} := slot4ikjl (Idx := Idx)

private abbrev generalFin4ikjl {Idx : Type*} := fin4ikjl (Idx := Idx)

private abbrev generalSumFin4Slot {Idx α : Type*} [Fintype Idx] [AddCommMonoid α] :=
  sumFin4Slot (Idx := Idx) (α := α)

private def slot4ikjl {Idx : Type*} (i j k l : Idx) : Fin 4 -> Idx :=
  fun a => if a = 0 then i else if a = 1 then k else if a = 2 then j else l

private def fin4ikjl {Idx : Type*} :
    (Fin 4 -> Idx) ≃ (((Idx × Idx) × Idx) × Idx) where
  toFun u := (((u 0, u 2), u 1), u 3)
  invFun p := slot4ikjl p.1.1.1 p.1.1.2 p.1.2 p.2
  left_inv u := by
    funext a
    fin_cases a <;> simp [slot4ikjl]
  right_inv p := by
    rcases p with ⟨⟨⟨i, j⟩, k⟩, l⟩
    simp [slot4ikjl]

private theorem sumFin4Slot {Idx α : Type*} [Fintype Idx] [AddCommMonoid α]
    (F : (Fin 4 -> Idx) -> α) :
    (∑ u : Fin 4 -> Idx, F u) =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        F (slot4ikjl i j k l) :=
  generalSumFin4Slot F

omit [FiniteDimensional ℝ E] in
private theorem pairSum_eq
    {Idx : Type*} [Fintype Idx] {x : M}
    (gInv : Idx -> Idx -> Real)
    (Ric : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (i j k l : Idx) :
    (∑ u : Fin 4 -> Idx,
      (∏ q : Fin 4, gInv (slot4ikjl i j k l q) (u q)) *
        DifferentialGeometry.Geometry.Metric.Family.ricciTensorProduct (I := I) Ric (fun q : Fin 4 => basis (u q))) =
      (∑ a : Idx, ∑ c : Idx,
        gInv i a * gInv j c *
          Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c))) *
      (∑ b : Idx, ∑ d : Idx,
        gInv k b * gInv l d *
          Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b) (basis d))) := by
  classical
  rw [show DifferentialGeometry.Geometry.Metric.Family.ricciTensorProduct (I := I) Ric = tensor02Product (I := I) Ric Ric from rfl]
  exact sum_tensor02Product_weight (I := I) gInv Ric Ric basis i j k l

omit [FiniteDimensional ℝ E] in
private theorem coordPair4_eq
    {Idx : Type*} [Fintype Idx] {x : M}
    (gInv : Idx -> Idx -> Real)
    (Ric : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x)
    (Rm04 : DifferentialGeometry.Geometry.Curvature.Tensor04At (I := I) (M := M) x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.coordInner0S (I := I) (x := x) 4 gInv Rm04
        (DifferentialGeometry.Geometry.Metric.Family.ricciTensorProduct (I := I) Ric) basis =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        Rm04 (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (basis i) (basis k) (basis j)
          (basis l)) *
          (∑ a : Idx, ∑ c : Idx,
            gInv i a * gInv j c *
              Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c))) *
          (∑ b : Idx, ∑ d : Idx,
            gInv k b * gInv l d *
              Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b)
                (basis d))) := by
  classical
  rw [show DifferentialGeometry.Geometry.Metric.Family.ricciTensorProduct (I := I) Ric = tensor02Product (I := I) Ric Ric from rfl]
  exact coordInner0S_tensor02Product_eq_sum (I := I) gInv Ric Ric Rm04 basis

private def ricciDataOfFrame
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [T2Space M]
    {Idx : Type*} [Fintype Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S D gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame
      (I := I) S D Rm04 gInv frame roughLapRic)
    (hInvSym : forall t x i j, gInv t x i j = gInv t x j i)
    (hRicSym : forall t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) (DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S)
      roughLapRic (ricciTwoTensorField (I := I) S) gInv frame nablaRic)
    (hnorm : forall t x,
      ricciNormSqInFrame (I := I) S gInv frame t x =
        DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t x)
    (hnabla : forall t x,
      nablaRicciNormSqInFrame (M := M) nablaRic gInv t x =
        DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S t x)
    (hreact : forall t x,
      ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame t x =
        DifferentialGeometry.Geometry.Metric.Family.ricciReact (I := I) S t x) :
    RicciHeatData (I := I) S D := by
  refine
    { roughLapInner :=
        roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame
      timeDeriv := ?_
      laplacian := ?_ }
  · have hdt :=
      ricciNormTimeDerivativeComponentsOn_of_ricciEvolution_canonical
        (I := I) S Rm04 gInv frame roughLapRic
        h_inv h_ricci hInvSym hRicSym
    intro t x
    change
      HasDerivWithinAt
        (fun s : Real => DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S s x)
        (2 * roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame
            (t : Real) x +
          4 * DifferentialGeometry.Geometry.Metric.Family.ricciReact (I := I) S (t : Real) x)
        D.carrier
        (t : Real)
    have hframeDeriv :=
      (hdt t x).congr_deriv (by
        rw [hreact (t : Real) x])
    refine hframeDeriv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards with s
      exact (hnorm s x).symm
    · exact (hnorm (t : Real) x).symm
  · have hlap :=
      ricciNormLaplacianComponentsOn_of_normSq_laplacian_expansion
        (I := I) S gInv frame roughLapRic (DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S)
        nablaRic h_lap
    intro t x
    change
      DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S t x =
        2 * roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame t x +
          2 * DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S t x
    exact (hlap t x).trans (by
      rw [hnabla t x])

theorem coordReact
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x0 : M) (t : Real) :
    ricciNormCurvatureReactionInFrame
      (I := I) S S.rm04 (coordInv (I := I) S x0)
      (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0) t x0 =
      DifferentialGeometry.Geometry.Metric.Family.ricciReact (I := I) S t x0 := by
  classical
  rw [ricciNormCurvatureReactionInFrame_apply, DifferentialGeometry.Geometry.Metric.Family.ricciReact]
  congr 1
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_eq_coord
    (I := I) (S.metric t) x0 4
    (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x0)
    (fun i j : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E =>
      coordInv (I := I) S x0 t x0 i j)
    (coordInvReal (I := I) S x0 t)]
  rw [coordPair4_eq]
  unfold curvRicciRicciInFrame raisedRicciCompInFrame
    DifferentialGeometry.Geometry.Curvature.raisedRicciComponentsInFrame ricciTwoTensorField
      DifferentialGeometry.Geometry.Curvature.rm04Comp
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt_toBasis_apply]

private def ricciDataAtCoord
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (nabla2Ric : forall _x0, Real -> M ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real)
    (hInvEvolution : forall x0,
      InverseMetricEvolutionEquationInFrame
        (I := I) S D (coordInv (I := I) S x0)
        (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0)
        (DifferentialGeometry.Geometry.Coordinates.coordinateFrameSet (I := I) x0))
    (hRicciEvolution : forall x0,
      ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
        (i j : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E),
        HasDerivWithinAt
          (fun s : Real =>
            ricciCompInFrame (I := I) S
              (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0) s x0 i j)
          (ricciEvolutionRHSInFrame
            (I := I) S S.rm04 (coordInv (I := I) S x0)
            (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0)
            (coordRoughRic (I := I) S x0 (nabla2Ric x0))
            (t : Real) x0 i j)
          D.carrier
          (t : Real))
    (hInvSymm : forall x0 t i j,
      coordInv (I := I) S x0 t x0 i j =
        coordInv (I := I) S x0 t x0 j i)
    (hRicciSymm : forall x0 t i j,
      ricciCompInFrame (I := I) S
          (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0) t x0 i j =
        ricciCompInFrame (I := I) S
          (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0) t x0 j i)
    (hLap : forall t x,
      DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S t x =
        2 *
            roughLapRicciInnerInFrame
              (I := I) S (coordRoughRic (I := I) S x (nabla2Ric x))
              (coordInv (I := I) S x)
              (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x) t x +
          2 * DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S t x) :
    RicciHeatData (I := I) S D := by
  refine
    { roughLapInner := fun t x =>
        roughLapRicciInnerInFrame
          (I := I) S (coordRoughRic (I := I) S x (nabla2Ric x))
          (coordInv (I := I) S x)
          (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x) t x
      timeDeriv := ?_
      laplacian := ?_ }
  · intro t x
    let frame := DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x
    have hbase :=
      ricciNormSqDerivAt
        (I := I) S S.rm04 (coordInv (I := I) S x) frame
        (coordRoughRic (I := I) S x (nabla2Ric x))
        (hInvEvolution x) t x (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt_mem (I := I) x)
        (hRicciEvolution x t)
    have hsimplify :=
      ricciDerivSimpAt
        (I := I) S S.rm04 (coordInv (I := I) S x) frame
        (coordRoughRic (I := I) S x (nabla2Ric x)) t x
        (fun i j => hInvSymm x (t : Real) i j)
        (fun i j => hRicciSymm x (t : Real) i j)
    have hframe0 :=
      hbase.congr_deriv hsimplify
    have hnorm : forall s : Real,
        ricciNormSqInFrame (I := I) S (coordInv (I := I) S x) frame s x =
          DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S s x := by
      intro s
      have hbasis :
          forall i : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E,
            DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x i = frame i
              x := by
        intro i
        simp [frame, DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt_toBasis_apply]
      simpa [DifferentialGeometry.Geometry.Metric.Family.ricciNorm] using
        ricciNormSq_basis (I := I) S (coordInv (I := I) S x) frame
          (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x)
          (coordInvReal (I := I) S x s) hbasis
    change
      HasDerivWithinAt
        (fun s : Real => DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S s x)
        (2 *
            roughLapRicciInnerInFrame
              (I := I) S (coordRoughRic (I := I) S x (nabla2Ric x))
              (coordInv (I := I) S x)
              frame (t : Real) x +
          4 * DifferentialGeometry.Geometry.Metric.Family.ricciReact (I := I) S (t : Real) x)
        D.carrier (t : Real)
    have hframeDeriv :=
      hframe0.congr_deriv (by
        rw [coordReact (I := I) S x (t : Real)])
    refine hframeDeriv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards with s
      exact (hnorm s).symm
    · exact (hnorm (t : Real)).symm
  · intro t x
    let frame := DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x
    change
      DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S t x =
        2 *
            roughLapRicciInnerInFrame
              (I := I) S (coordRoughRic (I := I) S x (nabla2Ric x))
              (coordInv (I := I) S x)
              frame t x +
          2 * DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S t x
    exact hLap t x

private def ricciHeatDataSmooth
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSmoothSolutionOn (I := I) (M := M) S D) :
    RicciHeatData (I := I) S D := by
  exact
    ricciDataAtCoord (I := I) S (coordNab2Ric (I := I) S)
      (fun x0 => hS.invEvolution x0)
      (fun x0 => hS.ricciEvolution x0)
      (fun x0 => hS.invSymm x0)
      (fun x0 => hS.ricciSymm x0)
      hS.ricciLap

theorem ricciHeatSmooth
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (_hS : IsSmoothSolutionOn (I := I) (M := M) S D) :
    RicciNormHeatEquationOn
      (D := D) (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S)
      (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciReact (I := I) S) := by
  exact ricciHeat_of_data (I := I) S (ricciHeatDataSmooth (I := I) S _hS)

end DifferentialGeometry.RicciFlow
