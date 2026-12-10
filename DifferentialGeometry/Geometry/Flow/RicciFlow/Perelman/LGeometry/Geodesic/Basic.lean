module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.ManifoldIntegralFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Regularity.Joint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Reparametrization
public import DifferentialGeometry.Geometry.Geodesic.Flow.ChartPhase
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Variational
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

section normedSpaceCompatibility

attribute [-instance] InnerProductSpace.toNormedSpace

open _root_.Bundle
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}


omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem IsLGeodesic.at
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {T : Real} {gamma : Real → M}
    {s : Set Real} (hgamma : IsLGeodesic S D T gamma s)
    {tau : Real} (htau : tau ∈ s) :
    HasLEquationAt S T gamma tau :=
  hgamma.2 tau htau

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem IsLGeodesic.pos
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {T : Real} {gamma : Real → M}
    {s : Set Real} (hgamma : IsLGeodesic S D T gamma s)
    {tau : Real} (htau : tau ∈ s) :
    0 < tau :=
  (hgamma.1 tau htau).1

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem IsLGeodesic.regular
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {T : Real} {gamma : Real → M}
    {s : Set Real} (hgamma : IsLGeodesic S D T gamma s)
    {tau : Real} (htau : tau ∈ s) :
    T - tau ∈ D.regular :=
  (hgamma.1 tau htau).2

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem IsLGeodesic.mdiffAt
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {T : Real} {gamma : Real → M}
    {s : Set Real} (hgamma : IsLGeodesic S D T gamma s)
    {tau : Real} (htau : tau ∈ s) :
    MDifferentiableAt 𝓘(Real, Real) I gamma tau :=
  (hgamma.at htau).1

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem IsLGeodesic.velocityDiffAt
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {T : Real} {gamma : Real → M}
    {s : Set Real} (hgamma : IsLGeodesic S D T gamma s)
    {tau : Real} (htau : tau ∈ s) :
    DifferentiableAt Real
      (chartRepAt (I := I) gamma
        (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) tau) tau :=
  (hgamma.at htau).2.1

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem IsLGeodesic.euler
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {T : Real} {gamma : Real → M}
    {s : Set Real} (hgamma : IsLGeodesic S D T gamma s)
    {tau : Real} (htau : tau ∈ s) (Y : TangentSpace I (gamma tau)) :
    lEulerPair S T gamma tau Y = 0 :=
  (hgamma.at htau).2.2 Y

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem IsLGeodesic.mono
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {T : Real} {gamma : Real → M}
    {s s' : Set Real} (hgamma : IsLGeodesic S D T gamma s)
    (hsub : s' ⊆ s) :
    IsLGeodesic S D T gamma s' :=
  ⟨fun tau htau => hgamma.1 tau (hsub htau),
    fun tau htau => hgamma.2 tau (hsub htau)⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
noncomputable def lRegularizedAccel
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T s : Real) (x : M)
    (A : TangentSpace I x) : TangentSpace I x :=
  let g := S.metric (T - s ^ 2)
  (2 * s ^ 2) • gradientFun (I := I) g (S.scalar (T - s ^ 2)) x -
    (4 * s) • DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x
      ((ricciTensor (I := I) g x A).toLinearMap)

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
@[simp] theorem lRegularizedAccel_zero
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x : M)
    (A : TangentSpace I x) :
    lRegularizedAccel S T 0 x A = 0 := by
  simp [lRegularizedAccel]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
noncomputable def lPhaseField
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x0 : M)
    (s : Real) (z : E × E) : E × E :=
  let x := (extChartAt I x0).symm z.1
  let A := trivFromE (I := I) x0 x z.2
  (z.2,
    -DifferentialGeometry.Geometry.Geodesic.Equation.chartChristoffelContraction
        (I := I) (S.metric (T - s ^ 2)) x0 z.2 z.2 z.1 +
      trivToE (I := I) x0 x (lRegularizedAccel S T s x A))

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
noncomputable def lPhaseCurve (x0 : M) (z : Real → E × E) : Real → M :=
  fun s => (extChartAt I x0).symm (z s).1

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E]
  [SigmaCompactSpace M] in
noncomputable def lPhaseVelocity (x0 : M) (z : Real → E × E) :
    ∀ s, TangentSpace I (lPhaseCurve (I := I) x0 z s) :=
  fun s => trivFromE (I := I) x0 (lPhaseCurve (I := I) x0 z s) (z s).2

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
@[simp] theorem lPhaseField_zero
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x0 : M)
    (z : E × E) :
    lPhaseField S T x0 0 z =
      DifferentialGeometry.Geometry.Geodesic.Flow.chartPhaseVF
        (I := I) (S.metric T) x0 z := by
  simp only [lPhaseField, pow_two, zero_mul, sub_zero, lRegularizedAccel_zero,
    map_zero, add_zero,
    DifferentialGeometry.Geometry.Geodesic.Flow.chartPhaseVF_apply]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem lPhaseField_smoothAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : Real) (x0 : M) {s : Real} {z : E × E}
    (ht : T - s ^ 2 ∈ D.regular)
    (hz : z.1 ∈ interior (extChartAt I x0).target) :
    ContDiffAt Real ∞
      (Function.uncurry (lPhaseField S T x0)) (s, z) := by
  classical
  let U : Set (Real × E) :=
    D.regular ×ˢ interior (extChartAt I x0).target
  let base : Real × (E × E) → Real × E := fun p =>
    (T - p.1 ^ 2, p.2.1)
  let christ : Real × (E × E) → E := fun p =>
    ∑ k : Fin (Module.finrank Real E),
      (∑ i : Fin (Module.finrank Real E),
        ∑ j : Fin (Module.finrank Real E),
          ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric (T - p.1 ^ 2))
              x0 i j k p.2.1 *
            chartCoord (E := E) i p.2.2 * chartCoord (E := E) j p.2.2) •
        DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k
  let gradC : Real × (E × E) → E := fun p =>
    ∑ i : Fin (Module.finrank Real E),
      (∑ j : Fin (Module.finrank Real E),
        chartInvGramOnE (I := I) (S.metric (T - p.1 ^ 2))
            x0 i j p.2.1 *
          (let x := (extChartAt I x0).symm p.2.1
           mvfderiv (I := I) (S.scalar (T - p.1 ^ 2)) x
             (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 j x))) •
        DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i
  let ricC : Real × (E × E) → E := fun p =>
    ∑ i : Fin (Module.finrank Real E),
      (∑ j : Fin (Module.finrank Real E),
        chartInvGramOnE (I := I) (S.metric (T - p.1 ^ 2))
            x0 i j p.2.1 *
          ∑ k : Fin (Module.finrank Real E),
            chartCoord (E := E) k p.2.2 *
              (let x := (extChartAt I x0).symm p.2.1
               S.ricciAt (T - p.1 ^ 2) x
                 (vec2 (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 k x)
                   (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 j x)))) •
        DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i
  let rhs : Real × (E × E) → E × E := fun p =>
    (p.2.2,
      -christ p +
        ((2 * p.1 ^ 2) • gradC p - (4 * p.1) • ricC p))
  have hbase : ContDiffAt Real ∞ base (s, z) := by
    exact (contDiffAt_const.sub (contDiffAt_fst.pow 2)).prodMk
      contDiffAt_snd.fst
  have hUopen : IsOpen U := D.regular_isOpen.prod isOpen_interior
  have hbase_mem : base (s, z) ∈ U := by
    exact ⟨ht, hz⟩
  have hinv (i j : Fin (Module.finrank Real E)) :
      ContDiffAt Real ∞
        (fun p : Real × (E × E) =>
          chartInvGramOnE (I := I) (S.metric (T - p.1 ^ 2))
            x0 i j p.2.1) (s, z) := by
    have h := (DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartInvGramOnE_contDiffOn
      (I := I) (g_fam := S.metric) hS.smoothMetric
      (J := D.regular) (fun _ h => h) x0 i j).contDiffAt
        (hUopen.mem_nhds hbase_mem)
    simpa only [base, Function.comp_def] using h.comp (s, z) hbase
  have hchrist (i j k : Fin (Module.finrank Real E)) :
      ContDiffAt Real ∞
        (fun p : Real × (E × E) =>
          ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric (T - p.1 ^ 2))
            x0 i j k p.2.1) (s, z) := by
    have h := (DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartChristoffelOnE_contDiffOn
      (I := I) (g_fam := S.metric) hS.smoothMetric
      (J := D.regular) (fun _ h => h) D.regular_isOpen.uniqueDiffOn
      x0 i j k).contDiffAt (hUopen.mem_nhds hbase_mem)
    simpa only [base, Function.comp_def] using h.comp (s, z) hbase
  have hcoord (i : Fin (Module.finrank Real E)) :
      ContDiffAt Real ∞
        (fun p : Real × (E × E) => chartCoord (E := E) i p.2.2)
        (s, z) := by
    simpa only [DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.chartCoordCLM_apply, Function.comp_def] using
      ((DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.chartCoordCLM (E := E) i).contDiff.comp
        (contDiff_snd.snd : ContDiff Real ∞
          (fun p : Real × (E × E) => p.2.2))).contDiffAt
  have hscalar (j : Fin (Module.finrank Real E)) :
      ContDiffAt Real ∞
        (fun p : Real × (E × E) =>
          let x := (extChartAt I x0).symm p.2.1
          mvfderiv (I := I) (S.scalar (T - p.1 ^ 2)) x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 j x)) (s, z) := by
    have h := (chartScalarDeriv (I := I) S hS x0 j).contDiffAt
      (hUopen.mem_nhds hbase_mem)
    simpa only [base, Function.comp_def] using h.comp (s, z) hbase
  have hric (k j : Fin (Module.finrank Real E)) :
      ContDiffAt Real ∞
        (fun p : Real × (E × E) =>
          let x := (extChartAt I x0).symm p.2.1
          S.ricciAt (T - p.1 ^ 2) x
            (vec2 (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 k x)
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 j x))) (s, z) := by
    have h := (chartRicci_joint (I := I) S hS x0 k j).contDiffAt
      (hUopen.mem_nhds hbase_mem)
    simpa only [base, Function.comp_def] using h.comp (s, z) hbase
  have hchristC : ContDiffAt Real ∞ christ (s, z) := by
    refine ContDiffAt.sum fun k _ => ?_
    refine (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((hchrist i j k).mul (hcoord i)).mul (hcoord j)).smul
        contDiffAt_const
  have hgradC : ContDiffAt Real ∞ gradC (s, z) := by
    refine ContDiffAt.sum fun i _ => ?_
    exact (ContDiffAt.sum fun j _ => (hinv i j).mul (hscalar j)).smul
      contDiffAt_const
  have hricC : ContDiffAt Real ∞ ricC (s, z) := by
    refine ContDiffAt.sum fun i _ => ?_
    refine (ContDiffAt.sum fun j _ => (hinv i j).mul
      (ContDiffAt.sum fun k _ => (hcoord k).mul (hric k j))).smul
        contDiffAt_const
  have hrhs : ContDiffAt Real ∞ rhs (s, z) := by
    have hs : ContDiffAt Real ∞ (fun p : Real × (E × E) => p.1) (s, z) :=
      contDiffAt_fst
    have hforce : ContDiffAt Real ∞
        (fun p : Real × (E × E) =>
          (2 * p.1 ^ 2) • gradC p - (4 * p.1) • ricC p) (s, z) :=
      (((contDiffAt_const (c := (2 : Real))).mul (hs.pow 2)).smul hgradC).sub
        (((contDiffAt_const (c := (4 : Real))).mul hs).smul hricC)
    exact contDiffAt_snd.snd.prodMk (hchristC.neg.add hforce)
  refine hrhs.congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ p in 𝓝 (s, z), base p ∈ U :=
    hbase.continuousAt.eventually (hUopen.mem_nhds hbase_mem)
  filter_upwards [hnear] with p hp
  let t := T - p.1 ^ 2
  let x := (extChartAt I x0).symm p.2.1
  let g := S.metric t
  let A := trivFromE (I := I) x0 x p.2.2
  have hxtarget : p.2.1 ∈ (extChartAt I x0).target := interior_subset hp.2
  have hxsrc : x ∈ (chartAt H x0).source := by
    have hxext : x ∈ (extChartAt I x0).source :=
      (extChartAt I x0).map_target hxtarget
    rwa [extChartAt_source_eq_chartAt_source (I := I)] at hxext
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) x0).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  have hchrist_eq :
      chartChristoffelContraction (I := I) g x0 p.2.2 p.2.2 p.2.1 =
        christ p := by
    rfl
  have hgrad_eq :
      trivToE (I := I) x0 x
          (gradientFun (I := I) g (S.scalar t) x) = gradC p := by
    let cv : ∀ y : M, TangentSpace I y →ₗ[Real] Real := fun y =>
      (mfderiv I 𝓘(Real, Real) (S.scalar t) y).toLinearMap
    have hsharp := trivToE_metricSharp (I := I) g x0 cv hxbase
    change trivToE (I := I) x0 x (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x (cv x)) = _
    rw [hsharp]
    simp only [gradC, cv, t, g, x, chartInvGramOnE_def,
      DifferentialGeometry.mvfderiv_real_eq_mfderiv]
    refine Finset.sum_congr rfl ?_
    intro i _
    congr 1
  have hric_comp (j : Fin (Module.finrank Real E)) :
      ricciTensor (I := I) g x A
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 j x) =
        ∑ k : Fin (Module.finrank Real E),
          chartCoord (E := E) k p.2.2 *
            S.ricciAt t x
              (vec2 (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 k x)
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 j x)) := by
    have hA : A = ∑ k : Fin (Module.finrank Real E),
        chartCoord (E := E) k p.2.2 •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 k x := by
      have hcoordA : trivToE (I := I) x0 x A = p.2.2 := by
        exact (trivializationAt E (TangentSpace (I)) (x0)).continuousLinearMapAt_symmL (R := ℝ) hxbase p.2.2
      have hrec := chartBasisVecFiber_recompose (I := I) x0 hxbase A
      rw [hcoordA] at hrec
      simpa only [chartCoord_def] using hrec
    rw [hA, map_sum, sum_apply]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [map_smul, smul_apply, smul_eq_mul]
    congr 1
    exact (metricRicciAt_apply_eq_ricciTensor (I := I) g x
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 k x)
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 j x)).symm
  have hric_eq :
      trivToE (I := I) x0 x
          (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x
            ((ricciTensor (I := I) g x A).toLinearMap)) = ricC p := by
    let cv : ∀ y : M, TangentSpace I y →ₗ[Real] Real := fun y =>
      (ricciTensor (I := I) g y
        (trivFromE (I := I) x0 y p.2.2)).toLinearMap
    have hsharp := trivToE_metricSharp (I := I) g x0 cv hxbase
    change trivToE (I := I) x0 x (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x (cv x)) = _
    rw [hsharp]
    simp only [ricC, cv, t, g, x, chartInvGramOnE_def]
    refine Finset.sum_congr rfl ?_
    intro i _
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    change chartInvGramMatrix (I := I) g x0 x i j *
        ricciTensor (I := I) g x A
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 j x) =
      chartInvGramMatrix (I := I) g x0 x i j *
        ∑ k : Fin (Module.finrank Real E),
          chartCoord (E := E) k p.2.2 *
            S.ricciAt t x
              (vec2 (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 k x)
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x0 j x))
    rw [hric_comp j]
  have haccel_eq :
      trivToE (I := I) x0 x (lRegularizedAccel S T p.1 x A) =
        (2 * p.1 ^ 2) • gradC p - (4 * p.1) • ricC p := by
    change trivToE (I := I) x0 x
      ((2 * p.1 ^ 2) • gradientFun (I := I) g (S.scalar t) x -
        (4 * p.1) • DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x
          ((ricciTensor (I := I) g x A).toLinearMap)) = _
    rw [map_sub, map_smul, map_smul, hgrad_eq, hric_eq]
  change lPhaseField S T x0 p.1 p.2 = rhs p
  simp only [lPhaseField, rhs]
  apply Prod.ext
  · rfl
  change
    -chartChristoffelContraction (I := I)
        (S.metric (T - p.1 ^ 2)) x0 p.2.2 p.2.2 p.2.1 +
        trivToE (I := I) x0 x (lRegularizedAccel S T p.1 x A) =
      -christ p + ((2 * p.1 ^ 2) • gradC p - (4 * p.1) • ricC p)
  rw [show chartChristoffelContraction (I := I)
      (S.metric (T - p.1 ^ 2)) x0 p.2.2 p.2.2 p.2.1 = christ p by
        simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, t, g] using hchrist_eq]
  rw [haccel_eq]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem exists_lPhaseCurve
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : Real) (x0 : M) (z0 : E × E)
    (hT : T ∈ D.regular)
    (hz : z0.1 ∈ interior (extChartAt I x0).target) :
    ∃ c : Real → Real × (E × E),
      c 0 = (0, z0) ∧
        IsMIntegralCurveAt (I := (modelWithCornersSelf Real (Real × (E × E)))) c
          (fun p : Real × (E × E) =>
            (tangentSpaceModelContinuousLinearEquiv
              (I := modelWithCornersSelf Real (Real × (E × E))) p).symm
              ((1 : Real), lPhaseField S T x0 p.1 p.2)) 0 := by
  let : CompleteSpace E := FiniteDimensional.completeSpace Real E
  let vf0 : Real × (E × E) → Real × (E × E) := fun p =>
    ((1 : Real), lPhaseField S T x0 p.1 p.2)
  let vf : (p : Real × (E × E)) →
      TangentSpace (modelWithCornersSelf Real (Real × (E × E))) p := fun p =>
    (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real (Real × (E × E))) p).symm (vf0 p)
  have hphase : ContDiffAt Real 1
      (Function.uncurry (lPhaseField S T x0)) (0, z0) := by
    exact (lPhaseField_smoothAt S hS T x0
      (by simpa using hT) hz).of_le (by norm_num)
  have hvf : ContDiffAt Real 1 vf0 (0, z0) := by
    exact contDiffAt_const.prodMk hphase
  have hsection :
      ContMDiffAt (modelWithCornersSelf Real (Real × (E × E)))
        ((modelWithCornersSelf Real (Real × (E × E))).prod (modelWithCornersSelf Real (Real × (E × E)))) 1
        (fun p : Real × (E × E) =>
          (⟨p, vf p⟩ : TangentBundle (modelWithCornersSelf Real (Real × (E × E)))
            (Real × (E × E)))) (0, z0) := by
    rw [Bundle.contMDiffAt_section_iff]
    simpa only [vf, tangentSpaceModelContinuousLinearEquiv_symm_apply,
      trivializationAt_model_space_apply] using hvf.contMDiffAt
  exact exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
    (v := vf) (x₀ := (0, z0)) (t₀ := (0 : Real)) hsection

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem exists_lPhaseSolution
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : Real) (x0 : M) (z0 : E × E)
    (hT : T ∈ D.regular)
    (hz : z0.1 ∈ interior (extChartAt I x0).target) :
    ∃ (epsilon : Real) (_ : 0 < epsilon) (z : Real → E × E),
      z 0 = z0 ∧
        ∀ s ∈ Set.Ioo (-epsilon) epsilon,
          HasDerivAt z (lPhaseField S T x0 s (z s)) s := by
  let X : Real → ∀ z : E × E,
      TangentSpace (modelWithCornersSelf Real (E × E)) z := fun s z =>
    (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real (E × E)) z).symm
      (lPhaseField S T x0 s z)
  obtain ⟨c, hc0, hcurve⟩ := exists_lPhaseCurve S hS T x0 z0 hT hz
  rw [IsMIntegralCurveAt, Filter.eventually_iff_exists_mem] at hcurve
  obtain ⟨U, hU, hcurveU⟩ := hcurve
  have hcurveX : ∀ s ∈ U,
      HasMFDerivAt (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real (E × E))) c s
        ((1 : Real →L[Real] Real).smulRight
          (DifferentialGeometry.Analysis.ODE.autonomizedFlowVF X (c s))) := by
    intro s hs
    refine (hcurveU s hs).congr_mfderiv ?_
    congr 1
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨epsilon, hepsilon, hball⟩ := hU
  refine ⟨epsilon, hepsilon, fun s => (c s).2, ?_, ?_⟩
  · change (c 0).2 = z0
    rw [hc0]
  · intro s hs
    have hsU : s ∈ U := by
      apply hball
      rw [Real.ball_eq_Ioo]
      constructor
      · simpa using hs.1
      · simpa using hs.2
    have hcderiv :
        HasMFDerivAt 𝓘(Real, Real)
          ((modelWithCornersSelf Real Real).prod (modelWithCornersSelf Real (E × E))) c s
          ((1 : Real →L[Real] Real).smulRight
            (DifferentialGeometry.Analysis.ODE.autonomizedFlowVF X (c s))) := by
      exact hcurveX s hsU
    have hzero : (0 : Real) ∈ Set.Ioo (-epsilon) epsilon := by
      constructor <;> simpa using hepsilon
    have htime : ∀ r ∈ Set.Ioo (-epsilon) epsilon, (c r).1 = r := by
      apply DifferentialGeometry.Analysis.ODE.hasDerivAt_one_eq_self_on_Ioo
        (fun r => (c r).1) hzero
      · intro r hr
        have hrU : r ∈ U := by
          apply hball
          rw [Real.ball_eq_Ioo]
          constructor
          · simpa using hr.1
          · simpa using hr.2
        apply DifferentialGeometry.Analysis.ODE.autonomizedFlow_fst_hasDerivAt
          (I := (modelWithCornersSelf Real (E × E))) X c r
        exact hcurveX r hrU
      · rw [hc0]
    have hsnd :=
      DifferentialGeometry.Analysis.ODE.autonomizedFlow_snd_hasMFDerivAt
        (I := (modelWithCornersSelf Real (E × E))) X c s hcderiv
    rw [htime s hs] at hsnd
    have hsnd' := hasMFDerivAt_iff_hasFDerivAt.mp hsnd
    change HasFDerivAt (fun s => (c s).2)
      (ContinuousLinearMap.toSpanSingleton Real
        (lPhaseField S T x0 s (c s).2)) s
    refine hsnd'.congr_fderiv ?_
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    congr 1

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem lPhaseSolution_unique_at
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : Real) (x0 : M) (s0 : Real) (z0 : E × E)
    (hT : T - s0 ^ 2 ∈ D.regular)
    (hz : z0.1 ∈ interior (extChartAt I x0).target)
    {z z' : Real → E × E}
    (hz0 : z s0 = z0) (hz0' : z' s0 = z0)
    (hzsol : ∀ᶠ s in 𝓝 s0,
      HasDerivAt z (lPhaseField S T x0 s (z s)) s)
    (hzsol' : ∀ᶠ s in 𝓝 s0,
      HasDerivAt z' (lPhaseField S T x0 s (z' s)) s) :
    z =ᶠ[𝓝 s0] z' := by
  let vf0 : Real × (E × E) → Real × (E × E) := fun p =>
    ((1 : Real), lPhaseField S T x0 p.1 p.2)
  let vf : (p : Real × (E × E)) →
      TangentSpace (modelWithCornersSelf Real (Real × (E × E))) p := fun p =>
    (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real (Real × (E × E))) p).symm (vf0 p)
  have hphase : ContDiffAt Real 1
      (Function.uncurry (lPhaseField S T x0)) (s0, z0) := by
    exact (lPhaseField_smoothAt S hS T x0
      hT hz).of_le (by norm_num)
  have hvf : ContDiffAt Real 1 vf0 (s0, z0) := by
    exact contDiffAt_const.prodMk hphase
  have hsection :
      ContMDiffAt (modelWithCornersSelf Real (Real × (E × E)))
        ((modelWithCornersSelf Real (Real × (E × E))).prod (modelWithCornersSelf Real (Real × (E × E)))) 1
        (fun p : Real × (E × E) =>
          (⟨p, vf p⟩ : TangentBundle (modelWithCornersSelf Real (Real × (E × E)))
        (Real × (E × E)))) (s0, z0) := by
    rw [Bundle.contMDiffAt_section_iff]
    simpa only [vf, tangentSpaceModelContinuousLinearEquiv_symm_apply,
      trivializationAt_model_space_apply] using hvf.contMDiffAt
  let c : Real → Real × (E × E) := fun s => (s, z s)
  let c' : Real → Real × (E × E) := fun s => (s, z' s)
  have hc : IsMIntegralCurveAt
      (I := (modelWithCornersSelf Real (Real × (E × E)))) c vf s0 := by
    filter_upwards [hzsol] with s hs
    have h := (hasDerivAt_id s).prodMk hs |>.hasFDerivAt.hasMFDerivAt
    refine h.congr_mfderiv ?_
    rw [← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    congr 1
  have hc' : IsMIntegralCurveAt
      (I := (modelWithCornersSelf Real (Real × (E × E)))) c' vf s0 := by
    filter_upwards [hzsol'] with s hs
    have h := (hasDerivAt_id s).prodMk hs |>.hasFDerivAt.hasMFDerivAt
    refine h.congr_mfderiv ?_
    rw [← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    congr 1
  have hc0 : c s0 = c' s0 := by
    simp only [c, c', hz0, hz0']
  have hcseed : c s0 = (s0, z0) := by
    simp only [c, hz0]
  have hsection_c :
      ContMDiffAt (modelWithCornersSelf Real (Real × (E × E)))
        ((modelWithCornersSelf Real (Real × (E × E))).prod (modelWithCornersSelf Real (Real × (E × E)))) 1
        (fun p : Real × (E × E) =>
          (⟨p, vf p⟩ : TangentBundle (modelWithCornersSelf Real (Real × (E × E)))
        (Real × (E × E)))) (c s0) := by
    rw [hcseed]
    exact hsection
  have heq :=
    isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (I := (modelWithCornersSelf Real (Real × (E × E)))) hsection_c hc hc' hc0
  filter_upwards [heq] with s hs
  exact congrArg Prod.snd hs

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [FiniteDimensional Real E] [T2Space M] [SigmaCompactSpace M] in
theorem lPhaseCurve_mdiff
    (x0 : M) (z : Real → E × E) (s : Real)
    (hz : DifferentiableAt Real (fun r : Real => (z r).1) s)
    (hpos : (z s).1 ∈ interior (extChartAt I x0).target) :
    MDifferentiableAt 𝓘(Real, Real) I
      (lPhaseCurve (I := I) x0 z) s := by
  have hsymm :=
    (contMDiffOn_extChartAt_symm (I := I) (n := (1 : Nat)) x0).contMDiffAt
      ((isOpen_extChartAt_target (I := I) x0).mem_nhds (interior_subset hpos))
  exact (hsymm.mdifferentiableAt (by norm_num)).comp s
    (mdifferentiableAt_iff_differentiableAt.mpr hz)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [FiniteDimensional Real E] [T2Space M] [SigmaCompactSpace M] in
theorem lPhase_velocity
    (x0 : M) (z : Real → E × E) (s : Real)
    (hz : HasDerivAt (fun r : Real => (z r).1) (z s).2 s)
    (hpos : (z s).1 ∈ interior (extChartAt I x0).target) :
    DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (lPhaseCurve (I := I) x0 z) s =
      lPhaseVelocity (I := I) x0 z s := by
  let alpha : Real → M := lPhaseCurve (I := I) x0 z
  let q : Real → E := fun r => (z r).1
  have hq : HasDerivAt q (z s).2 s := by
    simpa only [q] using hz
  have htarget : ∀ᶠ r in 𝓝 s, q r ∈ (extChartAt I x0).target :=
    hq.continuousAt.eventually
      ((isOpen_extChartAt_target (I := I) x0).mem_nhds (interior_subset hpos))
  have hsource : alpha s ∈ (chartAt H x0).source := by
    have hext : alpha s ∈ (extChartAt I x0).source := by
      exact (extChartAt I x0).map_target (interior_subset hpos)
    rwa [extChartAt_source_eq_chartAt_source (I := I)] at hext
  have halpha : MDifferentiableAt 𝓘(Real, Real) I alpha s := by
    simpa only [alpha] using
      lPhaseCurve_mdiff (I := I) x0 z s hq.differentiableAt hpos
  have hbridge :=
    DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.raw_mfderiv_eq_symmL_apply_fderiv_of_mdifferentiableAt
      (I := I) (M := M) halpha x0 hsource
  change ((mfderiv 𝓘(Real, Real) I alpha s : Real →L[Real] _) (1 : Real) : E) = _
  rw [hbridge]
  change trivFromE (I := I) x0 (alpha s)
      (fderiv Real ((extChartAt I x0) ∘ alpha) s (1 : Real)) =
    trivFromE (I := I) x0 (alpha s) (z s).2
  congr 1
  have heq : (extChartAt I x0) ∘ alpha =ᶠ[𝓝 s] q := by
    filter_upwards [htarget] with r hr
    simp only [Function.comp_apply, alpha, lPhaseCurve, q]
    exact (extChartAt I x0).right_inv hr
  rw [fderiv_apply_one_eq_deriv, heq.deriv_eq, hq.deriv]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [FiniteDimensional Real E] [T2Space M] [SigmaCompactSpace M] in
theorem lPhaseVelocity_diff
    (x0 : M) (z : Real → E × E) (s : Real)
    (hq : DifferentiableAt Real (fun r : Real => (z r).1) s)
    (hv : DifferentiableAt Real (fun r : Real => (z r).2) s)
    (hpos : (z s).1 ∈ interior (extChartAt I x0).target) :
    DifferentiableAt Real
      (chartRepAt (I := I) (lPhaseCurve (I := I) x0 z)
        (lPhaseVelocity (I := I) x0 z) s) s := by
  let alpha : Real → M := lPhaseCurve (I := I) x0 z
  let A : ∀ r, TangentSpace I (alpha r) := lPhaseVelocity (I := I) x0 z
  let q : Real → E := fun r => (z r).1
  let v : Real → E := fun r => (z r).2
  have htarget : ∀ᶠ r in 𝓝 s, q r ∈ (extChartAt I x0).target :=
    hq.continuousAt.eventually
      ((isOpen_extChartAt_target (I := I) x0).mem_nhds (interior_subset hpos))
  have hsource : alpha s ∈ (chartAt H x0).source := by
    have hext : alpha s ∈ (extChartAt I x0).source := by
      exact (extChartAt I x0).map_target (interior_subset hpos)
    rwa [extChartAt_source_eq_chartAt_source (I := I)] at hext
  have halpha : MDifferentiableAt 𝓘(Real, Real) I alpha s := by
    simpa only [alpha] using lPhaseCurve_mdiff (I := I) x0 z s hq hpos
  have hrep_eq :
      chartRepAtBase (I := I) x0 alpha A =ᶠ[𝓝 s] v := by
    filter_upwards [htarget] with r hr
    have hrsrc : alpha r ∈ (chartAt H x0).source := by
      have hrext : alpha r ∈ (extChartAt I x0).source := by
        exact (extChartAt I x0).map_target hr
      rwa [extChartAt_source_eq_chartAt_source (I := I)] at hrext
    have hrbase :
        alpha r ∈ (trivializationAt E (TangentSpace I) x0).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hrsrc
    simp only [chartRepAtBase_apply, A, lPhaseVelocity, v]
    exact (trivializationAt E (TangentSpace (I)) (x0)).continuousLinearMapAt_symmL (R := ℝ) hrbase (z r).2
  have hrep_diff :
      DifferentiableAt Real (chartRepAtBase (I := I) x0 alpha A) s :=
    hv.congr_of_eventuallyEq hrep_eq
  simpa only [alpha, A] using
    ParallelTransport.Derivative.chartRep_diff_base (I := I) alpha A s x0 halpha hsource hrep_diff

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lPhase_accel
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : Real) (x0 : M) (z : Real → E × E) (s : Real)
    (hz : HasDerivAt z (lPhaseField S T x0 s (z s)) s)
    (hpos : (z s).1 ∈ interior (extChartAt I x0).target) :
    covDerivAlong (I := I) (S.metric (T - s ^ 2))
        (lPhaseCurve (I := I) x0 z) (lPhaseVelocity (I := I) x0 z) s =
      lRegularizedAccel S T s (lPhaseCurve (I := I) x0 z s)
        (lPhaseVelocity (I := I) x0 z s) := by
  let alpha : Real → M := lPhaseCurve (I := I) x0 z
  let A : ∀ r, TangentSpace I (alpha r) := lPhaseVelocity (I := I) x0 z
  let q : Real → E := fun r => (z r).1
  let v : Real → E := fun r => (z r).2
  let g := S.metric (T - s ^ 2)
  have hq : HasDerivAt q (z s).2 s := by
    have h := hasFDerivAt_fst.comp_hasDerivAt s hz
    simpa [q, lPhaseField, Function.comp_def] using h
  have hv : HasDerivAt v (lPhaseField S T x0 s (z s)).2 s := by
    simpa [v, Function.comp_def] using hasFDerivAt_snd.comp_hasDerivAt s hz
  have htarget : ∀ᶠ r in 𝓝 s, q r ∈ (extChartAt I x0).target :=
    hq.continuousAt.eventually
      ((isOpen_extChartAt_target (I := I) x0).mem_nhds (interior_subset hpos))
  have hsource : alpha s ∈ (chartAt H x0).source := by
    have hext : alpha s ∈ (extChartAt I x0).source := by
      exact (extChartAt I x0).map_target (interior_subset hpos)
    rwa [extChartAt_source_eq_chartAt_source (I := I)] at hext
  have hbase :
      alpha s ∈ (trivializationAt E (TangentSpace I) x0).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hsource
  have halpha : MDifferentiableAt 𝓘(Real, Real) I alpha s := by
    have hsymm :=
      (contMDiffOn_extChartAt_symm (I := I) (n := (1 : Nat)) x0).contMDiffAt
        ((isOpen_extChartAt_target (I := I) x0).mem_nhds (interior_subset hpos))
    exact (hsymm.mdifferentiableAt (by norm_num)).comp s
      (mdifferentiableAt_iff_differentiableAt.mpr hq.differentiableAt)
  have hcurve_eq : chartCurve (I := I) x0 alpha =ᶠ[𝓝 s] q := by
    filter_upwards [htarget] with r hr
    simp only [chartCurve, alpha, lPhaseCurve, q]
    exact (extChartAt I x0).right_inv hr
  have hrep_eq :
      chartRepAtBase (I := I) x0 alpha A =ᶠ[𝓝 s] v := by
    filter_upwards [htarget] with r hr
    have hrsrc : alpha r ∈ (chartAt H x0).source := by
      have hrext : alpha r ∈ (extChartAt I x0).source := by
        exact (extChartAt I x0).map_target hr
      rwa [extChartAt_source_eq_chartAt_source (I := I)] at hrext
    have hrbase :
        alpha r ∈ (trivializationAt E (TangentSpace I) x0).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hrsrc
    simp only [chartRepAtBase_apply, A, lPhaseVelocity, v]
    exact (trivializationAt E (TangentSpace (I)) (x0)).continuousLinearMapAt_symmL (R := ℝ) hrbase (z r).2
  have hrep_diff :
      DifferentiableAt Real (chartRepAtBase (I := I) x0 alpha A) s :=
    hv.differentiableAt.congr_of_eventuallyEq hrep_eq
  have hA_diff :
      DifferentiableAt Real (chartRepAt (I := I) alpha A s) s :=
    by
      simpa only [alpha, A] using lPhaseVelocity_diff (I := I) x0 z s
        hq.differentiableAt hv.differentiableAt hpos
  have hcurve_deriv :
      deriv (chartCurve (I := I) x0 alpha) s = (z s).2 := by
    rw [hcurve_eq.deriv_eq, hq.deriv]
  have hrep_deriv :
      deriv (chartRepAtBase (I := I) x0 alpha A) s =
        (lPhaseField S T x0 s (z s)).2 := by
    rw [hrep_eq.deriv_eq, hv.deriv]
  have hcurve_s : chartCurve (I := I) x0 alpha s = (z s).1 :=
    hcurve_eq.eq_of_nhds
  have hrep_s : chartRepAtBase (I := I) x0 alpha A s = (z s).2 :=
    hrep_eq.eq_of_nhds
  have hchart :
      chartCovDerivAlong (I := I) g x0 alpha
          (chartRepAtBase (I := I) x0 alpha A) s =
        trivToE (I := I) x0 (alpha s)
          (lRegularizedAccel S T s (alpha s) (A s)) := by
    rw [ParallelTransport.chartCovDerivAlong_def, hrep_deriv, hcurve_deriv, hrep_s, hcurve_s]
    simp only [lPhaseField, alpha, A, lPhaseCurve, lPhaseVelocity, g]
    abel
  have hinv :=
    ParallelTransport.Derivative.covDeriv_chartAt (I := I) g alpha A s x0 halpha hsource hA_diff
  calc
    covDerivAlong (I := I) g alpha A s =
        trivFromE (I := I) x0 (alpha s)
          (chartCovDerivAlong (I := I) g x0 alpha
            (chartRepAtBase (I := I) x0 alpha A) s) := by
              exact hinv.symm
    _ = trivFromE (I := I) x0 (alpha s)
          (trivToE (I := I) x0 (alpha s)
            (lRegularizedAccel S T s (alpha s) (A s))) := by rw [hchart]
    _ = lRegularizedAccel S T s (alpha s) (A s) :=
      (trivializationAt E (TangentSpace (I)) (x0)).symmL_continuousLinearMapAt (R := ℝ) hbase _

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRegularizedCurve_phase
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : Real) (x0 : M) (gamma : Real → M) (s : Real)
    (hgamma : MDifferentiableAt 𝓘(Real, Real) I gamma s)
    (hsrc : gamma s ∈ (chartAt H x0).source)
    (hvel : DifferentiableAt Real
      (chartRepAt (I := I) gamma
        (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) s) s)
    (hacc : covDerivAlong (I := I) (S.metric (T - s ^ 2)) gamma
        (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) s =
      lRegularizedAccel S T s (gamma s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s)) :
    HasDerivAt
      (fun r : Real =>
        (chartCurve (I := I) x0 gamma r,
          chartRepAtBase (I := I) x0 gamma
            (fun u : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma u) r))
      (lPhaseField S T x0 s
        (chartCurve (I := I) x0 gamma s,
          chartRepAtBase (I := I) x0 gamma
            (fun u : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma u) s)) s := by
  let X : ∀ r, TangentSpace I (gamma r) :=
    fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r
  let q : Real → E := chartCurve (I := I) x0 gamma
  let v : Real → E := chartRepAtBase (I := I) x0 gamma X
  let g := S.metric (T - s ^ 2)
  have hqdiff : DifferentiableAt Real q s := by
    have hcomp := (mdifferentiableAt_extChartAt (I := I) hsrc).comp s hgamma
    rw [mdifferentiableAt_iff_differentiableAt] at hcomp
    change DifferentiableAt Real ((extChartAt I x0) ∘ gamma) s
    exact hcomp
  have hvdiff : DifferentiableAt Real v s := by
    simpa only [v, X] using
      ParallelTransport.Derivative.chartRep_base_diff (I := I) gamma X s x0 hgamma hsrc hvel
  have hqcoord : deriv q s = v s := by
    have hcoord :=
      DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (I := I) (M := M) hgamma x0 hsrc
    rw [fderiv_apply_one_eq_deriv] at hcoord
    change deriv ((extChartAt I x0) ∘ gamma) s =
      trivToE (I := I) x0 (gamma s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s)
    exact hcoord.symm
  have hbase :
      gamma s ∈ (trivializationAt E (TangentSpace I) x0).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hsrc
  have hcovcoord :
      chartCovDerivAlong (I := I) g x0 gamma v s =
        trivToE (I := I) x0 (gamma s)
          (lRegularizedAccel S T s (gamma s) (X s)) := by
    have hinv := ParallelTransport.Derivative.covDeriv_chartAt (I := I) g gamma X s x0
      hgamma hsrc hvel
    have hcoord := congrArg
      (fun A : TangentSpace I (gamma s) => trivToE (I := I) x0 (gamma s) A)
      hinv
    change trivToE (I := I) x0 (gamma s)
        (trivFromE (I := I) x0 (gamma s)
          (chartCovDerivAlong (I := I) g x0 gamma
            (chartRepAtBase (I := I) x0 gamma X) s)) =
      trivToE (I := I) x0 (gamma s)
        (covDerivAlong (I := I) g gamma X s) at hcoord
    rw [(trivializationAt E (TangentSpace (I)) (x0)).continuousLinearMapAt_symmL (R := ℝ) hbase] at hcoord
    rw [hacc] at hcoord
    simpa only [v, X] using hcoord
  have hvcoord : deriv v s =
      -chartChristoffelContraction (I := I) g x0 (v s) (v s) (q s) +
        trivToE (I := I) x0 (gamma s)
          (lRegularizedAccel S T s (gamma s) (X s)) := by
    rw [ParallelTransport.chartCovDerivAlong_def, hqcoord] at hcovcoord
    rw [← hcovcoord]
    abel
  have hqderiv : HasDerivAt q (v s) s :=
    hqdiff.hasDerivAt.congr_deriv hqcoord
  have hvderiv : HasDerivAt v
      (-chartChristoffelContraction (I := I) g x0 (v s) (v s) (q s) +
        trivToE (I := I) x0 (gamma s)
          (lRegularizedAccel S T s (gamma s) (X s))) s :=
    hvdiff.hasDerivAt.congr_deriv hvcoord
  have hleft : (extChartAt I x0).symm (q s) = gamma s := by
    simpa only [q, chartCurve] using (extChartAt I x0).left_inv
      (by rwa [extChartAt_source_eq_chartAt_source (I := I)])
  have hround : trivFromE (I := I) x0 (gamma s) (v s) = X s := by
    simpa only [v, chartRepAtBase_apply] using
      (trivializationAt E (TangentSpace (I)) (x0)).symmL_continuousLinearMapAt (R := ℝ) hbase (X s)
  have hpair := hqderiv.prodMk hvderiv
  have hphase :
      (v s,
        -chartChristoffelContraction (I := I) g x0 (v s) (v s) (q s) +
          trivToE (I := I) x0 (gamma s)
            (lRegularizedAccel S T s (gamma s) (X s))) =
        lPhaseField S T x0 s (q s, v s) := by
    simp only [lPhaseField]
    rw [hleft, hround]
  simpa only [q, v, X] using hpair.congr_deriv hphase

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_lRegularizedCurve
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : Real) (x : M) (Z : TangentSpace I x)
    (hT : T ∈ D.regular) :
    ∃ (epsilon : Real) (_ : 0 < epsilon) (alpha : Real → M),
      alpha 0 = x ∧
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha 0 = 2 • Z ∧
        ∀ s ∈ Set.Ioo (-epsilon) epsilon,
          T - s ^ 2 ∈ D.regular ∧
            MDifferentiableAt 𝓘(Real, Real) I alpha s ∧
            DifferentiableAt Real
              (chartRepAt (I := I) alpha
                (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) s) s ∧
            covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha
                (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) s =
              lRegularizedAccel S T s (alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) := by
  let z0 : E × E :=
    (extChartAt I x x, trivToE (I := I) x x (2 • Z))
  have hz0pos : z0.1 ∈ interior (extChartAt I x).target := by
    apply mem_interior_iff_mem_nhds.mpr
    simpa only [z0] using extChartAt_target_mem_nhds (I := I) x
  obtain ⟨epsilon0, hepsilon0, z, hz0, hsol⟩ :=
    exists_lPhaseSolution S hS T x z0 hT hz0pos
  have hzero0 : (0 : Real) ∈ Set.Ioo (-epsilon0) epsilon0 := by
    constructor <;> simpa using hepsilon0
  have hzder0 := hsol 0 hzero0
  have hpos0 : (z 0).1 ∈ interior (extChartAt I x).target := by
    rw [hz0]
    exact hz0pos
  have hinterval : ∀ᶠ s in 𝓝 (0 : Real),
      s ∈ Set.Ioo (-epsilon0) epsilon0 :=
    isOpen_Ioo.mem_nhds hzero0
  have hpos : ∀ᶠ s in 𝓝 (0 : Real),
      (z s).1 ∈ interior (extChartAt I x).target :=
    hzder0.continuousAt.fst.eventually (isOpen_interior.mem_nhds hpos0)
  have htime : ContinuousAt (fun s : Real => T - s ^ 2) 0 :=
    continuousAt_const.sub (continuousAt_id.pow 2)
  have hreg0 : T - (0 : Real) ^ 2 ∈ D.regular := by
    simpa using hT
  have hreg : ∀ᶠ s in 𝓝 (0 : Real), T - s ^ 2 ∈ D.regular :=
    htime.eventually (D.regular_isOpen.mem_nhds hreg0)
  have hgood : ∀ᶠ s in 𝓝 (0 : Real),
      s ∈ Set.Ioo (-epsilon0) epsilon0 ∧
        (z s).1 ∈ interior (extChartAt I x).target ∧
        T - s ^ 2 ∈ D.regular := by
    filter_upwards [hinterval, hpos, hreg] with s hs hsp hsr
    exact ⟨hs, hsp, hsr⟩
  obtain ⟨epsilon, hepsilon, hsmall⟩ :=
    Metric.eventually_nhds_iff.mp hgood
  let alpha : Real → M := lPhaseCurve (I := I) x z
  let A : ∀ s, TangentSpace I (alpha s) := lPhaseVelocity (I := I) x z
  have hdata : ∀ s ∈ Set.Ioo (-epsilon) epsilon,
      s ∈ Set.Ioo (-epsilon0) epsilon0 ∧
        (z s).1 ∈ interior (extChartAt I x).target ∧
        T - s ^ 2 ∈ D.regular := by
    intro s hs
    apply hsmall
    simpa only [Real.dist_eq, sub_zero] using (abs_lt.mpr hs)
  have hvel : Set.EqOn (fun s => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) A
      (Set.Ioo (-epsilon) epsilon) := by
    intro s hs
    have hsdata := hdata s hs
    have hzs := hsol s hsdata.1
    have hq : HasDerivAt (fun r : Real => (z r).1) (z s).2 s := by
      have h := hasFDerivAt_fst.comp_hasDerivAt s hzs
      simpa [lPhaseField, Function.comp_def] using h
    exact lPhase_velocity (I := I) x z s hq hsdata.2.1
  have hzero : (0 : Real) ∈ Set.Ioo (-epsilon) epsilon := by
    constructor <;> simpa using hepsilon
  have halpha0 : alpha 0 = x := by
    simp only [alpha, lPhaseCurve, hz0, z0]
    exact (extChartAt I x).left_inv (mem_extChartAt_source (I := I) x)
  refine ⟨epsilon, hepsilon, alpha, halpha0, ?_, ?_⟩
  · have hvel0 : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha 0 = A 0 := hvel hzero
    rw [hvel0]
    change trivFromE (I := I) x (alpha 0) (z 0).2 = 2 • Z
    rw [halpha0, hz0]
    simp only [z0]
    exact (trivializationAt E (TangentSpace (I)) (x)).symmL_continuousLinearMapAt (R := ℝ)
      (FiberBundle.mem_baseSet_trivializationAt' x) (2 • Z)
  · intro s hs
    have hsdata := hdata s hs
    have hzs := hsol s hsdata.1
    have hq : HasDerivAt (fun r : Real => (z r).1) (z s).2 s := by
      have h := hasFDerivAt_fst.comp_hasDerivAt s hzs
      simpa [lPhaseField, Function.comp_def] using h
    have hv : HasDerivAt (fun r : Real => (z r).2)
        (lPhaseField S T x s (z s)).2 s := by
      simpa [Function.comp_def] using
        hasFDerivAt_snd.comp_hasDerivAt s hzs
    have hfield : (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) =ᶠ[𝓝 s] A :=
      hvel.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
    have halpha : MDifferentiableAt 𝓘(Real, Real) I alpha s := by
      simpa only [alpha] using
        lPhaseCurve_mdiff (I := I) x z s hq.differentiableAt hsdata.2.1
    have hAdiff : DifferentiableAt Real
        (chartRepAt (I := I) alpha A s) s := by
      simpa only [alpha, A] using lPhaseVelocity_diff (I := I) x z s
        hq.differentiableAt hv.differentiableAt hsdata.2.1
    have hveldiff : DifferentiableAt Real
        (chartRepAt (I := I) alpha
          (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) s) s :=
      hAdiff.congr_of_eventuallyEq
        (chartRepAt_eventuallyEq_of_eventuallyEq (I := I) alpha hfield)
    refine ⟨hsdata.2.2, halpha, hveldiff, ?_⟩
    calc
      covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha
          (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) s =
        covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha A s :=
          covDerivAlong_congr_of_eventuallyEq
            (I := I) (S.metric (T - s ^ 2)) alpha hfield
      _ = lRegularizedAccel S T s (alpha s) (A s) := by
        simpa only [alpha, A] using
          lPhase_accel S T x z s hzs hsdata.2.1
      _ = lRegularizedAccel S T s (alpha s)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) := by
        rw [hfield.eq_of_nhds]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRegularizedCurve_unique_at
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T s0 : Real) (hT : T - s0 ^ 2 ∈ D.regular)
    {gamma eta : Real → M}
    (hpos0 : gamma s0 = eta s0)
    (hvel0 : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s0 = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) eta s0)
    (hgamma : ∀ᶠ s in 𝓝 s0,
      MDifferentiableAt 𝓘(Real, Real) I gamma s ∧
        DifferentiableAt Real
          (chartRepAt (I := I) gamma
            (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) s) s ∧
        covDerivAlong (I := I) (S.metric (T - s ^ 2)) gamma
            (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) s =
          lRegularizedAccel S T s (gamma s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s))
    (heta : ∀ᶠ s in 𝓝 s0,
      MDifferentiableAt 𝓘(Real, Real) I eta s ∧
        DifferentiableAt Real
          (chartRepAt (I := I) eta
            (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) eta r) s) s ∧
        covDerivAlong (I := I) (S.metric (T - s ^ 2)) eta
            (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) eta r) s =
          lRegularizedAccel S T s (eta s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) eta s)) :
    gamma =ᶠ[𝓝 s0] eta := by
  let x := gamma s0
  let Xgamma : ∀ s, TangentSpace I (gamma s) :=
    fun s => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s
  let Xeta : ∀ s, TangentSpace I (eta s) :=
    fun s => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) eta s
  let z0 : E × E :=
    (extChartAt I x x, trivToE (I := I) x x (Xgamma s0))
  let zgamma : Real → E × E := fun s =>
    (chartCurve (I := I) x gamma s,
      chartRepAtBase (I := I) x gamma Xgamma s)
  let zeta : Real → E × E := fun s =>
    (chartCurve (I := I) x eta s,
      chartRepAtBase (I := I) x eta Xeta s)
  have hz0pos : z0.1 ∈ interior (extChartAt I x).target := by
    apply mem_interior_iff_mem_nhds.mpr
    simpa only [z0] using extChartAt_target_mem_nhds (I := I) x
  have hzgamma0 : zgamma s0 = z0 := by
    rfl
  have hzeta0 : zeta s0 = z0 := by
    change
      (extChartAt I x (eta s0),
        trivToE (I := I) x (eta s0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) eta s0)) =
      (extChartAt I x x,
        trivToE (I := I) x x (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s0))
    rw [← hpos0, ← hvel0]
  have hgamma0 := hgamma.self_of_nhds
  have heta0 := heta.self_of_nhds
  have hgamma_source : ∀ᶠ s in 𝓝 s0,
      gamma s ∈ (chartAt H x).source :=
    hgamma0.1.continuousAt.eventually
      ((chartAt H x).open_source.mem_nhds (by
        exact mem_chart_source H (gamma s0)))
  have heta_source : ∀ᶠ s in 𝓝 s0,
      eta s ∈ (chartAt H x).source :=
    heta0.1.continuousAt.eventually
      ((chartAt H x).open_source.mem_nhds (by
        rw [← hpos0]
        exact mem_chart_source H (gamma s0)))
  have hzgamma : ∀ᶠ s in 𝓝 s0,
      HasDerivAt zgamma (lPhaseField S T x s (zgamma s)) s := by
    filter_upwards [hgamma, hgamma_source] with s hs hsrc
    simpa only [zgamma, Xgamma] using
      lRegularizedCurve_phase S T x gamma s hs.1 hsrc hs.2.1 hs.2.2
  have hzeta : ∀ᶠ s in 𝓝 s0,
      HasDerivAt zeta (lPhaseField S T x s (zeta s)) s := by
    filter_upwards [heta, heta_source] with s hs hsrc
    simpa only [zeta, Xeta] using
      lRegularizedCurve_phase S T x eta s hs.1 hsrc hs.2.1 hs.2.2
  have hphase := lPhaseSolution_unique_at S hS T x s0 z0 hT hz0pos
    hzgamma0 hzeta0 hzgamma hzeta
  filter_upwards [hphase, hgamma_source, heta_source] with s hs hgs hes
  apply (extChartAt I x).injOn
  · rwa [extChartAt_source_eq_chartAt_source (I := I)]
  · rwa [extChartAt_source_eq_chartAt_source (I := I)]
  · have hfst := congrArg Prod.fst hs
    simpa only [zgamma, zeta, chartCurve] using hfst

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRegularizedCurve_unique
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : Real) (hT : T ∈ D.regular)
    {gamma eta : Real → M}
    (hpos0 : gamma 0 = eta 0)
    (hvel0 : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma 0 = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) eta 0)
    (hgamma : ∀ᶠ s in 𝓝 (0 : Real),
      MDifferentiableAt 𝓘(Real, Real) I gamma s ∧
        DifferentiableAt Real
          (chartRepAt (I := I) gamma
            (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) s) s ∧
        covDerivAlong (I := I) (S.metric (T - s ^ 2)) gamma
            (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma r) s =
          lRegularizedAccel S T s (gamma s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma s))
    (heta : ∀ᶠ s in 𝓝 (0 : Real),
      MDifferentiableAt 𝓘(Real, Real) I eta s ∧
        DifferentiableAt Real
          (chartRepAt (I := I) eta
            (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) eta r) s) s ∧
        covDerivAlong (I := I) (S.metric (T - s ^ 2)) eta
            (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) eta r) s =
          lRegularizedAccel S T s (eta s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) eta s)) :
    gamma =ᶠ[𝓝 (0 : Real)] eta := by
  exact lRegularizedCurve_unique_at S hS T 0 (by simpa using hT)
    hpos0 hvel0 hgamma heta

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem lRegularizedAccel_inner
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T s : Real) (x : M)
    (A Y : TangentSpace I x) :
    (S.metric (T - s ^ 2)).inner x Y (lRegularizedAccel S T s x A) =
      2 * s ^ 2 *
          (S.metric (T - s ^ 2)).inner x
            (gradientFun (I := I) (S.metric (T - s ^ 2))
              (S.scalar (T - s ^ 2)) x) Y -
        4 * s * S.ricciAt (T - s ^ 2) x (vec2 Y A) := by
  let g := S.metric (T - s ^ 2)
  let grad := gradientFun (I := I) g (S.scalar (T - s ^ 2)) x
  let sharpRic := DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x
    ((ricciTensor (I := I) g x A).toLinearMap)
  have hRic : ricciTensor (I := I) g x A Y =
      S.ricciAt (T - s ^ 2) x (vec2 Y A) := by
    calc
      ricciTensor (I := I) g x A Y = ricciTensor (I := I) g x Y A :=
        ricciTensor_symm (I := I) g x A Y
      _ = metricRicciAt (I := I) g x (vec2 Y A) :=
        (metricRicciAt_apply_eq_ricciTensor (I := I) g x Y A).symm
      _ = S.ricciAt (T - s ^ 2) x (vec2 Y A) := by rfl
  have hgrad : g.inner x Y ((2 * s ^ 2) • grad) =
      2 * s ^ 2 * g.inner x grad Y := by
    rw [(g.inner x Y).map_smul]
    simp only [smul_eq_mul]
    rw [g.symm x Y grad]
  have hric : g.inner x Y ((4 * s) • sharpRic) =
      4 * s * S.ricciAt (T - s ^ 2) x (vec2 Y A) := by
    rw [(g.inner x Y).map_smul]
    simp only [smul_eq_mul, sharpRic]
    rw [DifferentialGeometry.Geometry.Metric.inner_metricSharp_right]
    change 4 * s * ricciTensor (I := I) g x A Y = _
    rw [hRic]
  change g.inner x Y ((2 * s ^ 2) • grad - (4 * s) • sharpRic) = _
  rw [(g.inner x Y).map_sub, hgrad, hric]

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lEuler_sq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (gamma : Real → M)
    (s : Real) (Y : TangentSpace I (gamma (s ^ 2)))
    (hs : 0 < s)
    (hgamma : MDifferentiableAt 𝓘(Real, Real) I gamma (s ^ 2))
    (hvel : DifferentiableAt Real
      (chartRepAt (I := I) gamma
        (fun tau : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau) (s ^ 2)) (s ^ 2)) :
    4 * s ^ 2 * lEulerPair S T gamma (s ^ 2) Y =
      (S.metric (T - s ^ 2)).inner (gamma (s ^ 2)) Y
          (covDerivAlong (I := I) (S.metric (T - s ^ 2))
            (squareReparametrization gamma)
            (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (squareReparametrization gamma) r) s) -
        2 * s ^ 2 *
          (S.metric (T - s ^ 2)).inner (gamma (s ^ 2))
            (gradientFun (I := I) (S.metric (T - s ^ 2))
              (S.scalar (T - s ^ 2)) (gamma (s ^ 2))) Y +
        4 * s * S.ricciAt (T - s ^ 2) (gamma (s ^ 2))
          (vec2 Y (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (squareReparametrization gamma) s)) := by
  let g := S.metric (T - s ^ 2)
  let X : ∀ tau, TangentSpace I (gamma tau) :=
    fun tau => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma tau
  let alpha : Real → M := fun r => gamma (r ^ 2)
  let B : ∀ r, TangentSpace I (alpha r) := fun r => X (r ^ 2)
  have hsqdiff : DifferentiableAt Real (fun r : Real => r ^ 2) s :=
    differentiableAt_id.pow 2
  have hsqderiv : deriv (fun r : Real => r ^ 2) s = 2 * s := by
    rw [deriv_pow_field]
    norm_num
  have hBdiff : DifferentiableAt Real
      (chartRepAt (I := I) alpha B s) s := by
    have hvelX : DifferentiableAt Real
        (chartRepAt (I := I) gamma X (s ^ 2)) (s ^ 2) := by
      simpa only [X] using hvel
    change DifferentiableAt Real
      (chartRepAt (I := I) gamma X (s ^ 2) ∘ fun r : Real => r ^ 2) s
    exact DifferentiableAt.comp (f := fun r : Real => r ^ 2) s hvelX hsqdiff
  have hBcov :
      covDerivAlong (I := I) g alpha B s =
        (2 * s) • covDerivAlong (I := I) g gamma X (s ^ 2) := by
    have hcomp := ParallelTransport.Derivative.covDerivAlong_comp (I := I) g gamma X
      (fun r : Real => r ^ 2) s hgamma hvel hsqdiff
    rw [hsqderiv] at hcomp
    exact hcomp
  have hlindiff : DifferentiableAt Real (fun r : Real => 2 * r) s := by
    fun_prop
  have hlinderiv : deriv (fun r : Real => 2 * r) s = 2 := by
    simp
  have hAeq :
      (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) =ᶠ[𝓝 s]
        fun r : Real => (2 * r) • B r := by
    filter_upwards [eventually_gt_nhds hs] with r hr
    rw [show alpha = squareReparametrization gamma by rfl]
    exact lVelocity_squareReparametrization_of_pos (I := I) gamma r hr
  have hAcov :
      covDerivAlong (I := I) g alpha
          (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) s =
        (2 : Real) • X (s ^ 2) +
          (2 * s) • ((2 * s) •
            covDerivAlong (I := I) g gamma X (s ^ 2)) := by
    rw [covDerivAlong_congr_of_eventuallyEq (I := I) g alpha hAeq]
    have hprod := ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g alpha
      (fun r : Real => 2 * r) B s hlindiff hBdiff
    rw [hlinderiv, hBcov] at hprod
    exact hprod
  have hinner :
      g.inner (gamma (s ^ 2)) Y
          (covDerivAlong (I := I) g alpha
            (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) s) =
        2 * g.inner (gamma (s ^ 2)) Y (X (s ^ 2)) +
          4 * s ^ 2 * g.inner (gamma (s ^ 2)) Y
            (covDerivAlong (I := I) g gamma X (s ^ 2)) := by
    rw [hAcov]
    let DX := covDerivAlong (I := I) g gamma X (s ^ 2)
    have hadd :
        g.inner (gamma (s ^ 2)) Y
            ((2 : Real) • X (s ^ 2) + (2 * s) • ((2 * s) • DX)) =
          g.inner (gamma (s ^ 2)) Y ((2 : Real) • X (s ^ 2)) +
            g.inner (gamma (s ^ 2)) Y ((2 * s) • ((2 * s) • DX)) :=
      (g.inner (gamma (s ^ 2)) Y).map_add _ _
    have htwo :
        g.inner (gamma (s ^ 2)) Y ((2 : Real) • X (s ^ 2)) =
          2 * g.inner (gamma (s ^ 2)) Y (X (s ^ 2)) := by
      simpa only [smul_eq_mul] using
        (g.inner (gamma (s ^ 2)) Y).map_smul (2 : Real) (X (s ^ 2))
    have hnested :
        g.inner (gamma (s ^ 2)) Y ((2 * s) • ((2 * s) • DX)) =
          (2 * s) * ((2 * s) * g.inner (gamma (s ^ 2)) Y DX) := by
      calc
        _ = (2 * s) * g.inner (gamma (s ^ 2)) Y ((2 * s) • DX) := by
          simpa only [smul_eq_mul] using
            (g.inner (gamma (s ^ 2)) Y).map_smul (2 * s) ((2 * s) • DX)
        _ = _ := by
          rw [(g.inner (gamma (s ^ 2)) Y).map_smul (2 * s) DX]
          simp only [smul_eq_mul]
    change g.inner (gamma (s ^ 2)) Y
        ((2 : Real) • X (s ^ 2) + (2 * s) • ((2 * s) • DX)) = _
    rw [hadd, htwo, hnested]
    ring
  have hric :
      S.ricciAt (T - s ^ 2) (gamma (s ^ 2))
          (vec2 Y (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)) =
        (2 * s) * S.ricciAt (T - s ^ 2) (gamma (s ^ 2))
          (vec2 Y (X (s ^ 2))) := by
    have hAs : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s = (2 * s) • X (s ^ 2) := by
      exact hAeq.self_of_nhds
    rw [hAs]
    have hleft : Function.update (vec2 Y (X (s ^ 2))) (1 : Fin 2)
        ((2 * s) • X (s ^ 2)) = vec2 Y ((2 * s) • X (s ^ 2)) := by
      funext i
      fin_cases i <;> simp [vec2]
    have hright : Function.update (vec2 Y (X (s ^ 2))) (1 : Fin 2)
        (X (s ^ 2)) = vec2 Y (X (s ^ 2)) := by
      funext i
      fin_cases i <;> simp [vec2]
    have hmap :=
      (S.ricciAt (T - s ^ 2) (gamma (s ^ 2))).map_update_smul
        (vec2 Y (X (s ^ 2))) (1 : Fin 2) (2 * s) (X (s ^ 2))
    rw [hleft, hright] at hmap
    simpa only [smul_eq_mul] using hmap
  change 4 * s ^ 2 * lEulerPair S T gamma (s ^ 2) Y =
    g.inner (gamma (s ^ 2)) Y
        (covDerivAlong (I := I) g alpha
          (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) s) -
      2 * s ^ 2 * g.inner (gamma (s ^ 2))
        (gradientFun (I := I) g (S.scalar (T - s ^ 2)) (gamma (s ^ 2))) Y +
      4 * s * S.ricciAt (T - s ^ 2) (gamma (s ^ 2))
        (vec2 Y (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s))
  rw [hinner, hric]
  simp only [lEulerPair, g, X]
  field_simp [ne_of_gt hs]
  ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
theorem HasLEquationAt.accel_sq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (gamma : Real → M)
    (s : Real) (hs : 0 < s) (hEq : HasLEquationAt S T gamma (s ^ 2)) :
    covDerivAlong (I := I) (S.metric (T - s ^ 2))
        (squareReparametrization gamma)
        (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (squareReparametrization gamma) r) s =
      lRegularizedAccel S T s (gamma (s ^ 2))
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (squareReparametrization gamma) s) := by
  rw [show gamma (s ^ 2) = squareReparametrization gamma s by rfl]
  let g := S.metric (T - s ^ 2)
  let alpha := squareReparametrization gamma
  let A := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s
  apply DifferentialGeometry.Geometry.Metric.metricFlatLinear_injective (I := I) g (alpha s)
  ext Y
  simp only [DifferentialGeometry.Geometry.Metric.metricFlatLinear_apply]
  rw [g.symm (alpha s)
    (covDerivAlong (I := I) g alpha
      (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) s) Y]
  rw [g.symm (alpha s) (lRegularizedAccel S T s (alpha s) A) Y]
  have hsq := lEuler_sq S T gamma s Y hs hEq.1 hEq.2.1
  rw [hEq.2.2 Y, mul_zero] at hsq
  calc
    g.inner (gamma (s ^ 2)) Y
        (covDerivAlong (I := I) g alpha
          (fun r : Real => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) s) =
      2 * s ^ 2 * g.inner (gamma (s ^ 2))
          (gradientFun (I := I) g (S.scalar (T - s ^ 2))
            (gamma (s ^ 2))) Y -
        4 * s * S.ricciAt (T - s ^ 2) (gamma (s ^ 2)) (vec2 Y A) := by
          dsimp only [g, alpha, A]
          linarith [hsq]
    _ = g.inner (gamma (s ^ 2)) Y
        (lRegularizedAccel S T s (gamma (s ^ 2)) A) :=
      (lRegularizedAccel_inner S T s (gamma (s ^ 2)) A Y).symm

end normedSpaceCompatibility

end DifferentialGeometry.RicciFlow.Perelman
