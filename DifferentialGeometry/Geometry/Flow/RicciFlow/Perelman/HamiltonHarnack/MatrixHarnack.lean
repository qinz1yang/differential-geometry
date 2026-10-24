import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Connected.LocallyConnected
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.RankOneSupport
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
import DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorConeMetric
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.Restriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.SlabExhaustion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Regularity.Joint
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.ShiControl
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.NonnegativeCurvatureOperator
import DifferentialGeometry.Geometry.Metric.Restriction
import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.MatrixHarnack
import DifferentialGeometry.Geometry.Curvature.Bounds.Tower
import DifferentialGeometry.Geometry.Metric.SolutionBasic

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
private theorem hamiltonPAt_family_continuous [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {K : Set Real} (hK : K ⊆ D.regular) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) 3 K
      (fun t x => hamiltonPAt (I := I) (S.family.metric t) x) := by
  have hnabla := (nablaRicci_cont (I := I) S hS).mono hK
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp
    (N := fun alpha => (trivializationAt E (TangentSpace I) alpha).baseSet)
    (hN := fun alpha => (trivializationAt E (TangentSpace I) alpha).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) alpha))
  intro alpha idx
  have hmain := tensor0SFamily_chartBasis_eval_continuousOn
    (I := I) hnabla alpha idx
  have hswap := tensor0SFamily_chartBasis_eval_continuousOn
    (I := I) hnabla alpha (fun k => idx ((Equiv.swap (0 : Fin 3) 1) k))
  refine (hmain.sub hswap).congr ?_
  intro q _
  simp only [hamiltonPAt, hamiltonP, Tensor0SSpace.sub_apply,
    Tensor0SSpace.domDomCongr_apply]
  simp [metricNablaRic, SolutionFamily.connection, SolutionFamily.ricci,
    SolutionOn.ricci, SolutionOn.family, metricCov, metricRicci]

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackQuadraticAt_eq_inner
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (phi psi : Real) (x : M)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    hamiltonPerturbedHarnackQuadraticAt (I := I) S clock phi psi x U W =
      inner0S (I := I) (S.base.metric clock.time) x 4
          ((S.base.rm04 clock.time x).domDomCongr curvatureSlotSwap)
          (U.toTensor0S.product U.toTensor0S) +
        2 * inner0S (I := I) (S.base.metric clock.time) x 3
          (hamiltonPField (I := I) (S.base.metric clock.time) x)
          (U.toTensor0S.product W) +
        inner0S (I := I) (S.base.metric clock.time) x 2
          (hamiltonMField (I := I) clock (S.base.metric clock.time) x)
          (W.product W) +
        (phi / clock.elapsed) *
          inner0S (I := I) (S.base.metric clock.time) x 1 W W +
        psi * inner0S (I := I) (S.base.metric clock.time) x 2
          U.toTensor0S U.toTensor0S := by
  rw [hamiltonPerturbedHarnackQuadraticAt]
  unfold hamiltonHarnackQuadraticAt hamiltonQuadraticAt curvatureBlock
  rw [hamiltonPField_apply, hamiltonMField_apply S hS clock ht]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] in
private theorem normSq0S_time_deriv_sub_laplacianAt_of_fixed_heat
    {s : Nat} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {G : MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M}
    (Q : Tensor0SSpace 2 I x)
    (L : TangentSpace I x →L[Real] TangentSpace I x)
    (A : Real → Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ s)
    (nablaA : Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (s + 1))
    (nabla2A : Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (s + 2))
    (Adot fixedHeat : Tensor0SSpace s I x)
    (hQ : ∀ X Y : TangentSpace I x,
      Q (fun a : Fin 2 => if a = 0 then X else Y) =
        Q (fun a : Fin 2 => if a = 0 then Y else X))
    (hL : ∀ X Y : TangentSpace I x,
      (G.metric t).inner x (L X) Y =
        Q (fun a : Fin 2 => if a = 0 then X else Y))
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (G.metric r).inner x X Y)
        ((-2 : Real) * Q (vec2 (I := I) X Y)) t)
    (hAt : ∀ v : Fin s → TangentSpace I x,
      HasDerivAt (fun r : Real => A r x v) (Adot v) t)
    (hA : TotalNabla0SRealizes s (G.connection t) (A t) nablaA)
    (h2A : TotalNabla0SRealizes (s + 1) (G.connection t) nablaA nabla2A)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (G.connection t) (∞ : WithTop ℕ∞))
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j,
      (G.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (hheat : Adot - metricTrace0S2TensorInBasis (I := I) basis
        (identityInvMetric (Idx := Idx)) (nabla2A x) +
      covariantEndomorphismAction0S (I := I) (A t x) L = fixedHeat) :
    ∃ d : Real,
      HasDerivAt
        (fun r : Real => normSq0S (I := I) (G.metric r) x s (A r x)) d t ∧
      d - laplacianAt (I := I) G t
          (fun y : M => normSq0S (I := I) (G.metric t) y s (A t y)) x =
        2 * inner0S (I := I) (G.metric t) x s fixedHeat (A t x) -
          2 * ∑ e : Idx,
            inner0S (I := I) (G.metric t) x s
              (tensor0SCurry (I := I) (M := M) s x (nablaA x) (basis e))
              (tensor0SCurry (I := I) (M := M) s x (nablaA x) (basis e)) := by
  obtain ⟨htime, hevolution⟩ :=
    inner0S_time_deriv_sub_laplacianAt_eq_fixed_metric_orthonormal
      (I := I) (G := G) (t := t) (x := x) Q L A nablaA nabla2A
        A nablaA nabla2A Adot Adot hQ hL hg hAt hAt hA h2A hA h2A
        hcov basis horth
  rw [hheat] at hevolution
  have hsymm : inner0S (I := I) (G.metric t) x s (A t x) fixedHeat =
      inner0S (I := I) (G.metric t) x s fixedHeat (A t x) :=
    inner0S_symm (I := I) (G.metric t) x (A t x) fixedHeat
  let d := metricVariationPairing0S (I := I) (G.metric t) x s Q (A t x) (A t x) +
    inner0S (I := I) (G.metric t) x s Adot (A t x) +
      inner0S (I := I) (G.metric t) x s (A t x) Adot
  refine ⟨d, ?_, ?_⟩
  · simpa only [normSq0S_eq_inner, d] using htime
  · simp only [normSq0S_eq_inner, d]
    rw [hevolution, hsymm]
    ring

omit [SigmaCompactSpace M] in
private theorem hamiltonTestU_normSq_evolution
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (hUtime : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt (fun r : Real => U r x v)
        (hamiltonTestUTimeAt (I := I) S clock x U v) clock.time) :
    ∃ d : Real,
      HasDerivAt (fun r : Real =>
        normSq0S (I := I) ((flowG (I := I) S).metric r) x 2 (U r x)) d
          clock.time ∧
      d - laplacianAt (I := I) (flowG (I := I) S) clock.time
          (fun y : M => normSq0S (I := I)
            ((flowG (I := I) S).metric clock.time) y 2 (U clock.time y)) x =
        -2 * ∑ e : Fin n,
          inner0S (I := I) ((flowG (I := I) S).metric clock.time) x 2
            (tensor0SCurry (I := I) (M := M) 2 x
              (hamiltonTestUNablaField (I := I) S clock.time U x) (basis e))
            (tensor0SCurry (I := I) (M := M) 2 x
              (hamiltonTestUNablaField (I := I) S clock.time U x)
                (basis e)) := by
  obtain ⟨d, htime, hevolution⟩ :=
    normSq0S_time_deriv_sub_laplacianAt_of_fixed_heat
      (I := I) (G := flowG (I := I) S) (t := clock.time) (x := x)
      (hamiltonTestRicciAt (I := I) S clock x)
      (hamiltonTestRicciEndAt (I := I) S clock x) U
      (hamiltonTestUNablaField (I := I) S clock.time U)
      (hamiltonTestUNabla2Field (I := I) S clock.time U)
      (hamiltonTestUTimeAt (I := I) S clock x U) 0
      (hamiltonTestRicciAt_symm (I := I) S clock x)
      (hamiltonTestRicciEndAt_inner (I := I) S clock x)
      (flowMetric_inner_hasDerivAt (I := I) S hS clock ht x) hUtime
      (hamiltonTestUNablaField_realizes (I := I) S clock.time U)
      (hamiltonTestUNabla2Field_realizes (I := I) S clock.time U)
      (flowG_connection_smooth (I := I) S clock.time) basis horth
      (hamiltonTestU_fixed_heat_zero (I := I) S clock x basis horth U)
  have hinnerZero : inner0S (I := I)
      ((flowG (I := I) S).metric clock.time) x 2
      0 (U clock.time x) = 0 := by
    simp [inner0S, MetricFiberData.inner]
  refine ⟨d, htime, ?_⟩
  rw [hevolution, hinnerZero]
  ring

omit [SigmaCompactSpace M] in
private theorem hamiltonTestW_normSq_evolution
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (W : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (hWtime : ∀ v : Fin 1 → TangentSpace I x,
      HasDerivAt (fun r : Real => W r x v)
        (hamiltonTestWTimeAt (I := I) S clock x W v) clock.time)
    (hDW : totalNabla0SFun (I := I) (M := M) 1
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (W clock.time) x = 0) :
    ∃ d : Real,
      HasDerivAt (fun r : Real =>
        normSq0S (I := I) ((flowG (I := I) S).metric r) x 1 (W r x)) d
          clock.time ∧
      d - laplacianAt (I := I) (flowG (I := I) S) clock.time
          (fun y : M => normSq0S (I := I)
            ((flowG (I := I) S).metric clock.time) y 1 (W clock.time y)) x =
        (2 / clock.elapsed) *
          normSq0S (I := I) ((flowG (I := I) S).metric clock.time) x 1
            (W clock.time x) := by
  obtain ⟨d, htime, hevolution⟩ :=
    normSq0S_time_deriv_sub_laplacianAt_of_fixed_heat
      (I := I) (G := flowG (I := I) S) (t := clock.time) (x := x)
      (hamiltonTestRicciAt (I := I) S clock x)
      (hamiltonTestRicciEndAt (I := I) S clock x) W
      (hamiltonTestWNablaField (I := I) S clock W)
      (hamiltonTestWNabla2Field (I := I) S clock W)
      (hamiltonTestWTimeAt (I := I) S clock x W)
      ((1 / clock.elapsed : Real) • W clock.time x)
      (hamiltonTestRicciAt_symm (I := I) S clock x)
      (hamiltonTestRicciEndAt_inner (I := I) S clock x)
      (flowMetric_inner_hasDerivAt (I := I) S hS clock ht x) hWtime
      (hamiltonTestWNablaField_realizes (I := I) S clock W)
      (hamiltonTestWNabla2Field_realizes (I := I) S clock W)
      (flowG_connection_smooth (I := I) S clock.time) basis horth
      (hamiltonTestW_fixed_heat (I := I) S clock x basis horth W)
  have hWNabla : hamiltonTestWNablaField (I := I) S clock W x = 0 := by
    simpa only [hamiltonTestWNablaField,
      CanonicalSpatialDerivs0S.ofSmoothConnection,
      totalNabla0S_apply] using hDW
  have hWcurry (e : Fin n) :
      tensor0SCurry (I := I) (M := M) 1 x
          (hamiltonTestWNablaField (I := I) S clock W x) (basis e) = 0 := by
    rw [hWNabla]
    ext v
    simp
  have hsumZero :
      (∑ e : Fin n,
        inner0S (I := I) ((flowG (I := I) S).metric clock.time) x 1
          (tensor0SCurry (I := I) (M := M) 1 x
            (hamiltonTestWNablaField (I := I) S clock W x) (basis e))
          (tensor0SCurry (I := I) (M := M) 1 x
            (hamiltonTestWNablaField (I := I) S clock W x) (basis e))) = 0 := by
    simp only [hWcurry]
    simp [inner0S, MetricFiberData.inner]
  have hinnerSmul :
      inner0S (I := I) ((flowG (I := I) S).metric clock.time) x 1
          ((1 / clock.elapsed : Real) • W clock.time x) (W clock.time x) =
        (1 / clock.elapsed) *
          normSq0S (I := I) ((flowG (I := I) S).metric clock.time) x 1
            (W clock.time x) := by
    simp [inner0S, normSq0S, MetricFiberData.inner]
  refine ⟨d, htime, ?_⟩
  rw [hevolution, hinnerSmul, hsumZero]
  ring

omit [SigmaCompactSpace M] in
private theorem hamiltonTestW_normSq_gradient_eq_zero
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (W : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (hDW : totalNabla0SFun (I := I) (M := M) 1
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (W clock.time) x = 0) :
    gradientFun (I := I) (S.base.metric clock.time)
      (fun y : M => normSq0S (I := I) (S.base.metric clock.time) y 1
        (W clock.time y)) x = 0 := by
  let g := S.base.metric clock.time
  let cov := metricCov (I := I) (M := M) g
  let nablaW := hamiltonTestWNablaField (I := I) S clock W
  have hcomp (a : M) (j : Fin (Module.finrank Real E)) :
      ContMDiffOn I 𝓘(Real, Real) ∞
        (fun y : M => W clock.time y
          (fun _ : Fin 1 => chartBasisVecFiber (I := I) a j y))
        (chartAt H a).source := by
    intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hvec : ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
        (fun z : M =>
          Bundle.TotalSpace.mk' E z
            (chartBasisVecFiber (I := I) a j z)) y :=
      (chartBasisVec_contMDiffOn (I := I) a j).contMDiffAt
        ((trivializationAt E (TangentSpace I) a).open_baseSet.mem_nhds (by
          rw [trivializationAt_baseSet_eq_chartAt_source (I := I) (M := M)]
          exact hy))
    exact TensorMultilinear.contMDiffAt_section_apply
      (𝕜 := Real) (I := I) (M := M) (n := 1) (x₀ := y) (T := W clock.time)
      ((W clock.time).contMDiff y)
      (v := fun _ : Fin 1 => fun z : M => chartBasisVecFiber (I := I) a j z)
      (fun _ => hvec)
  let Ysharp : (y : M) → TangentSpace I y := fun y =>
    cotangentSharp (I := I) g y (W clock.time y)
  have hY : MDiffAt (T% Ysharp) x := by
    simpa only [Ysharp] using
      cotangentSharp_gen_mdiffAt (I := I) g hcomp x
  have hmc : IsMetricCompatible (I := I) cov g := by
    simpa only [cov, g, metricCov] using
      leviCivitaConnectionOfMetric_isMetricCompatible
        (I := I) (S.base.metric clock.time)
  have hreal : TotalNabla0SRealizes 1 cov (W clock.time) nablaW := by
    simpa only [cov, g, nablaW, flowG, SolutionFamily.connection, metricCov] using
      hamiltonTestWNablaField_realizes (I := I) S clock W
  have hnabla : nablaW x = 0 := by
    simpa only [cov, g, nablaW, hamiltonTestWNablaField,
      CanonicalSpatialDerivs0S.ofSmoothConnection,
      totalNabla0S_apply] using hDW
  have hfun :
      (fun y : M => normSq0S (I := I) g y 1 (W clock.time y)) =
        fun y : M => g.inner y (Ysharp y) (Ysharp y) := by
    funext y
    rw [normSq0S_eq_inner, inner0S_one_eq_cotangent]
    rw [cotangentInner_eq_sharp]
  apply gradientFun_eq_zero_of_mfderiv_eq_zero (I := I)
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  have hXdiff : MDiffAt (T% fun y : M => X y) x :=
    X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hcovY : cov Ysharp x (X x) = 0 := by
    have hsharp := cotangentSharp_cov_eq_sharp_curry_of_mdiffAt
      (I := I) cov g hmc (W clock.time) nablaW hreal X x hY
    have hcurry :
        tensor0SCurry (I := I) (M := M) 1 x (nablaW x) (X x) = 0 := by
      rw [hnabla]
      simp only [map_zero, zero_apply]
    rw [hcurry] at hsharp
    have hzero : cotangentSharp (I := I) g x 0 = 0 := by
      change cotangentSharpLinear (I := I) g x 0 = 0
      exact map_zero _
    calc
      cov Ysharp x (X x) = cotangentSharp (I := I) g x 0 := by
        simpa only [Ysharp] using hsharp
      _ = 0 := hzero
  have hmetric := hmc.mvfderiv_inner (x := x) (X x) hY hY
  rw [hcovY] at hmetric
  rw [hfun]
  rw [← hX]
  apply (NormedSpace.fromTangentSpace (𝕜 := Real)
    (g.inner x (Ysharp x) (Ysharp x))).injective
  change mvfderiv (I := I)
    (fun y : M => g.inner y (Ysharp y) (Ysharp y)) x (X x) = 0
  simpa using hmetric

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem scalar_time_space_product_evolution
    {G : MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M}
    (c : Real -> Real) (h : M -> Real) (F : Real -> M -> Real)
    (c' dF LF : Real)
    (hc : HasDerivAt c c' t)
    (hFtime : HasDerivAt (fun r : Real => F r x) dF t)
    (hh : ContMDiff I 𝓘(Real, Real) ∞ h)
    (hFsmooth : ContMDiff I 𝓘(Real, Real) ∞ (F t))
    (hcross : (G.metric t).inner x
      (gradientFun (I := I) (G.metric t) h x)
      (gradientFun (I := I) (G.metric t) (F t) x) = 0)
    (hFheat : dF - laplacianAt (I := I) G t (F t) x = LF) :
    let q := fun r y => c r * (h y * F r y)
    let d := c' * (h x * F t x) + c t * (h x * dF)
    HasDerivAt (fun r : Real => q r x) d t ∧
      d - laplacianAt (I := I) G t (q t) x =
        (c' * h x - c t * laplacianAt (I := I) G t h x) * F t x +
          c t * h x * LF := by
  dsimp only
  let q := fun r y => c r * (h y * F r y)
  let d := c' * (h x * F t x) + c t * (h x * dF)
  have htime : HasDerivAt (fun r : Real => q r x) d t := by
    convert (hc.mul (hFtime.const_mul (h x))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) using 1
  refine ⟨htime, ?_⟩
  have hprod : ContMDiff I 𝓘(Real, Real) ∞
      (fun y : M => h y * F t y) := hh.mul hFsmooth
  have hlapProduct := laplacianAt_mul_of_scalarRegular (I := I) (x := x) G t
    (hh.mdifferentiable (by simp))
    (hFsmooth.mdifferentiable (by simp))
    (fun y => gradientFun_mdiffAt (I := I) (G.metric t) hh y)
    (fun y => gradientFun_mdiffAt (I := I) (G.metric t) hFsmooth y)
  have hlapScale := laplacianAt_smul (I := I) G t (c t)
    (hprod.mdifferentiable (by simp))
    (gradientFun_mdiffAt (I := I) (G.metric t) hprod x)
  have hcross' : (G.metric t).inner x
      (gradientAt (I := I) G t h x) (gradientAt (I := I) G t (F t) x) = 0 := by
    simpa only [gradientAt] using hcross
  have hlap : laplacianAt (I := I) G t (q t) x =
      c t * (h x * laplacianAt (I := I) G t (F t) x +
        F t x * laplacianAt (I := I) G t h x) := by
    change laplacianAt (I := I) G t
      ((c t) • fun y : M => h y * F t y) x = _
    rw [hlapScale, hlapProduct, hcross']
    ring
  rw [hlap]
  linear_combination c t * h x * hFheat

omit [SigmaCompactSpace M] in
theorem hamilton_harnack_block_exact_evolution
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) {n : Nat}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U₀ : HamiltonHarnackTwoForm (TangentSpace I x))
    (W₀ : StrongDual Real (TangentSpace I x)) :
    ∃ (U_tensor : Real →
        Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
      (W : Real →
        Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1),
      U_tensor clock.time x = U₀.toTensor0S ∧
      (∀ Z : TangentSpace I x,
        W clock.time x (fun _ : Fin 1 => Z) = W₀ Z) ∧
      let q := fun r y =>
        inner0S (I := I) (S.base.metric r) y 4
            (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
              (S.base.rm04 r) y)
            ((U_tensor r y).product (U_tensor r y)) +
          2 * inner0S (I := I) (S.base.metric r) y 3
            (hamiltonPField (I := I) (S.base.metric r) y)
            ((U_tensor r y).product (W r y)) +
          inner0S (I := I) (S.base.metric r) y 2
            (hamiltonMOriginField (I := I) clock.origin r
              (S.base.metric r) y)
            ((W r y).product (W r y))
      HasDerivAt (fun r : Real => q r x)
          (deriv (fun r : Real => q r x) clock.time) clock.time ∧
        deriv (fun r : Real => q r x) clock.time -
            laplacianAt (I := I) (flowG (I := I) S) clock.time
              (q clock.time) x =
          hamiltonBlockJ
              (fun a b c d => S.base.rm04 clock.time x
                (vec4 (I := I) (basis a) (basis b) (basis d) (basis c)))
              (fun a b c => hamiltonPField (I := I)
                (S.base.metric clock.time) x
                  (vec3 (I := I) (basis a) (basis b) (basis c)))
              (fun a b => hamiltonMOriginField (I := I)
                clock.origin clock.time (S.base.metric clock.time) x
                  (vec2 (I := I) (basis a) (basis b)))
              (fun a b => U₀ ![basis a, basis b])
              (fun a => W₀ (basis a)) +
            hamiltonBlockSigmaSquare
              (fun a b c d => S.base.rm04 clock.time x
                (vec4 (I := I) (basis a) (basis b) (basis d) (basis c)))
              (fun a b c => hamiltonPField (I := I)
                (S.base.metric clock.time) x
                  (vec3 (I := I) (basis a) (basis b) (basis c)))
              (fun a b => U₀ ![basis a, basis b])
              (fun a => W₀ (basis a)) := by
  classical
  have hmc : IsMetricCompatible (I := I)
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (S.base.metric clock.time) := by
    simpa [metricCov] using
      leviCivitaConnectionOfMetric_isMetricCompatible
        (I := I) (S.base.metric clock.time)
  obtain ⟨U, U_tensor, W, hU_tensor, _, _, hUvalue, hWvalue,
      hDW, hDU, hUtime, hWtime⟩ :=
    hamilton_test_jet_realization
      (I := I)
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (metricCov_smooth (I := I) (M := M) (S.base.metric clock.time))
      (S.base.metric clock.time) hmc x clock
      (metricRicci (I := I) (M := M) (S.base.metric clock.time) x) U₀ W₀
  have hDU' : ∀ X Y Z : TangentSpace I x,
      totalNabla0SFun (I := I) (M := M) 2
          (metricCov (I := I) (M := M) (S.base.metric clock.time))
          (U_tensor clock.time) x ![X, Y, Z] =
        (1 / 2 : Real) *
            (metricRicci (I := I) (M := M) (S.base.metric clock.time) x
                ![X, Y] * W clock.time x (fun _ : Fin 1 => Z) -
              metricRicci (I := I) (M := M) (S.base.metric clock.time) x
                ![X, Z] * W clock.time x (fun _ : Fin 1 => Y)) +
          (1 / (4 * clock.elapsed) : Real) *
            ((S.base.metric clock.time).inner x X Y *
                W clock.time x (fun _ : Fin 1 => Z) -
              (S.base.metric clock.time).inner x X Z *
                W clock.time x (fun _ : Fin 1 => Y)) := by
    intro X Y Z
    simpa only [hWvalue] using hDU X Y Z
  have hUskew (X Y : TangentSpace I x) :
      U_tensor clock.time x ![X, Y] =
        -U_tensor clock.time x ![Y, X] := by
    rw [← hU_tensor clock.time x]
    have hswap := (U clock.time x).map_swap (v := ![Y, X])
      (i := (0 : Fin 2)) (j := 1) (by decide)
    have hv : ![Y, X] ∘ Equiv.swap (0 : Fin 2) 1 = ![X, Y] := by
      funext q
      fin_cases q <;> simp
    rw [hv] at hswap
    exact hswap
  have hexact := hamilton_harnack_block_exact_evolution_of_tensor_test_jet
    (I := I) S hS clock ht x basis horth U_tensor W hUskew hDW hDU'
      hUtime hWtime
  have hUvalueTensor : U_tensor clock.time x = U₀.toTensor0S := by
    calc
      U_tensor clock.time x = (U clock.time x).toTensor0S :=
        (hU_tensor clock.time x).symm
      _ = U₀.toTensor0S := congrArg
        (HamiltonHarnackTwoForm.toTensor0S (I := I)) hUvalue
  have hUcomp (a b : Fin n) :
      U_tensor clock.time x (vec2 (I := I) (basis a) (basis b)) =
        U₀ ![basis a, basis b] := by
    rw [hUvalueTensor]
    simp only [HamiltonHarnackTwoForm.toTensor0S_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  refine ⟨U_tensor, W, hUvalueTensor, hWvalue, ?_⟩
  simpa only [hUcomp, hWvalue] using hexact

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem sum_inner0S_curry_three_eq_sum_sq_orthonormal
    {x : M} {n : Nat}
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (A : Tensor0SSpace 3 I x)
    (C : Fin n → Fin n → Fin n → Real)
    (hC : ∀ e a b,
      A (vec3 (I := I) (basis e) (basis a) (basis b)) = C e a b) :
    (∑ e : Fin n,
      inner0S (I := I) g x 2
        (tensor0SCurry (I := I) (M := M) 2 x A (basis e))
        (tensor0SCurry (I := I) (M := M) 2 x A (basis e))) =
      ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n, (C e a b) ^ 2 := by
  have hinv := metricInverseInBasis_of_orthonormal (I := I) g basis horth
  simp_rw [← normSq0S_eq_inner]
  rw [normSq0S_curry_sum (I := I) g x 2 basis hinv A,
    normSq0S_three_identity_eq_sum (I := I) g x basis hinv A]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [component0S_apply]
  exact (congrArg A (by
    funext i
    fin_cases i <;> rfl)).trans (hC e a b)

omit [SigmaCompactSpace M] in
private theorem hamilton_perturbed_harnack_block_exact_evolution_of_test_jet
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) {n : Nat}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U : ∀ (_ : Real) (y : M),
      HamiltonHarnackTwoForm (TangentSpace I y))
    (U_tensor : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (hU_tensor : ∀ r y, (U r y).toTensor0S = U_tensor r y)
    (hDW : totalNabla0SFun (I := I) (M := M) 1
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (W clock.time) x = 0)
    (hDU : ∀ X Y Z : TangentSpace I x,
      totalNabla0SFun (I := I) (M := M) 2
          (metricCov (I := I) (M := M) (S.base.metric clock.time))
          (U_tensor clock.time) x ![X, Y, Z] =
        (1 / 2 : Real) *
            (metricRicci (I := I) (M := M) (S.base.metric clock.time) x
                ![X, Y] * W clock.time x (fun _ : Fin 1 => Z) -
              metricRicci (I := I) (M := M) (S.base.metric clock.time) x
                ![X, Z] * W clock.time x (fun _ : Fin 1 => Y)) +
          (1 / (4 * clock.elapsed) : Real) *
            ((S.base.metric clock.time).inner x X Y *
                W clock.time x (fun _ : Fin 1 => Z) -
              (S.base.metric clock.time).inner x X Z *
                W clock.time x (fun _ : Fin 1 => Y)))
    (hUtime : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt (fun r : Real => U_tensor r x v)
        ((Geometry.Operator.roughLap0STensor (I := I)
            (S.base.metric clock.time)
            ((CanonicalSpatialDerivs0S.ofSmoothConnection
              (I := I)
              (metricCov (I := I) (M := M) (S.base.metric clock.time))
              (metricCov_smooth (I := I) (M := M) (S.base.metric clock.time))
              (U_tensor clock.time)).nabla2A x) -
          covariantEndomorphismAction0S (I := I) (U_tensor clock.time x)
            (ricciEndAt (I := I) (S.base.metric clock.time)
              (metricRicci (I := I) (M := M)
                (S.base.metric clock.time) x)).toContinuousLinearMap) v)
        clock.time)
    (hWtime : ∀ v : Fin 1 → TangentSpace I x,
      HasDerivAt (fun r : Real => W r x v)
        ((Geometry.Operator.roughLap0STensor (I := I)
              (S.base.metric clock.time)
              ((CanonicalSpatialDerivs0S.ofSmoothConnection
                (I := I)
                (metricCov (I := I) (M := M) (S.base.metric clock.time))
                (metricCov_smooth (I := I) (M := M) (S.base.metric clock.time))
                (W clock.time)).nabla2A x) +
            (1 / clock.elapsed : Real) • W clock.time x -
          covariantEndomorphismAction0S (I := I) (W clock.time x)
            (ricciEndAt (I := I) (S.base.metric clock.time)
              (metricRicci (I := I) (M := M)
                (S.base.metric clock.time) x)).toContinuousLinearMap) v)
        clock.time)
    (a psi : Real → Real) (h : M → Real) (a' psi' : Real)
    (ha : HasDerivAt a a' clock.time)
    (hpsi : HasDerivAt psi psi' clock.time)
    (hh : ContMDiff I 𝓘(Real, Real) ∞ h) :
    let q := fun r y =>
      inner0S (I := I) (S.base.metric r) y 4
          (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
            (S.base.rm04 r) y)
          ((U_tensor r y).product (U_tensor r y)) +
        2 * inner0S (I := I) (S.base.metric r) y 3
          (hamiltonPField (I := I) (S.base.metric r) y)
          ((U_tensor r y).product (W r y)) +
        inner0S (I := I) (S.base.metric r) y 2
          (hamiltonMOriginField (I := I) clock.origin r
            (S.base.metric r) y)
          ((W r y).product (W r y)) +
        (a r / (r - clock.origin)) *
          (h y * normSq0S (I := I) (S.base.metric r) y 1 (W r y)) +
        psi r *
          normSq0S (I := I) (S.base.metric r) y 2 (U_tensor r y)
    HasDerivAt (fun r : Real => q r x)
        (deriv (fun r : Real => q r x) clock.time) clock.time ∧
      deriv (fun r : Real => q r x) clock.time -
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (q clock.time) x =
        hamiltonBlockJ
            (fun i j k l => S.base.rm04 clock.time x
              (vec4 (I := I) (basis i) (basis j) (basis l) (basis k)))
            (fun i j k => hamiltonPField (I := I)
              (S.base.metric clock.time) x
                (vec3 (I := I) (basis i) (basis j) (basis k)))
            (fun i j => hamiltonMOriginField (I := I) clock.origin clock.time
              (S.base.metric clock.time) x
                (vec2 (I := I) (basis i) (basis j)))
            (fun i j => U_tensor clock.time x
              (vec2 (I := I) (basis i) (basis j)))
            (fun i => W clock.time x (fun _ : Fin 1 => basis i)) +
          hamiltonBlockSigmaSquare
            (fun i j k l => S.base.rm04 clock.time x
              (vec4 (I := I) (basis i) (basis j) (basis l) (basis k)))
            (fun i j k => hamiltonPField (I := I)
              (S.base.metric clock.time) x
                (vec3 (I := I) (basis i) (basis j) (basis k)))
            (fun i j => U_tensor clock.time x
              (vec2 (I := I) (basis i) (basis j)))
            (fun i => W clock.time x (fun _ : Fin 1 => basis i)) +
          ((a' * h x - a clock.time *
                laplacianAt (I := I) (flowG (I := I) S) clock.time h x) /
              clock.elapsed + a clock.time * h x / clock.elapsed ^ 2) *
            (∑ i : Fin n,
              (W clock.time x (fun _ : Fin 1 => basis i)) ^ 2) +
          psi' * (∑ i : Fin n, ∑ j : Fin n,
            (U_tensor clock.time x
              (vec2 (I := I) (basis i) (basis j))) ^ 2) -
          2 * psi clock.time *
            (∑ e : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              (hamiltonTestJetDU clock
                (fun p q => metricRicci (I := I) (M := M)
                  (S.base.metric clock.time) x
                    (vec2 (I := I) (basis p) (basis q)))
                (fun p q => if p = q then (1 : Real) else 0)
                (fun p => W clock.time x (fun _ : Fin 1 => basis p))
                e i j) ^ 2) := by
  classical
  dsimp only
  let qBase := fun r y =>
    inner0S (I := I) (S.base.metric r) y 4
        (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
          (S.base.rm04 r) y)
        ((U_tensor r y).product (U_tensor r y)) +
      2 * inner0S (I := I) (S.base.metric r) y 3
        (hamiltonPField (I := I) (S.base.metric r) y)
        ((U_tensor r y).product (W r y)) +
      inner0S (I := I) (S.base.metric r) y 2
        (hamiltonMOriginField (I := I) clock.origin r
          (S.base.metric r) y)
        ((W r y).product (W r y))
  let FW := fun r y =>
    normSq0S (I := I) (S.base.metric r) y 1 (W r y)
  let FU := fun r y =>
    normSq0S (I := I) (S.base.metric r) y 2 (U_tensor r y)
  let c : Real → Real := a / fun r : Real => r - clock.origin
  let qW := fun r y => c r * (h y * FW r y)
  let qU := fun r y => psi r * FU r y
  let q := fun r y => qBase r y + qW r y + qU r y
  have hUskew (X Y : TangentSpace I x) :
      U_tensor clock.time x ![X, Y] =
        -U_tensor clock.time x ![Y, X] := by
    rw [← hU_tensor clock.time x]
    have hswap := (U clock.time x).map_swap (v := ![Y, X])
      (i := (0 : Fin 2)) (j := 1) (by decide)
    have hv : ![Y, X] ∘ Equiv.swap (0 : Fin 2) 1 = ![X, Y] := by
      funext q
      fin_cases q <;> simp
    rw [hv] at hswap
    exact hswap
  obtain ⟨hBaseTime, hBaseHeat⟩ :=
    hamilton_harnack_block_exact_evolution_of_tensor_test_jet
      (I := I) S hS clock ht x basis horth U_tensor W hUskew hDW hDU
        hUtime hWtime
  obtain ⟨dW, hFWTime, hFWHeat⟩ :=
    hamiltonTestW_normSq_evolution
      (I := I) S hS clock ht x basis horth W hWtime hDW
  obtain ⟨dU, hFUTime, hFUHeat⟩ :=
    hamiltonTestU_normSq_evolution
      (I := I) S hS clock ht x basis horth U_tensor hUtime
  have hcRaw := ha.div
    ((hasDerivAt_id clock.time).sub_const clock.origin)
    (sub_ne_zero.mpr (ne_of_gt clock.origin_lt_time))
  have hc : HasDerivAt c
      (a' / clock.elapsed - a clock.time / clock.elapsed ^ 2) clock.time := by
    apply (show HasDerivAt c
        ((a' * (clock.time - clock.origin) - a clock.time) /
          (clock.time - clock.origin) ^ 2) clock.time by
      simpa only [c, id_eq, mul_one] using hcRaw).congr_deriv
    simp only [HarnackClock.elapsed]
    field_simp [sub_ne_zero.mpr (ne_of_gt clock.origin_lt_time)]
  have hFWSmooth : ContMDiff I 𝓘(Real, Real) ∞ (FW clock.time) := by
    simpa only [FW, flowG] using
      normSq0S_smooth (I := I) (S.base.metric clock.time) (W clock.time)
  have hFUSmooth : ContMDiff I 𝓘(Real, Real) ∞ (FU clock.time) := by
    simpa only [FU, flowG] using
      normSq0S_smooth (I := I) (S.base.metric clock.time) (U_tensor clock.time)
  have hWCross : (S.base.metric clock.time).inner x
      (gradientFun (I := I) (S.base.metric clock.time) h x)
      (gradientFun (I := I) (S.base.metric clock.time) (FW clock.time) x) = 0 := by
    rw [show gradientFun (I := I) (S.base.metric clock.time)
        (FW clock.time) x = 0 by
      simpa only [FW] using
        hamiltonTestW_normSq_gradient_eq_zero (I := I) S clock x W hDW]
    simp
  obtain ⟨hQWTime, hQWHeat⟩ :=
    scalar_time_space_product_evolution
      (I := I) (G := flowG (I := I) S) c h FW
      (a' / clock.elapsed - a clock.time / clock.elapsed ^ 2) dW
      ((2 / clock.elapsed) * FW clock.time x)
      hc hFWTime hh hFWSmooth hWCross hFWHeat
  have hOneSmooth : ContMDiff I 𝓘(Real, Real) ∞ (fun _ : M => (1 : Real)) :=
    contMDiff_const
  have hUCross : (S.base.metric clock.time).inner x
      (gradientFun (I := I) (S.base.metric clock.time)
        (fun _ : M => (1 : Real)) x)
      (gradientFun (I := I) (S.base.metric clock.time) (FU clock.time) x) = 0 := by
    rw [gradientFun_const]
    simp
  obtain ⟨hQUTimeRaw, _⟩ :=
    scalar_time_space_product_evolution
      (I := I) (G := flowG (I := I) S) psi (fun _ : M => (1 : Real)) FU
      psi' dU
      (-2 * ∑ e : Fin n,
        inner0S (I := I) (S.base.metric clock.time) x 2
          (tensor0SCurry (I := I) (M := M) 2 x
            (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
            (basis e))
          (tensor0SCurry (I := I) (M := M) 2 x
            (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
            (basis e)))
      hpsi hFUTime hOneSmooth hFUSmooth hUCross hFUHeat
  have hQUTerm : (fun r : Real => psi r * ((1 : Real) * FU r x)) =
      fun r : Real => qU r x := by
    funext r
    simp [qU]
  have hQUTime : HasDerivAt (fun r : Real => qU r x)
      (psi' * FU clock.time x + psi clock.time * dU) clock.time := by
    rw [← hQUTerm]
    simpa using hQUTimeRaw
  have hLapURaw := laplacianAt_smul (I := I) (flowG (I := I) S)
    clock.time (psi clock.time)
    (hFUSmooth.mdifferentiable (by simp))
    (gradientFun_mdiffAt (I := I) (S.base.metric clock.time) hFUSmooth x)
  have hLapU : laplacianAt (I := I) (flowG (I := I) S) clock.time
      (qU clock.time) x =
        psi clock.time * laplacianAt (I := I) (flowG (I := I) S)
          clock.time (FU clock.time) x := by
    change laplacianAt (I := I) (flowG (I := I) S) clock.time
      ((psi clock.time) • FU clock.time) x = _
    exact hLapURaw
  have hQUHeat :
      (psi' * FU clock.time x + psi clock.time * dU) -
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qU clock.time) x =
        psi' * FU clock.time x -
          2 * psi clock.time * ∑ e : Fin n,
            inner0S (I := I) (S.base.metric clock.time) x 2
              (tensor0SCurry (I := I) (M := M) 2 x
                (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
                (basis e))
              (tensor0SCurry (I := I) (M := M) 2 x
                (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
                (basis e)) := by
    have hFUHeat' : dU -
        laplacianAt (I := I) (flowG (I := I) S) clock.time
          (FU clock.time) x =
        -2 * ∑ e : Fin n,
          inner0S (I := I) (S.base.metric clock.time) x 2
            (tensor0SCurry (I := I) (M := M) 2 x
              (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
              (basis e))
            (tensor0SCurry (I := I) (M := M) 2 x
              (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
              (basis e)) := by
      simpa only [FU, flowG] using hFUHeat
    rw [hLapU]
    linear_combination psi clock.time * hFUHeat'
  have hQWTerm :
      (fun r : Real => c r * (h x * FW r x)) = fun r : Real => qW r x := rfl
  have hQWTime' : HasDerivAt (fun r : Real => qW r x)
      ((a' / clock.elapsed - a clock.time / clock.elapsed ^ 2) *
          (h x * FW clock.time x) +
        c clock.time * (h x * dW)) clock.time := by
    rw [← hQWTerm]
    exact hQWTime
  have hQWHeat' :
      ((a' / clock.elapsed - a clock.time / clock.elapsed ^ 2) *
          (h x * FW clock.time x) + c clock.time * (h x * dW)) -
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qW clock.time) x =
        ((a' * h x - a clock.time *
              laplacianAt (I := I) (flowG (I := I) S) clock.time h x) /
            clock.elapsed + a clock.time * h x / clock.elapsed ^ 2) *
          FW clock.time x := by
    change ((a' / clock.elapsed - a clock.time / clock.elapsed ^ 2) *
        (h x * FW clock.time x) + c clock.time * (h x * dW)) -
        laplacianAt (I := I) (flowG (I := I) S) clock.time
          (qW clock.time) x = _ at hQWHeat
    have hcValue : c clock.time = a clock.time / clock.elapsed := by
      simp only [c, Pi.div_apply, HarnackClock.elapsed]
    rw [hcValue] at hQWHeat
    rw [hcValue]
    rw [hQWHeat]
    field_simp [clock.elapsed_ne_zero]
    ring
  have hBaseSmooth : ContMDiff I 𝓘(Real, Real) ∞ (qBase clock.time) := by
    have hK : ContMDiff I 𝓘(Real, Real) ∞
        (hamiltonKTestScalar (I := I) S U_tensor clock.time) := by
      change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
        inner0S (I := I) (S.base.metric clock.time) y 4
          (hamiltonKField (I := I) S clock.time y)
          ((U_tensor clock.time y).product (U_tensor clock.time y)))
      simpa only [Nat.reduceAdd] using
        (inner0S_product_contMDiff (I := I) (S.base.metric clock.time)
          (hamiltonKField (I := I) S clock.time)
          (U_tensor clock.time) (U_tensor clock.time))
    have hP : ContMDiff I 𝓘(Real, Real) ∞
        (hamiltonPTestScalar (I := I) S U_tensor W clock.time) := by
      change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
        inner0S (I := I) (S.base.metric clock.time) y 3
          (hamiltonPField (I := I) (S.base.metric clock.time) y)
          ((U_tensor clock.time y).product (W clock.time y)))
      simpa only [Nat.reduceAdd] using
        (inner0S_product_contMDiff (I := I) (S.base.metric clock.time)
          (hamiltonPField (I := I) (S.base.metric clock.time))
          (U_tensor clock.time) (W clock.time))
    have hM : ContMDiff I 𝓘(Real, Real) ∞
        (hamiltonMTestScalar (I := I) S clock W clock.time) := by
      change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
        inner0S (I := I) (S.base.metric clock.time) y 2
          (hamiltonMOriginField (I := I) clock.origin clock.time
            (S.base.metric clock.time) y)
          ((W clock.time y).product (W clock.time y)))
      simpa only [Nat.reduceAdd] using
        (inner0S_product_contMDiff (I := I) (S.base.metric clock.time)
          (hamiltonMOriginField (I := I) clock.origin clock.time
            (S.base.metric clock.time))
          (W clock.time) (W clock.time))
    change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      hamiltonKTestScalar (I := I) S U_tensor clock.time y +
        2 * hamiltonPTestScalar (I := I) S U_tensor W clock.time y +
        hamiltonMTestScalar (I := I) S clock W clock.time y)
    exact (hK.add (contMDiff_const.mul hP)).add hM
  have hQWSmooth : ContMDiff I 𝓘(Real, Real) ∞ (qW clock.time) := by
    exact contMDiff_const.mul (hh.mul hFWSmooth)
  have hQUSmooth : ContMDiff I 𝓘(Real, Real) ∞ (qU clock.time) := by
    exact contMDiff_const.mul hFUSmooth
  have hBaseQWSmooth : ContMDiff I 𝓘(Real, Real) ∞
      (fun y : M => qBase clock.time y + qW clock.time y) :=
    hBaseSmooth.add hQWSmooth
  have hLapBaseQW := laplacianAt_add (I := I) (flowG (I := I) S) clock.time
    (hBaseSmooth.mdifferentiable (by simp))
    (hQWSmooth.mdifferentiable (by simp))
    (gradientFun_mdiffAt (I := I) (S.base.metric clock.time) hBaseSmooth x)
    (gradientFun_mdiffAt (I := I) (S.base.metric clock.time) hQWSmooth x)
  have hLapQ := laplacianAt_add (I := I) (flowG (I := I) S) clock.time
    (hBaseQWSmooth.mdifferentiable (by simp))
    (hQUSmooth.mdifferentiable (by simp))
    (gradientFun_mdiffAt (I := I) (S.base.metric clock.time) hBaseQWSmooth x)
    (gradientFun_mdiffAt (I := I) (S.base.metric clock.time) hQUSmooth x)
  have hLap : laplacianAt (I := I) (flowG (I := I) S) clock.time
      (q clock.time) x =
        laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qBase clock.time) x +
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qW clock.time) x +
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qU clock.time) x := by
    rw [show q clock.time = fun y : M =>
      (qBase clock.time y + qW clock.time y) + qU clock.time y by rfl,
      hLapQ]
    rw [hLapBaseQW]
  have hTimeRaw := (hBaseTime.add hQWTime').add hQUTime
  change HasDerivAt (fun r : Real => q r x) _ clock.time at hTimeRaw
  have hTime : HasDerivAt (fun r : Real => q r x)
      (deriv (fun r : Real => q r x) clock.time) clock.time := by
    exact hTimeRaw.congr_deriv hTimeRaw.deriv.symm
  have hCombined : deriv (fun r : Real => q r x) clock.time -
      laplacianAt (I := I) (flowG (I := I) S) clock.time
        (q clock.time) x =
      (hamiltonBlockJ
          (fun i j k l => S.base.rm04 clock.time x
            (vec4 (I := I) (basis i) (basis j) (basis l) (basis k)))
          (fun i j k => hamiltonPField (I := I)
            (S.base.metric clock.time) x
              (vec3 (I := I) (basis i) (basis j) (basis k)))
          (fun i j => hamiltonMOriginField (I := I) clock.origin clock.time
            (S.base.metric clock.time) x
              (vec2 (I := I) (basis i) (basis j)))
          (fun i j => U_tensor clock.time x
            (vec2 (I := I) (basis i) (basis j)))
          (fun i => W clock.time x (fun _ : Fin 1 => basis i)) +
        hamiltonBlockSigmaSquare
          (fun i j k l => S.base.rm04 clock.time x
            (vec4 (I := I) (basis i) (basis j) (basis l) (basis k)))
          (fun i j k => hamiltonPField (I := I)
            (S.base.metric clock.time) x
              (vec3 (I := I) (basis i) (basis j) (basis k)))
          (fun i j => U_tensor clock.time x
            (vec2 (I := I) (basis i) (basis j)))
          (fun i => W clock.time x (fun _ : Fin 1 => basis i))) +
        ((a' * h x - a clock.time *
              laplacianAt (I := I) (flowG (I := I) S) clock.time h x) /
            clock.elapsed + a clock.time * h x / clock.elapsed ^ 2) *
          FW clock.time x +
        psi' * FU clock.time x -
        2 * psi clock.time * ∑ e : Fin n,
          inner0S (I := I) (S.base.metric clock.time) x 2
            (tensor0SCurry (I := I) (M := M) 2 x
              (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
              (basis e))
            (tensor0SCurry (I := I) (M := M) 2 x
              (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
              (basis e)) := by
    rw [hTimeRaw.deriv, hLap]
    linear_combination hBaseHeat + hQWHeat' + hQUHeat
  let Ric : Fin n → Fin n → Real := fun p q =>
    metricRicci (I := I) (M := M) (S.base.metric clock.time) x
      (vec2 (I := I) (basis p) (basis q))
  let Wc : Fin n → Real := fun p =>
    W clock.time x (fun _ : Fin 1 => basis p)
  have hDUcomp (e i j : Fin n) :
      hamiltonTestUNablaField (I := I) S clock.time U_tensor x
          (vec3 (I := I) (basis e) (basis i) (basis j)) =
        hamiltonTestJetDU clock Ric
          (fun p q => if p = q then (1 : Real) else 0) Wc e i j := by
    change totalNabla0SFun (I := I) (M := M) 2
        (metricCov (I := I) (M := M) (S.base.metric clock.time))
        (U_tensor clock.time) x
          (vec3 (I := I) (basis e) (basis i) (basis j)) = _
    have hslots : vec3 (I := I) (basis e) (basis i) (basis j) =
        ![basis e, basis i, basis j] := by
      funext p
      fin_cases p <;> rfl
    rw [hslots, hDU]
    simp only [hamiltonTestJetDU, Ric, Wc, horth]
    have hslotsEI : vec2 (I := I) (basis e) (basis i) =
        ![basis e, basis i] := by
      funext p
      fin_cases p <;> rfl
    have hslotsEJ : vec2 (I := I) (basis e) (basis j) =
        ![basis e, basis j] := by
      funext p
      fin_cases p <;> rfl
    rw [← hslotsEI, ← hslotsEJ]
  have hWCoord : FW clock.time x = ∑ i : Fin n, (Wc i) ^ 2 := by
    simpa only [FW, Wc] using
      normSq0S_one_eq_sum_orthonormal
        (I := I) (S.base.metric clock.time) basis horth (W clock.time x)
  have hUCoord : FU clock.time x = ∑ i : Fin n, ∑ j : Fin n,
      (U_tensor clock.time x
        (vec2 (I := I) (basis i) (basis j))) ^ 2 := by
    simpa only [FU] using
      normSq0S_two_eq_sum_orthonormal
        (I := I) (S.base.metric clock.time) basis horth
          (U_tensor clock.time x)
  have hDUCoord :
      (∑ e : Fin n,
        inner0S (I := I) (S.base.metric clock.time) x 2
          (tensor0SCurry (I := I) (M := M) 2 x
            (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
            (basis e))
          (tensor0SCurry (I := I) (M := M) 2 x
            (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
            (basis e))) =
        ∑ e : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (hamiltonTestJetDU clock Ric
            (fun p q => if p = q then (1 : Real) else 0) Wc e i j) ^ 2 := by
    exact sum_inner0S_curry_three_eq_sum_sq_orthonormal
      (I := I) (S.base.metric clock.time) basis horth
      (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
      (hamiltonTestJetDU clock Ric
        (fun p q => if p = q then (1 : Real) else 0) Wc) hDUcomp
  refine ⟨?_, ?_⟩
  · exact hTime
  · rw [show (fun r : Real =>
        inner0S (I := I) (S.base.metric r) x 4
            (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
              (S.base.rm04 r) x)
            ((U_tensor r x).product (U_tensor r x)) +
          2 * inner0S (I := I) (S.base.metric r) x 3
            (hamiltonPField (I := I) (S.base.metric r) x)
            ((U_tensor r x).product (W r x)) +
          inner0S (I := I) (S.base.metric r) x 2
            (hamiltonMOriginField (I := I) clock.origin r
              (S.base.metric r) x)
            ((W r x).product (W r x)) +
          a r / (r - clock.origin) * (h x *
            normSq0S (I := I) (S.base.metric r) x 1 (W r x)) +
          psi r * normSq0S (I := I) (S.base.metric r) x 2
            (U_tensor r x)) = fun r : Real => q r x by rfl]
    rw [show (fun y : M =>
        inner0S (I := I) (S.base.metric clock.time) y 4
            (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
              (S.base.rm04 clock.time) y)
            ((U_tensor clock.time y).product (U_tensor clock.time y)) +
          2 * inner0S (I := I) (S.base.metric clock.time) y 3
            (hamiltonPField (I := I) (S.base.metric clock.time) y)
            ((U_tensor clock.time y).product (W clock.time y)) +
          inner0S (I := I) (S.base.metric clock.time) y 2
            (hamiltonMOriginField (I := I) clock.origin clock.time
              (S.base.metric clock.time) y)
            ((W clock.time y).product (W clock.time y)) +
          a clock.time / (clock.time - clock.origin) * (h y *
            normSq0S (I := I) (S.base.metric clock.time) y 1
              (W clock.time y)) +
          psi clock.time * normSq0S (I := I) (S.base.metric clock.time) y 2
            (U_tensor clock.time y)) = q clock.time by rfl]
    rw [hCombined, hWCoord, hUCoord, hDUCoord]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem scalar_time_space_product_evolution_within
    {G : MetricConnectionFamily (I := I) (M := M) ℝ}
    {t : ℝ} {x : M} {T : Set ℝ}
    (c : ℝ → ℝ) (φ : ℝ → M → ℝ) (F : ℝ → M → ℝ)
    (c' dφ dF LF : ℝ)
    (hc : HasDerivWithinAt c c' T t)
    (hφtime : HasDerivWithinAt (fun r : ℝ => φ r x) dφ T t)
    (hφ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (φ t) x)
    (hFtime : HasDerivWithinAt (fun r : ℝ => F r x) dF T t)
    (hF : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (F t) x)
    (hcross : (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
      (gradientAt (I := I) G t (F t) x) = 0)
    (hFheat : dF - laplacianAt (I := I) G t (F t) x = LF) :
    let q := fun r y => c r * (φ r y * F r y)
    let d := c' * (φ t x * F t x) + c t * (dφ * F t x + φ t x * dF)
    HasDerivWithinAt (fun r : ℝ => q r x) d T t ∧
      d - laplacianAt (I := I) G t (q t) x =
        (c' * φ t x - c t * laplacianAt (I := I) G t (φ t) x + c t * dφ) * F t x +
          c t * φ t x * LF := by
  dsimp only
  let q := fun r y => c r * (φ r y * F r y)
  let d := c' * (φ t x * F t x) + c t * (dφ * F t x + φ t x * dF)
  have htime : HasDerivWithinAt (fun r : ℝ => q r x) d T t := by
    have hprod : HasDerivWithinAt (fun r : ℝ => φ r x * F r x)
        (dφ * F t x + φ t x * dF) T t := hφtime.mul hFtime
    have hmul : HasDerivWithinAt (fun r : ℝ => c r * (φ r x * F r x))
        (c' * (φ t x * F t x) + c t * (dφ * F t x + φ t x * dF)) T t :=
      hc.mul hprod
    simpa only [q, d] using hmul
  refine ⟨htime, ?_⟩
  have hφnear : ∀ᶠ y in nhds x, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (φ t) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hφ
  have hFnear : ∀ᶠ y in nhds x, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (F t) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hF
  have hφmdiff : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y :=
    hφnear.mono fun y hy => hy.mdifferentiableAt (by decide)
  have hFmdiff : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(ℝ, ℝ) (F t) y :=
    hFnear.mono fun y hy => hy.mdifferentiableAt (by decide)
  have hprodmdiff : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z : M => φ t z * F t z) y :=
    (hφmdiff.and hFmdiff).mono fun y hy => hy.1.mul hy.2
  have hgradφ : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (φ t) y) x :=
    (gradientFun_contMDiffAt_one (I := I) (G.metric t) hφ).mdifferentiableAt (by simp)
  have hgradF : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (F t) y) x :=
    (gradientFun_contMDiffAt_one (I := I) (G.metric t) hF).mdifferentiableAt (by simp)
  have hgradprod : MDiffAt
      (T% fun y : M => gradientFun (I := I) (G.metric t) (fun z : M => φ t z * F t z) y) x :=
    mdifferentiableAt_gradientFun_mul (I := I) (G.metric t) hφmdiff hFmdiff hgradφ hgradF
  have hlapScale : laplacianAt (I := I) G t (q t) x =
      c t * laplacianAt (I := I) G t (fun z : M => φ t z * F t z) x := by
    have h := laplacianAt_smul_at (I := I) G t (c t) hprodmdiff hgradprod
    change laplacianAt (I := I) G t (fun y : M => c t * (φ t y * F t y)) x =
      c t * laplacianAt (I := I) G t (fun z : M => φ t z * F t z) x at h
    simpa only [q] using h
  have hlapMul : laplacianAt (I := I) G t (fun z : M => φ t z * F t z) x =
      φ t x * laplacianAt (I := I) G t (F t) x +
        F t x * laplacianAt (I := I) G t (φ t) x +
          2 * (G.metric t).inner x
            (gradientAt (I := I) G t (φ t) x) (gradientAt (I := I) G t (F t) x) := by
    have h := laplacian_mul_at (I := I) (G.connection t) (G.metric t) hφmdiff hFmdiff hgradφ hgradF
    simpa only [laplacianAt, gradientAt] using h
  have hlap : laplacianAt (I := I) G t (q t) x =
      c t * (φ t x * laplacianAt (I := I) G t (F t) x +
        F t x * laplacianAt (I := I) G t (φ t) x) := by
    rw [hlapScale, hlapMul, hcross]
    ring
  rw [hlap]
  linear_combination (c t * φ t x) * hFheat
omit [SigmaCompactSpace M] in
theorem hamilton_perturbed_harnack_block_exact_evolution_of_phi
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) {n : Nat}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U_tensor : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (hUskew : ∀ X Y : TangentSpace I x,
      U_tensor clock.time x ![X, Y] = -U_tensor clock.time x ![Y, X])
    (hDW : totalNabla0SFun (I := I) (M := M) 1
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (W clock.time) x = 0)
    (hDU : ∀ X Y Z : TangentSpace I x,
      totalNabla0SFun (I := I) (M := M) 2
          (metricCov (I := I) (M := M) (S.base.metric clock.time))
          (U_tensor clock.time) x ![X, Y, Z] =
        (1 / 2 : Real) *
            (metricRicci (I := I) (M := M) (S.base.metric clock.time) x
                ![X, Y] * W clock.time x (fun _ : Fin 1 => Z) -
              metricRicci (I := I) (M := M) (S.base.metric clock.time) x
                ![X, Z] * W clock.time x (fun _ : Fin 1 => Y)) +
          (1 / (4 * clock.elapsed) : Real) *
            ((S.base.metric clock.time).inner x X Y *
                W clock.time x (fun _ : Fin 1 => Z) -
              (S.base.metric clock.time).inner x X Z *
                W clock.time x (fun _ : Fin 1 => Y)))
    (hUtime : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt (fun r : Real => U_tensor r x v)
        ((Geometry.Operator.roughLap0STensor (I := I)
            (S.base.metric clock.time)
            ((CanonicalSpatialDerivs0S.ofSmoothConnection
              (I := I)
              (metricCov (I := I) (M := M) (S.base.metric clock.time))
              (metricCov_smooth (I := I) (M := M) (S.base.metric clock.time))
              (U_tensor clock.time)).nabla2A x) -
          covariantEndomorphismAction0S (I := I) (U_tensor clock.time x)
            (ricciEndAt (I := I) (S.base.metric clock.time)
              (metricRicci (I := I) (M := M)
                (S.base.metric clock.time) x)).toContinuousLinearMap) v)
        clock.time)
    (hWtime : ∀ v : Fin 1 → TangentSpace I x,
      HasDerivAt (fun r : Real => W r x v)
        ((Geometry.Operator.roughLap0STensor (I := I)
              (S.base.metric clock.time)
              ((CanonicalSpatialDerivs0S.ofSmoothConnection
                (I := I)
                (metricCov (I := I) (M := M) (S.base.metric clock.time))
                (metricCov_smooth (I := I) (M := M) (S.base.metric clock.time))
                (W clock.time)).nabla2A x) +
            (1 / clock.elapsed : Real) • W clock.time x -
          covariantEndomorphismAction0S (I := I) (W clock.time x)
            (ricciEndAt (I := I) (S.base.metric clock.time)
              (metricRicci (I := I) (M := M)
                (S.base.metric clock.time) x)).toContinuousLinearMap) v)
        clock.time)
    {T : Set Real} (hT : UniqueDiffWithinAt Real T clock.time)
    (phi : Real → M → Real) (psi : Real → Real) (phi' psi' : Real)
    (hphi : HasDerivWithinAt (fun r : Real => phi r x) phi' T clock.time)
    (hpsi : HasDerivWithinAt psi psi' T clock.time)
    (hh : ContMDiffAt I 𝓘(Real, Real) 2 (phi clock.time) x) :
    let q := fun r y =>
      inner0S (I := I) (S.base.metric r) y 4
          (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
            (S.base.rm04 r) y)
          ((U_tensor r y).product (U_tensor r y)) +
        2 * inner0S (I := I) (S.base.metric r) y 3
          (hamiltonPField (I := I) (S.base.metric r) y)
          ((U_tensor r y).product (W r y)) +
        inner0S (I := I) (S.base.metric r) y 2
          (hamiltonMOriginField (I := I) clock.origin r
            (S.base.metric r) y)
          ((W r y).product (W r y)) +
        (phi r y / (r - clock.origin)) *
          normSq0S (I := I) (S.base.metric r) y 1 (W r y) +
        psi r *
          normSq0S (I := I) (S.base.metric r) y 2 (U_tensor r y)
    HasDerivWithinAt (fun r : Real => q r x)
        (derivWithin (fun r : Real => q r x) T clock.time) T clock.time ∧
      derivWithin (fun r : Real => q r x) T clock.time -
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (q clock.time) x =
        hamiltonBlockJ
            (fun i j k l => S.base.rm04 clock.time x
              (vec4 (I := I) (basis i) (basis j) (basis l) (basis k)))
            (fun i j k => hamiltonPField (I := I)
              (S.base.metric clock.time) x
                (vec3 (I := I) (basis i) (basis j) (basis k)))
            (fun i j => hamiltonMOriginField (I := I) clock.origin clock.time
              (S.base.metric clock.time) x
                (vec2 (I := I) (basis i) (basis j)))
            (fun i j => U_tensor clock.time x
              (vec2 (I := I) (basis i) (basis j)))
            (fun i => W clock.time x (fun _ : Fin 1 => basis i)) +
          hamiltonBlockSigmaSquare
            (fun i j k l => S.base.rm04 clock.time x
              (vec4 (I := I) (basis i) (basis j) (basis l) (basis k)))
            (fun i j k => hamiltonPField (I := I)
              (S.base.metric clock.time) x
                (vec3 (I := I) (basis i) (basis j) (basis k)))
            (fun i j => U_tensor clock.time x
              (vec2 (I := I) (basis i) (basis j)))
            (fun i => W clock.time x (fun _ : Fin 1 => basis i)) +
          ((phi' -
                laplacianAt (I := I) (flowG (I := I) S) clock.time
                  (phi clock.time) x) /
              clock.elapsed + phi clock.time x / clock.elapsed ^ 2) *
            (∑ i : Fin n,
              (W clock.time x (fun _ : Fin 1 => basis i)) ^ 2) +
          psi' * (∑ i : Fin n, ∑ j : Fin n,
            (U_tensor clock.time x
              (vec2 (I := I) (basis i) (basis j))) ^ 2) -
          2 * psi clock.time *
            (∑ e : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              (hamiltonTestJetDU clock
                (fun p q => metricRicci (I := I) (M := M)
                  (S.base.metric clock.time) x
                    (vec2 (I := I) (basis p) (basis q)))
                (fun p q => if p = q then (1 : Real) else 0)
                (fun p => W clock.time x (fun _ : Fin 1 => basis p))
                e i j) ^ 2) := by
  classical
  dsimp only
  let qBase := fun r y =>
    inner0S (I := I) (S.base.metric r) y 4
        (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
          (S.base.rm04 r) y)
        ((U_tensor r y).product (U_tensor r y)) +
      2 * inner0S (I := I) (S.base.metric r) y 3
        (hamiltonPField (I := I) (S.base.metric r) y)
        ((U_tensor r y).product (W r y)) +
      inner0S (I := I) (S.base.metric r) y 2
        (hamiltonMOriginField (I := I) clock.origin r
          (S.base.metric r) y)
        ((W r y).product (W r y))
  let FW := fun r y =>
    normSq0S (I := I) (S.base.metric r) y 1 (W r y)
  let FU := fun r y =>
    normSq0S (I := I) (S.base.metric r) y 2 (U_tensor r y)
  let c : Real → Real := fun r => (r - clock.origin)⁻¹
  let qW := fun r y => c r * (phi r y * FW r y)
  let qU := fun r y => psi r * FU r y
  let q := fun r y => qBase r y + qW r y + qU r y
  obtain ⟨hBaseTime, hBaseHeat⟩ :=
    hamilton_harnack_block_exact_evolution_of_tensor_test_jet
      (I := I) S hS clock ht x basis horth U_tensor W hUskew hDW hDU
        hUtime hWtime
  obtain ⟨dW, hFWTime, hFWHeat⟩ :=
    hamiltonTestW_normSq_evolution
      (I := I) S hS clock ht x basis horth W hWtime hDW
  obtain ⟨dU, hFUTime, hFUHeat⟩ :=
    hamiltonTestU_normSq_evolution
      (I := I) S hS clock ht x basis horth U_tensor hUtime
  have hc : HasDerivWithinAt c (-(1 / clock.elapsed ^ 2)) T clock.time := by
    have hsub : HasDerivWithinAt (fun r : Real => r - clock.origin)
        (1 : Real) T clock.time :=
      (hasDerivWithinAt_id clock.time T).sub_const clock.origin
    have hinv := hsub.inv (sub_ne_zero.mpr (ne_of_gt clock.origin_lt_time))
    refine hinv.congr_deriv ?_
    simp only [HarnackClock.elapsed]
    ring
  have hFWSmooth : ContMDiff I 𝓘(Real, Real) ∞ (FW clock.time) := by
    simpa only [FW, flowG] using
      normSq0S_smooth (I := I) (S.base.metric clock.time) (W clock.time)
  have hFUSmooth : ContMDiff I 𝓘(Real, Real) ∞ (FU clock.time) := by
    simpa only [FU, flowG] using
      normSq0S_smooth (I := I) (S.base.metric clock.time) (U_tensor clock.time)
  have hFWSmoothAt : ContMDiffAt I 𝓘(Real, Real) 2 (FW clock.time) x :=
    hFWSmooth.contMDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top : (2 : ℕ∞ω) ≤ ∞)
  have hFUSmoothAt : ContMDiffAt I 𝓘(Real, Real) 2 (FU clock.time) x :=
    hFUSmooth.contMDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top : (2 : ℕ∞ω) ≤ ∞)
  have hFWgradZero : gradientFun (I := I) (S.base.metric clock.time)
      (FW clock.time) x = 0 := by
    simpa only [FW] using
      hamiltonTestW_normSq_gradient_eq_zero (I := I) S clock x W hDW
  have hWCross : (S.base.metric clock.time).inner x
      (gradientFun (I := I) (S.base.metric clock.time) (phi clock.time) x)
      (gradientFun (I := I) (S.base.metric clock.time) (FW clock.time) x) = 0 := by
    rw [hFWgradZero]
    simp
  obtain ⟨hQWTime, hQWHeatRaw⟩ :=
    scalar_time_space_product_evolution_within
      (I := I) (G := flowG (I := I) S) (t := clock.time) (x := x) (T := T)
      c phi FW (-(1 / clock.elapsed ^ 2)) phi' dW
      ((2 / clock.elapsed) * FW clock.time x)
      hc hphi hh hFWTime.hasDerivWithinAt hFWSmoothAt hWCross hFWHeat
  have hqW : qW clock.time =
      (fun r y => c r * (phi r y * FW r y)) clock.time := rfl
  have hQWHeat :
      (-(1 / clock.elapsed ^ 2) * (phi clock.time x * FW clock.time x) +
        c clock.time * (phi' * FW clock.time x + phi clock.time x * dW)) -
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qW clock.time) x =
        ((phi' - laplacianAt (I := I) (flowG (I := I) S) clock.time
              (phi clock.time) x) / clock.elapsed +
            phi clock.time x / clock.elapsed ^ 2) * FW clock.time x := by
    rw [hqW, hQWHeatRaw]
    have hcValue : c clock.time = 1 / clock.elapsed := by
      simp only [c, HarnackClock.elapsed, one_div]
    rw [hcValue]
    field_simp [clock.elapsed_ne_zero]
    ring
  have hOneSmooth : ContMDiff I 𝓘(Real, Real) ∞ (fun _ : M => (1 : Real)) :=
    contMDiff_const
  have hOneSmoothAt : ContMDiffAt I 𝓘(Real, Real) 2 (fun _ : M => (1 : Real)) x :=
    hOneSmooth.contMDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top : (2 : ℕ∞ω) ≤ ∞)
  have hUCross : (S.base.metric clock.time).inner x
      (gradientFun (I := I) (S.base.metric clock.time)
        (fun _ : M => (1 : Real)) x)
      (gradientFun (I := I) (S.base.metric clock.time) (FU clock.time) x) = 0 := by
    rw [gradientFun_const]
    simp
  obtain ⟨hQUTimeRaw, _⟩ :=
    scalar_time_space_product_evolution_within
      (I := I) (G := flowG (I := I) S) (t := clock.time) (x := x) (T := T)
      psi (fun _ : Real => fun _ : M => (1 : Real)) FU psi' 0 dU
      (-2 * ∑ e : Fin n,
        inner0S (I := I) (S.base.metric clock.time) x 2
          (tensor0SCurry (I := I) (M := M) 2 x
            (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
            (basis e))
          (tensor0SCurry (I := I) (M := M) 2 x
            (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
            (basis e)))
      hpsi (hasDerivWithinAt_const clock.time T (1 : Real)) hOneSmoothAt
      hFUTime.hasDerivWithinAt hFUSmoothAt hUCross hFUHeat
  have hQUTerm : (fun r : Real => psi r * ((1 : Real) * FU r x)) =
      fun r : Real => qU r x := by
    funext r
    simp only [qU, one_mul]
  have hQUTime : HasDerivWithinAt (fun r : Real => qU r x)
      (psi' * FU clock.time x + psi clock.time * dU) T clock.time := by
    rw [← hQUTerm]
    simpa only [one_mul, zero_mul, zero_add, add_zero] using hQUTimeRaw
  have hLapURaw := laplacianAt_smul (I := I) (flowG (I := I) S)
    clock.time (psi clock.time)
    (hFUSmooth.mdifferentiable (by simp))
    (gradientFun_mdiffAt (I := I) (S.base.metric clock.time) hFUSmooth x)
  have hLapU : laplacianAt (I := I) (flowG (I := I) S) clock.time
      (qU clock.time) x =
        psi clock.time * laplacianAt (I := I) (flowG (I := I) S)
          clock.time (FU clock.time) x := by
    change laplacianAt (I := I) (flowG (I := I) S) clock.time
      ((psi clock.time) • FU clock.time) x = _
    exact hLapURaw
  have hQUHeat :
      (psi' * FU clock.time x + psi clock.time * dU) -
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qU clock.time) x =
        psi' * FU clock.time x -
          2 * psi clock.time * ∑ e : Fin n,
            inner0S (I := I) (S.base.metric clock.time) x 2
              (tensor0SCurry (I := I) (M := M) 2 x
                (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
                (basis e))
              (tensor0SCurry (I := I) (M := M) 2 x
                (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
                (basis e)) := by
    have hFUHeat' : dU -
        laplacianAt (I := I) (flowG (I := I) S) clock.time
          (FU clock.time) x =
        -2 * ∑ e : Fin n,
          inner0S (I := I) (S.base.metric clock.time) x 2
            (tensor0SCurry (I := I) (M := M) 2 x
              (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
              (basis e))
            (tensor0SCurry (I := I) (M := M) 2 x
              (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
              (basis e)) := by
      simpa only [FU, flowG] using hFUHeat
    rw [hLapU]
    linear_combination psi clock.time * hFUHeat'
  have hBaseSmooth : ContMDiff I 𝓘(Real, Real) ∞ (qBase clock.time) := by
    have hK : ContMDiff I 𝓘(Real, Real) ∞
        (hamiltonKTestScalar (I := I) S U_tensor clock.time) := by
      change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
        inner0S (I := I) (S.base.metric clock.time) y 4
          (hamiltonKField (I := I) S clock.time y)
          ((U_tensor clock.time y).product (U_tensor clock.time y)))
      simpa only [Nat.reduceAdd] using
        (inner0S_product_contMDiff (I := I) (S.base.metric clock.time)
          (hamiltonKField (I := I) S clock.time)
          (U_tensor clock.time) (U_tensor clock.time))
    have hP : ContMDiff I 𝓘(Real, Real) ∞
        (hamiltonPTestScalar (I := I) S U_tensor W clock.time) := by
      change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
        inner0S (I := I) (S.base.metric clock.time) y 3
          (hamiltonPField (I := I) (S.base.metric clock.time) y)
          ((U_tensor clock.time y).product (W clock.time y)))
      simpa only [Nat.reduceAdd] using
        (inner0S_product_contMDiff (I := I) (S.base.metric clock.time)
          (hamiltonPField (I := I) (S.base.metric clock.time))
          (U_tensor clock.time) (W clock.time))
    have hM : ContMDiff I 𝓘(Real, Real) ∞
        (hamiltonMTestScalar (I := I) S clock W clock.time) := by
      change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
        inner0S (I := I) (S.base.metric clock.time) y 2
          (hamiltonMOriginField (I := I) clock.origin clock.time
            (S.base.metric clock.time) y)
          ((W clock.time y).product (W clock.time y)))
      simpa only [Nat.reduceAdd] using
        (inner0S_product_contMDiff (I := I) (S.base.metric clock.time)
          (hamiltonMOriginField (I := I) clock.origin clock.time
            (S.base.metric clock.time))
          (W clock.time) (W clock.time))
    change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      hamiltonKTestScalar (I := I) S U_tensor clock.time y +
        2 * hamiltonPTestScalar (I := I) S U_tensor W clock.time y +
        hamiltonMTestScalar (I := I) S clock W clock.time y)
    exact (hK.add (contMDiff_const.mul hP)).add hM
  have hQUSmooth : ContMDiff I 𝓘(Real, Real) ∞ (qU clock.time) := by
    exact contMDiff_const.mul hFUSmooth
  have hQWprodSmooth : ContMDiffAt I 𝓘(Real, Real) 2
      (fun y : M => phi clock.time y * FW clock.time y) x :=
    (hh.mul hFWSmoothAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp only [Pi.mul_apply])
  have hQWSmooth : ContMDiffAt I 𝓘(Real, Real) 2 (qW clock.time) x := by
    refine ((contMDiffAt_const : ContMDiffAt I 𝓘(Real, Real) 2
      (fun _ : M => c clock.time) x).mul hQWprodSmooth).congr_of_eventuallyEq ?_
    filter_upwards with y
    simp only [qW, Pi.mul_apply]
  have hQWmdiff : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(Real, Real) (qW clock.time) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hQWSmooth
      |>.mono fun y hy => hy.mdifferentiableAt (by decide)
  have hphi_md : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(Real, Real) (phi clock.time) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hh
      |>.mono fun y hy => hy.mdifferentiableAt (by decide)
  have hFW_md : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(Real, Real) (FW clock.time) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hFWSmoothAt
      |>.mono fun y hy => hy.mdifferentiableAt (by decide)
  have hphi_grad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (S.base.metric clock.time) (phi clock.time) y) x :=
    (gradientFun_contMDiffAt_one (I := I) (S.base.metric clock.time) hh)
      |>.mdifferentiableAt (by simp)
  have hFW_grad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (S.base.metric clock.time) (FW clock.time) y) x :=
    gradientFun_mdiffAt (I := I) (S.base.metric clock.time) hFWSmooth x
  have hQWprodm : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real)
      (fun z : M => phi clock.time z * FW clock.time z) y := by
    filter_upwards [hphi_md, hFW_md] with y h1 h2
    exact (h1.mul h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp only [Pi.mul_apply])
  have hQWprodgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (S.base.metric clock.time)
        (fun z : M => phi clock.time z * FW clock.time z) y) x :=
    mdifferentiableAt_gradientFun_mul (I := I) (S.base.metric clock.time)
      hphi_md hFW_md hphi_grad hFW_grad
  have hQWgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (S.base.metric clock.time) (qW clock.time) y) x :=
    mdifferentiableAt_gradientFun_const_mul (I := I) (S.base.metric clock.time)
      (c clock.time) hQWprodm hQWprodgrad
  have hBaseM : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(Real, Real) (qBase clock.time) y :=
    Filter.Eventually.of_forall fun y => hBaseSmooth.mdifferentiable (by simp) y
  have hUM : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(Real, Real) (qU clock.time) y :=
    Filter.Eventually.of_forall fun y => hQUSmooth.mdifferentiable (by simp) y
  have hBaseGrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (S.base.metric clock.time) (qBase clock.time) y) x :=
    gradientFun_mdiffAt (I := I) (S.base.metric clock.time) hBaseSmooth x
  have hUGrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (S.base.metric clock.time) (qU clock.time) y) x :=
    gradientFun_mdiffAt (I := I) (S.base.metric clock.time) hQUSmooth x
  have hBaseQWm : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => qBase clock.time y + qW clock.time y) y := by
    filter_upwards [hBaseM, hQWmdiff] with y h1 h2
    exact (h1.add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp only [Pi.add_apply])
  have hBaseQWgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (S.base.metric clock.time)
        (fun y : M => qBase clock.time y + qW clock.time y) y) x :=
    mdifferentiableAt_gradientFun_add (I := I) (S.base.metric clock.time)
      hBaseM hQWmdiff hBaseGrad hQWgrad
  have hLapBaseQW :
      laplacianAt (I := I) (flowG (I := I) S) clock.time
          (fun y : M => qBase clock.time y + qW clock.time y) x =
        laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qBase clock.time) x +
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qW clock.time) x := by
    simpa only [laplacianAt] using
      laplacian_add_at (I := I) ((flowG (I := I) S).connection clock.time)
        ((flowG (I := I) S).metric clock.time) hBaseM hQWmdiff hBaseGrad hQWgrad
  have hLapQ :
      laplacianAt (I := I) (flowG (I := I) S) clock.time
          (fun y : M => (qBase clock.time y + qW clock.time y) +
            qU clock.time y) x =
        laplacianAt (I := I) (flowG (I := I) S) clock.time
            (fun y : M => qBase clock.time y + qW clock.time y) x +
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qU clock.time) x := by
    simpa only [laplacianAt] using
      laplacian_add_at (I := I) ((flowG (I := I) S).connection clock.time)
        ((flowG (I := I) S).metric clock.time) hBaseQWm hUM hBaseQWgrad hUGrad
  have hqsplit : q clock.time = fun y : M =>
      (qBase clock.time y + qW clock.time y) + qU clock.time y := rfl
  have hLap : laplacianAt (I := I) (flowG (I := I) S) clock.time
      (q clock.time) x =
        laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qBase clock.time) x +
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qW clock.time) x +
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qU clock.time) x := by
    rw [hqsplit, hLapQ, hLapBaseQW]
  have hTimeRaw := (hBaseTime.hasDerivWithinAt.add hQWTime).add hQUTime
  change HasDerivWithinAt (fun r : Real => q r x) _ T clock.time at hTimeRaw
  have hTime : HasDerivWithinAt (fun r : Real => q r x)
      (derivWithin (fun r : Real => q r x) T clock.time) T clock.time := by
    exact hTimeRaw.congr_deriv (hTimeRaw.derivWithin hT).symm
  have hCombined : derivWithin (fun r : Real => q r x) T clock.time -
      laplacianAt (I := I) (flowG (I := I) S) clock.time
        (q clock.time) x =
      (hamiltonBlockJ
          (fun i j k l => S.base.rm04 clock.time x
            (vec4 (I := I) (basis i) (basis j) (basis l) (basis k)))
          (fun i j k => hamiltonPField (I := I)
            (S.base.metric clock.time) x
              (vec3 (I := I) (basis i) (basis j) (basis k)))
          (fun i j => hamiltonMOriginField (I := I) clock.origin clock.time
            (S.base.metric clock.time) x
              (vec2 (I := I) (basis i) (basis j)))
          (fun i j => U_tensor clock.time x
            (vec2 (I := I) (basis i) (basis j)))
          (fun i => W clock.time x (fun _ : Fin 1 => basis i)) +
        hamiltonBlockSigmaSquare
          (fun i j k l => S.base.rm04 clock.time x
            (vec4 (I := I) (basis i) (basis j) (basis l) (basis k)))
          (fun i j k => hamiltonPField (I := I)
            (S.base.metric clock.time) x
              (vec3 (I := I) (basis i) (basis j) (basis k)))
          (fun i j => U_tensor clock.time x
            (vec2 (I := I) (basis i) (basis j)))
          (fun i => W clock.time x (fun _ : Fin 1 => basis i))) +
        ((phi' - laplacianAt (I := I) (flowG (I := I) S) clock.time
              (phi clock.time) x) / clock.elapsed +
            phi clock.time x / clock.elapsed ^ 2) *
          FW clock.time x +
        psi' * FU clock.time x -
        2 * psi clock.time * ∑ e : Fin n,
          inner0S (I := I) (S.base.metric clock.time) x 2
            (tensor0SCurry (I := I) (M := M) 2 x
              (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
              (basis e))
            (tensor0SCurry (I := I) (M := M) 2 x
              (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
              (basis e)) := by
    rw [hTimeRaw.derivWithin hT, hLap]
    linear_combination hBaseHeat + hQWHeat + hQUHeat
  let Ric : Fin n → Fin n → Real := fun p q =>
    metricRicci (I := I) (M := M) (S.base.metric clock.time) x
      (vec2 (I := I) (basis p) (basis q))
  let Wc : Fin n → Real := fun p =>
    W clock.time x (fun _ : Fin 1 => basis p)
  have hDUcomp (e i j : Fin n) :
      hamiltonTestUNablaField (I := I) S clock.time U_tensor x
          (vec3 (I := I) (basis e) (basis i) (basis j)) =
        hamiltonTestJetDU clock Ric
          (fun p q => if p = q then (1 : Real) else 0) Wc e i j := by
    change totalNabla0SFun (I := I) (M := M) 2
        (metricCov (I := I) (M := M) (S.base.metric clock.time))
        (U_tensor clock.time) x
          (vec3 (I := I) (basis e) (basis i) (basis j)) = _
    have hslots : vec3 (I := I) (basis e) (basis i) (basis j) =
        ![basis e, basis i, basis j] := by
      funext p
      fin_cases p <;> rfl
    rw [hslots, hDU]
    simp only [hamiltonTestJetDU, Ric, Wc, horth]
    have hslotsEI : vec2 (I := I) (basis e) (basis i) =
        ![basis e, basis i] := by
      funext p
      fin_cases p <;> rfl
    have hslotsEJ : vec2 (I := I) (basis e) (basis j) =
        ![basis e, basis j] := by
      funext p
      fin_cases p <;> rfl
    rw [← hslotsEI, ← hslotsEJ]
  have hWCoord : FW clock.time x = ∑ i : Fin n, (Wc i) ^ 2 := by
    simpa only [FW, Wc] using
      normSq0S_one_eq_sum_orthonormal
        (I := I) (S.base.metric clock.time) basis horth (W clock.time x)
  have hUCoord : FU clock.time x = ∑ i : Fin n, ∑ j : Fin n,
      (U_tensor clock.time x
        (vec2 (I := I) (basis i) (basis j))) ^ 2 := by
    simpa only [FU] using
      normSq0S_two_eq_sum_orthonormal
        (I := I) (S.base.metric clock.time) basis horth
          (U_tensor clock.time x)
  have hDUCoord :
      (∑ e : Fin n,
        inner0S (I := I) (S.base.metric clock.time) x 2
          (tensor0SCurry (I := I) (M := M) 2 x
            (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
            (basis e))
          (tensor0SCurry (I := I) (M := M) 2 x
            (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
            (basis e))) =
        ∑ e : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (hamiltonTestJetDU clock Ric
            (fun p q => if p = q then (1 : Real) else 0) Wc e i j) ^ 2 := by
    exact sum_inner0S_curry_three_eq_sum_sq_orthonormal
      (I := I) (S.base.metric clock.time) basis horth
      (hamiltonTestUNablaField (I := I) S clock.time U_tensor x)
      (hamiltonTestJetDU clock Ric
        (fun p q => if p = q then (1 : Real) else 0) Wc) hDUcomp
  have hQConvTime : (fun r : Real =>
      inner0S (I := I) (S.base.metric r) x 4
          (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
            (S.base.rm04 r) x)
          ((U_tensor r x).product (U_tensor r x)) +
        2 * inner0S (I := I) (S.base.metric r) x 3
          (hamiltonPField (I := I) (S.base.metric r) x)
          ((U_tensor r x).product (W r x)) +
        inner0S (I := I) (S.base.metric r) x 2
          (hamiltonMOriginField (I := I) clock.origin r
            (S.base.metric r) x)
          ((W r x).product (W r x)) +
        (phi r x / (r - clock.origin)) *
          normSq0S (I := I) (S.base.metric r) x 1 (W r x) +
        psi r * normSq0S (I := I) (S.base.metric r) x 2
          (U_tensor r x)) = fun r : Real => q r x := by
    funext r
    simp only [q, qBase, qW, qU, FW, FU, c, div_eq_mul_inv]
    ring
  have hQConvSpace : (fun y : M =>
      inner0S (I := I) (S.base.metric clock.time) y 4
          (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
            (S.base.rm04 clock.time) y)
          ((U_tensor clock.time y).product (U_tensor clock.time y)) +
        2 * inner0S (I := I) (S.base.metric clock.time) y 3
          (hamiltonPField (I := I) (S.base.metric clock.time) y)
          ((U_tensor clock.time y).product (W clock.time y)) +
        inner0S (I := I) (S.base.metric clock.time) y 2
          (hamiltonMOriginField (I := I) clock.origin clock.time
            (S.base.metric clock.time) y)
          ((W clock.time y).product (W clock.time y)) +
        (phi clock.time y / (clock.time - clock.origin)) *
          normSq0S (I := I) (S.base.metric clock.time) y 1
            (W clock.time y) +
        psi clock.time * normSq0S (I := I) (S.base.metric clock.time) y 2
          (U_tensor clock.time y)) = q clock.time := by
    funext y
    simp only [q, qBase, qW, qU, FW, FU, c, div_eq_mul_inv]
    ring
  refine ⟨?_, ?_⟩
  · rw [hQConvTime]
    exact hTime
  · rw [hQConvTime, hQConvSpace, hCombined, hWCoord, hUCoord, hDUCoord]

omit [SigmaCompactSpace M] in
private theorem hamilton_perturbed_harnack_block_exact_evolution
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) {n : Nat}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U₀ : HamiltonHarnackTwoForm (TangentSpace I x))
    (W₀ : StrongDual Real (TangentSpace I x))
    (a psi : Real → Real) (h : M → Real) (a' psi' : Real)
    (ha : HasDerivAt a a' clock.time)
    (hpsi : HasDerivAt psi psi' clock.time)
    (hh : ContMDiff I 𝓘(Real, Real) ∞ h) :
    ∃ (U : ∀ (_ : Real) (y : M),
        HamiltonHarnackTwoForm (TangentSpace I y))
      (U_tensor : Real →
        Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
      (W : Real →
        Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1),
      (∀ r y, (U r y).toTensor0S = U_tensor r y) ∧
      ContMDiff (I.prod 𝓘(Real, Real))
        (I.prod 𝓘(Real, Tensor0SModel 2 Real E)) ∞
        (fun p : M × Real =>
          (⟨p.1, U_tensor p.2 p.1⟩ :
            Bundle.TotalSpace (Tensor0SModel 2 Real E)
              (fun y : M => Tensor0SSpace 2 I y))) ∧
      ContMDiff (I.prod 𝓘(Real, Real))
        (I.prod 𝓘(Real, Tensor0SModel 1 Real E)) ∞
        (fun p : M × Real =>
          (⟨p.1, W p.2 p.1⟩ :
            Bundle.TotalSpace (Tensor0SModel 1 Real E)
              (fun y : M => Tensor0SSpace 1 I y))) ∧
      U clock.time x = U₀ ∧
      (∀ Z : TangentSpace I x,
        W clock.time x (fun _ : Fin 1 => Z) = W₀ Z) ∧
      let q := fun r y =>
        inner0S (I := I) (S.base.metric r) y 4
            (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
              (S.base.rm04 r) y)
            ((U_tensor r y).product (U_tensor r y)) +
          2 * inner0S (I := I) (S.base.metric r) y 3
            (hamiltonPField (I := I) (S.base.metric r) y)
            ((U_tensor r y).product (W r y)) +
          inner0S (I := I) (S.base.metric r) y 2
            (hamiltonMOriginField (I := I) clock.origin r
              (S.base.metric r) y)
            ((W r y).product (W r y)) +
          (a r / (r - clock.origin)) *
            (h y * normSq0S (I := I) (S.base.metric r) y 1 (W r y)) +
          psi r *
            normSq0S (I := I) (S.base.metric r) y 2 (U_tensor r y)
      HasDerivAt (fun r : Real => q r x)
          (deriv (fun r : Real => q r x) clock.time) clock.time ∧
        deriv (fun r : Real => q r x) clock.time -
            laplacianAt (I := I) (flowG (I := I) S) clock.time
              (q clock.time) x =
          hamiltonBlockJ
              (fun i j k l => S.base.rm04 clock.time x
                (vec4 (I := I) (basis i) (basis j) (basis l) (basis k)))
              (fun i j k => hamiltonPField (I := I)
                (S.base.metric clock.time) x
                  (vec3 (I := I) (basis i) (basis j) (basis k)))
              (fun i j => hamiltonMOriginField (I := I)
                clock.origin clock.time (S.base.metric clock.time) x
                  (vec2 (I := I) (basis i) (basis j)))
              (fun i j => U₀ ![basis i, basis j])
              (fun i => W₀ (basis i)) +
            hamiltonBlockSigmaSquare
              (fun i j k l => S.base.rm04 clock.time x
                (vec4 (I := I) (basis i) (basis j) (basis l) (basis k)))
              (fun i j k => hamiltonPField (I := I)
                (S.base.metric clock.time) x
                  (vec3 (I := I) (basis i) (basis j) (basis k)))
              (fun i j => U₀ ![basis i, basis j])
              (fun i => W₀ (basis i)) +
            ((a' * h x - a clock.time *
                  laplacianAt (I := I) (flowG (I := I) S) clock.time h x) /
                clock.elapsed + a clock.time * h x / clock.elapsed ^ 2) *
              (∑ i : Fin n, (W₀ (basis i)) ^ 2) +
            psi' * (∑ i : Fin n, ∑ j : Fin n,
              (U₀ ![basis i, basis j]) ^ 2) -
            2 * psi clock.time *
              (∑ e : Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (hamiltonTestJetDU clock
                  (fun p q => metricRicci (I := I) (M := M)
                    (S.base.metric clock.time) x
                      (vec2 (I := I) (basis p) (basis q)))
                  (fun p q => if p = q then (1 : Real) else 0)
                  (fun p => W₀ (basis p)) e i j) ^ 2) := by
  classical
  have hmc : IsMetricCompatible (I := I)
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (S.base.metric clock.time) := by
    simpa [metricCov] using
      leviCivitaConnectionOfMetric_isMetricCompatible
        (I := I) (S.base.metric clock.time)
  obtain ⟨U, U_tensor, W, hU_tensor, hUjoint, hWjoint, hUvalue, hWvalue,
      hDW, hDU, hUtime, hWtime⟩ :=
    hamilton_test_jet_realization
      (I := I)
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (metricCov_smooth (I := I) (M := M) (S.base.metric clock.time))
      (S.base.metric clock.time) hmc x clock
      (metricRicci (I := I) (M := M) (S.base.metric clock.time) x) U₀ W₀
  have hDU' : ∀ X Y Z : TangentSpace I x,
      totalNabla0SFun (I := I) (M := M) 2
          (metricCov (I := I) (M := M) (S.base.metric clock.time))
          (U_tensor clock.time) x ![X, Y, Z] =
        (1 / 2 : Real) *
            (metricRicci (I := I) (M := M) (S.base.metric clock.time) x
                ![X, Y] * W clock.time x (fun _ : Fin 1 => Z) -
              metricRicci (I := I) (M := M) (S.base.metric clock.time) x
                ![X, Z] * W clock.time x (fun _ : Fin 1 => Y)) +
          (1 / (4 * clock.elapsed) : Real) *
            ((S.base.metric clock.time).inner x X Y *
                W clock.time x (fun _ : Fin 1 => Z) -
              (S.base.metric clock.time).inner x X Z *
                W clock.time x (fun _ : Fin 1 => Y)) := by
    intro X Y Z
    simpa only [hWvalue] using hDU X Y Z
  have hexact := hamilton_perturbed_harnack_block_exact_evolution_of_test_jet
    (I := I) S hS clock ht x basis horth U U_tensor W hU_tensor hDW hDU'
      hUtime hWtime a psi h a' psi' ha hpsi hh
  have hUcomp (i j : Fin n) :
      U_tensor clock.time x (vec2 (I := I) (basis i) (basis j)) =
        U₀ ![basis i, basis j] := by
    rw [← hU_tensor clock.time x, hUvalue]
    simp only [HamiltonHarnackTwoForm.toTensor0S_apply]
    congr 1
    funext k
    fin_cases k <;> rfl
  refine ⟨U, U_tensor, W, hU_tensor, hUjoint, hWjoint, hUvalue, hWvalue, ?_⟩
  simpa only [hUcomp, hWvalue] using hexact

omit [CompleteSpace E] [SigmaCompactSpace M] in
private theorem exists_contMDiff_eqOn_nhd_of_contMDiffOn
    (f : M → Real) (U : Set M) (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(Real, Real) ∞ f U) (x : M) (hx : x ∈ U) :
    ∃ f' : M → Real,
      ContMDiff I 𝓘(Real, Real) ∞ f' ∧ ∀ᶠ y in nhds x, f' y = f y := by
  obtain ⟨χ, -, hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
      (hU.mem_nhds hx)
  let f' : M → Real := fun y => χ y * f y
  have hf' : ContMDiff I 𝓘(Real, Real) ∞ f' := by
    apply contMDiff_of_tsupport
    intro y hy
    have hyχ : y ∈ tsupport (fun z : M => χ z) :=
      tsupport_mul_subset_left hy
    have hyU : y ∈ U := hχ hyχ
    exact χ.contMDiffAt.mul
      ((hf y hyU).contMDiffAt (hU.mem_nhds hyU))
  refine ⟨f', hf', ?_⟩
  filter_upwards [χ.eventuallyEq_one] with y hy
  change (χ : M → Real) y = 1 at hy
  simp only [f', hy, one_mul]

omit [FiniteDimensional Real E] [CompleteSpace E] [SigmaCompactSpace M]
    [T2Space M] in
private theorem tensor0SOneFormToStrongDual_apply {x : M}
    (W : Tensor0SSpace 1 I x) (X : TangentSpace I x) :
    tensor0SOneFormToStrongDual (I := I) W X =
      W (fun _ : Fin 1 => X) := by
  change W (Fin.insertNth 0 X 0) = W (fun _ : Fin 1 => X)
  congr 1
  funext i
  fin_cases i
  rfl

omit [SigmaCompactSpace M] in
private theorem hamilton_perturbed_test_scalar_contMDiff
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (origin r : Real)
    (U : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (a psi : Real) (h : M → Real)
    (hh : ContMDiff I 𝓘(Real, Real) ∞ h) :
    ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      inner0S (I := I) (S.base.metric r) y 4
          (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
            (S.base.rm04 r) y)
          ((U y).product (U y)) +
        2 * inner0S (I := I) (S.base.metric r) y 3
          (hamiltonPField (I := I) (S.base.metric r) y)
          ((U y).product (W y)) +
        inner0S (I := I) (S.base.metric r) y 2
          (hamiltonMOriginField (I := I) origin r
            (S.base.metric r) y)
          ((W y).product (W y)) +
        a / (r - origin) *
          (h y * normSq0S (I := I) (S.base.metric r) y 1 (W y)) +
        psi * normSq0S (I := I) (S.base.metric r) y 2 (U y)) := by
  have hK : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      inner0S (I := I) (S.base.metric r) y 4
        (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
          (S.base.rm04 r) y)
        ((U y).product (U y))) := by
    simpa only [Nat.reduceAdd] using
      (inner0S_product_contMDiff (I := I) (S.base.metric r)
        (Tensor0SField.domDomCongr ∞ curvatureSlotSwap (S.base.rm04 r)) U U)
  have hP : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      inner0S (I := I) (S.base.metric r) y 3
        (hamiltonPField (I := I) (S.base.metric r) y)
        ((U y).product (W y))) := by
    simpa only [Nat.reduceAdd] using
      (inner0S_product_contMDiff (I := I) (S.base.metric r)
        (hamiltonPField (I := I) (S.base.metric r)) U W)
  have hM : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      inner0S (I := I) (S.base.metric r) y 2
        (hamiltonMOriginField (I := I) origin r (S.base.metric r) y)
        ((W y).product (W y))) := by
    simpa only [Nat.reduceAdd] using
      (inner0S_product_contMDiff (I := I) (S.base.metric r)
        (hamiltonMOriginField (I := I) origin r (S.base.metric r)) W W)
  have hW : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      normSq0S (I := I) (S.base.metric r) y 1 (W y)) :=
    normSq0S_smooth (I := I) (S.base.metric r) W
  have hU : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      normSq0S (I := I) (S.base.metric r) y 2 (U y)) :=
    normSq0S_smooth (I := I) (S.base.metric r) U
  exact (((hK.add (contMDiff_const.mul hP)).add hM).add
    (contMDiff_const.mul (hh.mul hW))).add (contMDiff_const.mul hU)

omit [CompleteSpace E] [SigmaCompactSpace M] in
private theorem tensor0S_family_eventually_ne_zero
    {s : Nat} (t : Real) (x : M)
    (A : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ s)
    (hAjoint : ContMDiff (I.prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Tensor0SModel s Real E)) ∞
      (fun p : M × Real ↦
        (⟨p.1, A p.2 p.1⟩ :
          Bundle.TotalSpace (Tensor0SModel s Real E)
            (fun y : M ↦ Tensor0SSpace s I y))))
    (hne : A t x ≠ 0) :
    ∀ᶠ p in nhds (t, x), A p.1 p.2 ≠ 0 := by
  have hswap : Continuous (fun p : Real × M ↦ (p.2, p.1)) :=
    continuous_snd.prodMk continuous_fst
  have htotal : Continuous (fun p : Real × M ↦
      (Bundle.TotalSpace.mk' (Tensor0SModel s Real E) p.2
        (A p.1 p.2) :
          Bundle.TotalSpace (Tensor0SModel s Real E)
            (fun y : M ↦ Tensor0SSpace s I y))) :=
    hAjoint.continuous.comp hswap
  have hzero : Continuous (fun p : Real × M ↦
      Bundle.zeroSection (Tensor0SModel s Real E)
        (fun y : M ↦ Tensor0SSpace s I y) p.2) :=
    (continuous_zeroSection Real
      (F := Tensor0SModel s Real E)
      (E := fun y : M ↦ Tensor0SSpace s I y)).comp continuous_snd
  have hpoint :
      (Bundle.TotalSpace.mk' (Tensor0SModel s Real E) x (A t x) :
          Bundle.TotalSpace (Tensor0SModel s Real E)
            (fun y : M ↦ Tensor0SSpace s I y)) ≠
        Bundle.zeroSection (Tensor0SModel s Real E)
          (fun y : M ↦ Tensor0SSpace s I y) x := by
    intro hzeroEq
    apply hne
    exact Bundle.TotalSpace.mk_inj.mp hzeroEq
  have hnear : ∀ᶠ p in nhds (t, x),
      (Bundle.TotalSpace.mk' (Tensor0SModel s Real E) p.2 (A p.1 p.2) :
          Bundle.TotalSpace (Tensor0SModel s Real E)
            (fun y : M ↦ Tensor0SSpace s I y)) ≠
        Bundle.zeroSection (Tensor0SModel s Real E)
          (fun y : M ↦ Tensor0SSpace s I y) p.2 :=
    (htotal.continuousAt.ne_iff_eventually_ne hzero.continuousAt).mp hpoint
  filter_upwards [hnear] with p hp
  intro hpzero
  apply hp
  rw [hpzero]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] in
private theorem hamilton_test_carrier_eventually_ne_zero
    (t : Real) (x : M)
    (U : ∀ (_ : Real) (y : M),
      HamiltonHarnackTwoForm (TangentSpace I y))
    (U_tensor : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (hU_tensor : ∀ r y, (U r y).toTensor0S = U_tensor r y)
    (hUjoint : ContMDiff (I.prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Tensor0SModel 2 Real E)) ∞
      (fun p : M × Real ↦
        (⟨p.1, U_tensor p.2 p.1⟩ :
          Bundle.TotalSpace (Tensor0SModel 2 Real E)
            (fun y : M ↦ Tensor0SSpace 2 I y))))
    (hWjoint : ContMDiff (I.prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Tensor0SModel 1 Real E)) ∞
      (fun p : M × Real ↦
        (⟨p.1, W p.2 p.1⟩ :
          Bundle.TotalSpace (Tensor0SModel 1 Real E)
            (fun y : M ↦ Tensor0SSpace 1 I y))))
    (hne : (U t x, W t x) ≠ 0) :
    ∀ᶠ p in nhds (t, x), (U p.1 p.2, W p.1 p.2) ≠ 0 := by
  by_cases hUzero : U t x = 0
  · have hWne : W t x ≠ 0 := by
      intro hWzero
      apply hne
      exact Prod.ext hUzero hWzero
    have hnear := tensor0S_family_eventually_ne_zero
      (I := I) t x W hWjoint hWne
    filter_upwards [hnear] with p hp
    intro hzero
    exact hp (congrArg Prod.snd hzero)
  · have hUTensorNe : U_tensor t x ≠ 0 := by
      rw [← hU_tensor t x]
      exact harnackTwoForm_toTensor0S_ne_zero (I := I) hUzero
    have hnear := tensor0S_family_eventually_ne_zero
      (I := I) t x U_tensor hUjoint hUTensorNe
    filter_upwards [hnear] with p hp
    intro hzero
    apply hp
    have hUzeroAt : U p.1 p.2 = 0 := congrArg Prod.fst hzero
    rw [← hU_tensor p.1 p.2, hUzeroAt]
    exact map_zero _

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_weighted_two_mul_le
    {N B psi u w : Real}
    (hN : 0 < N) (hpsi : 0 < psi) :
    2 * B * u * w <=
      psi / (2 * N) * u ^ 2 + 2 * N * B ^ 2 / psi * w ^ 2 := by
  have hden : 0 < 2 * N * psi := by positivity
  have hscaled :
      (2 * N * psi) * (2 * B * u * w) <=
        (2 * N * psi) *
          (psi / (2 * N) * u ^ 2 + 2 * N * B ^ 2 / psi * w ^ 2) := by
    field_simp
    nlinarith [sq_nonneg (psi * u - 2 * N * B * w)]
  exact le_of_mul_le_mul_left hscaled hden

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_mixed_term_abs_le
    {A : Type*} [Fintype A] [Nonempty A]
    (P : A -> A -> A -> Real)
    (U : A -> A -> Real) (W : A -> Real)
    (B psi : Real) (hpsi : 0 < psi)
    (hP : forall a b c, |P a b c| <= B) :
    |2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c)| <=
      psi / 2 * (∑ a, ∑ b, (U a b) ^ 2) +
        2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi *
          (∑ c, (W c) ^ 2) := by
  classical
  let N : Real := Fintype.card A
  have hN : 0 < N := by
    dsimp only [N]
    positivity
  have hterm : forall a b c,
      2 * |P a b c * U a b * W c| <=
        psi / (2 * N) * (U a b) ^ 2 +
          2 * N * B ^ 2 / psi * (W c) ^ 2 := by
    intro a b c
    rw [abs_mul, abs_mul]
    calc
      2 * (|P a b c| * |U a b| * |W c|) =
          2 * |P a b c| * |U a b| * |W c| := by ring
      _ <= 2 * B * |U a b| * |W c| := by
        have hpu := mul_le_mul_of_nonneg_right (hP a b c) (abs_nonneg (U a b))
        have hpuw := mul_le_mul_of_nonneg_right hpu (abs_nonneg (W c))
        nlinarith
      _ <= psi / (2 * N) * |U a b| ^ 2 +
          2 * N * B ^ 2 / psi * |W c| ^ 2 :=
        hamilton_weighted_two_mul_le hN hpsi
      _ = psi / (2 * N) * (U a b) ^ 2 +
          2 * N * B ^ 2 / psi * (W c) ^ 2 := by
        simp only [sq_abs]
  have hfirst :
      (∑ a, ∑ b, ∑ _c : A, psi / (2 * N) * (U a b) ^ 2) =
        psi / 2 * (∑ a, ∑ b, (U a b) ^ 2) := by
    have hcancel (u : Real) :
        N * (psi / (2 * N) * u ^ 2) = psi / 2 * u ^ 2 := by
      field_simp [ne_of_gt hN]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [show (Fintype.card A : Real) = N by rfl, hcancel]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
  have hsecond :
      (∑ _a : A, ∑ _b : A, ∑ c,
          2 * N * B ^ 2 / psi * (W c) ^ 2) =
        2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi *
          (∑ c, (W c) ^ 2) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (Fintype.card A : Real) = N by rfl]
    rw [show (∑ c, 2 * N * B ^ 2 / psi * (W c) ^ 2) =
        (2 * N * B ^ 2 / psi) * (∑ c, (W c) ^ 2) by
      rw [Finset.mul_sum]]
    ring
  calc
    |2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c)| =
        2 * |∑ a, ∑ b, ∑ c, P a b c * U a b * W c| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) <= 2)]
    _ <= 2 * (∑ a, ∑ b, ∑ c, |P a b c * U a b * W c|) := by
      gcongr
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _))
    _ = ∑ a, ∑ b, ∑ c, 2 * |P a b c * U a b * W c| := by
      simp_rw [Finset.mul_sum]
    _ <= ∑ a, ∑ b, ∑ c,
        (psi / (2 * N) * (U a b) ^ 2 +
          2 * N * B ^ 2 / psi * (W c) ^ 2) := by
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun c _ => hterm a b c
    _ = psi / 2 * (∑ a, ∑ b, (U a b) ^ 2) +
        2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi *
          (∑ c, (W c) ^ 2) := by
      simp only [Finset.sum_add_distrib]
      rw [hfirst, hsecond]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamiltonPerturbedBlockQuadratic_ge_of_unshifted_bounds
    {A : Type*} [Fintype A] [Nonempty A]
    (clock : HarnackClock)
    (K : A -> A -> A -> A -> Real)
    (P : A -> A -> A -> Real)
    (Mbar Ric : A -> A -> Real)
    (phi psi B : Real)
    (U : A -> A -> Real) (W : A -> Real)
    (hU : forall a b, U a b = -U b a)
    (hK : 0 <= ∑ a, ∑ b, ∑ c, ∑ d,
      K a b c d * U a b * U c d)
    (hRic : 0 <= ∑ a, ∑ b, Ric a b * W a * W b)
    (hB : 0 <= B) (hpsi : 0 < psi)
    (hP : forall a b c, |P a b c| <= B)
    (hMbar : forall a b, |Mbar a b| <= B) :
    hamiltonBlockQuadratic
        (hamiltonPerturbedCurvatureBlock K psi) P
        (hamiltonPerturbedMBlock clock
          (fun a b => Mbar a b +
            (1 / (2 * clock.elapsed)) * Ric a b) phi) U W >=
      psi / 2 * (∑ a, ∑ b, (U a b) ^ 2) +
        (phi / clock.elapsed -
            B * (Fintype.card A : Real) -
            2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi) *
          (∑ a, (W a) ^ 2) := by
  let U2 := ∑ a, ∑ b, (U a b) ^ 2
  let W2 := ∑ a, (W a) ^ 2
  let mixed := 2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c)
  let mbarquad := ∑ a, ∑ b, Mbar a b * W a * W b
  let ricquad := ∑ a, ∑ b, Ric a b * W a * W b
  have hmixedAbs :
      |mixed| <= psi / 2 * U2 +
        2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi * W2 := by
    exact hamilton_mixed_term_abs_le P U W B psi hpsi hP
  have hmixed :
      -(psi / 2 * U2 +
          2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi * W2) <= mixed :=
    neg_le_of_abs_le hmixedAbs
  have hmbarquadAbs :
      |mbarquad| <= B * (Fintype.card A : Real) * W2 := by
    exact DifferentialGeometry.Tensor0SBundle.abs_quadratic_sum_le
      Mbar W B hB hMbar
  have hmbarquad :
      -(B * (Fintype.card A : Real) * W2) <= mbarquad :=
    neg_le_of_abs_le hmbarquadAbs
  have hshift : 0 <= (1 / (2 * clock.elapsed)) * ricquad :=
    mul_nonneg (one_div_pos.mpr (mul_pos (by norm_num) clock.elapsed_pos)).le hRic
  rw [hamiltonPerturbedBlockQuadratic_expand clock K P
    (fun a b => Mbar a b + (1 / (2 * clock.elapsed)) * Ric a b)
    phi psi U W hU]
  rw [hamiltonBlockQuadratic_eq_hamiltonQuadraticForm]
  unfold DifferentialGeometry.Analysis.Spectral.hamiltonQuadraticForm
  have hMsplit :
      (∑ a, ∑ b,
          (Mbar a b + (1 / (2 * clock.elapsed)) * Ric a b) * W a * W b) =
        mbarquad + (1 / (2 * clock.elapsed)) * ricquad := by
    dsimp only [mbarquad, ricquad]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  rw [hMsplit]
  change
    (∑ a, ∑ b, ∑ c, ∑ d, K a b c d * U a b * U c d) +
        mixed + (mbarquad + (1 / (2 * clock.elapsed)) * ricquad) +
          phi / clock.elapsed * W2 + psi * U2 >= _
  dsimp only [U2, W2, ricquad] at hK hmixed hmbarquad hshift ⊢
  ring_nf at hmixed hmbarquad hshift ⊢
  linarith

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_curvature_block_coordinates_nonneg
    {x : M} {A : Type*} [Fintype A]
    (R : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (hR : R ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (basis : Module.Basis A Real (TangentSpace I x))
    (U : A -> A -> Real) :
    0 <= ∑ a, ∑ b, ∑ c, ∑ d,
      tensor04StandardAt (I := I) (M := M) (R : Tensor04At (I := I) (M := M) x)
        (basis a) (basis b) (basis d) (basis c) * U a b * U c d := by
  classical
  let e : Fin (Fintype.card (A × A)) ≃ A × A := (Fintype.equivFin (A × A)).symm
  let F : (A × A) -> (A × A) -> Real := fun p q =>
    U p.1 p.2 * U q.1 q.2 *
      tensor04StandardAt (I := I) (M := M) (R : Tensor04At (I := I) (M := M) x)
        (basis p.1) (basis p.2) (basis q.2) (basis q.1)
  have h := mem_algebraicCurvatureOperatorNonnegativeCone.mp hR
    (Fintype.card (A × A))
    (fun i => U (e i).1 (e i).2)
    (fun i => basis (e i).1) (fun i => basis (e i).2)
  unfold algebraicCurvatureOperatorQuadraticEval at h
  have heq :
      (∑ i : Fin (Fintype.card (A × A)),
          ∑ j : Fin (Fintype.card (A × A)), F (e i) (e j)) =
        ∑ p : A × A, ∑ q : A × A, F p q := by
    rw [Equiv.sum_comp e (fun p => ∑ j, F p (e j))]
    apply Finset.sum_congr rfl
    intro p _
    rw [Equiv.sum_comp e (F p)]
  have hF : 0 <= ∑ p : A × A, ∑ q : A × A, F p q := by
    rw [← heq]
    simpa only [F, e, mul_assoc] using h
  rw [Fintype.sum_prod_type] at hF
  simp_rw [Fintype.sum_prod_type] at hF
  have hfinal :
      (∑ a, ∑ b, ∑ c, ∑ d,
          tensor04StandardAt (I := I) (M := M) (R : Tensor04At (I := I) (M := M) x)
            (basis a) (basis b) (basis d) (basis c) * U a b * U c d) =
        ∑ a, ∑ b, ∑ c, ∑ d,
          U a b * U c d *
            tensor04StandardAt (I := I) (M := M) (R : Tensor04At (I := I) (M := M) x)
              (basis a) (basis b) (basis d) (basis c) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hfinal]
  simpa only [F] using hF

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_ricci_coordinates_nonneg
    {x : M} {A : Type*} [Fintype A]
    (R : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (hR : R ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (basis : Module.Basis A Real (TangentSpace I x))
    (Ric : A -> A -> Real)
    (htrace : curvatureRicciTraceComponents
      (fun a b c d =>
        tensor04StandardAt (I := I) (M := M)
          (R : Tensor04At (I := I) (M := M) x)
          (basis a) (basis b) (basis c) (basis d)) Ric)
    (W : A -> Real) :
    0 <= ∑ a, ∑ b, Ric a b * W a * W b := by
  classical
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  have hsection : forall q : A,
      0 <= ∑ a, ∑ b,
        tensor04StandardAt (I := I) (M := M)
            (R : Tensor04At (I := I) (M := M) x)
            (basis q) (basis a) (basis b) (basis q) * W a * W b := by
    intro q
    let F : A -> A -> Real := fun a b =>
      W a * W b *
        tensor04StandardAt (I := I) (M := M)
          (R : Tensor04At (I := I) (M := M) x)
          (basis q) (basis a) (basis b) (basis q)
    have h := mem_algebraicCurvatureOperatorNonnegativeCone.mp hR
      (Fintype.card A) (fun i => W (e i))
      (fun _ => basis q) (fun i => basis (e i))
    unfold algebraicCurvatureOperatorQuadraticEval at h
    have heq :
        (∑ i : Fin (Fintype.card A), ∑ j : Fin (Fintype.card A),
            F (e i) (e j)) =
          ∑ a : A, ∑ b : A, F a b := by
      rw [Equiv.sum_comp e (fun a => ∑ j, F a (e j))]
      apply Finset.sum_congr rfl
      intro a _
      rw [Equiv.sum_comp e (F a)]
    calc
      0 <= ∑ a : A, ∑ b : A, F a b := by
        rw [← heq]
        simpa only [F, e, mul_assoc, mul_comm, mul_left_comm] using h
      _ = ∑ a, ∑ b,
          tensor04StandardAt (I := I) (M := M)
              (R : Tensor04At (I := I) (M := M) x)
              (basis q) (basis a) (basis b) (basis q) * W a * W b := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        dsimp only [F]
        ring
  have hsum : 0 <= ∑ q : A, ∑ a, ∑ b,
      tensor04StandardAt (I := I) (M := M)
          (R : Tensor04At (I := I) (M := M) x)
          (basis q) (basis a) (basis b) (basis q) * W a * W b :=
    Finset.sum_nonneg fun q _ => hsection q
  calc
    (∑ a, ∑ b, Ric a b * W a * W b) =
        ∑ a, ∑ b, (∑ q,
          tensor04StandardAt (I := I) (M := M)
            (R : Tensor04At (I := I) (M := M) x)
            (basis q) (basis a) (basis b) (basis q)) * W a * W b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [htrace a b]
    _ = ∑ a, ∑ b, ∑ q,
        tensor04StandardAt (I := I) (M := M)
            (R : Tensor04At (I := I) (M := M) x)
            (basis q) (basis a) (basis b) (basis q) * W a * W b := by
      simp only [Finset.sum_mul]
    _ = ∑ a, ∑ q, ∑ b,
        tensor04StandardAt (I := I) (M := M)
            (R : Tensor04At (I := I) (M := M) x)
            (basis q) (basis a) (basis b) (basis q) * W a * W b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ q, ∑ a, ∑ b,
        tensor04StandardAt (I := I) (M := M)
            (R : Tensor04At (I := I) (M := M) x)
            (basis q) (basis a) (basis b) (basis q) * W a * W b := by
      rw [Finset.sum_comm]
    _ >= 0 := hsum

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackQuadraticAt_ge_of_unshifted_coefficients
    [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (phi psi B : Real)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x)
    (basis : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (hR : metricAlgebraicCurvatureTensorAt
      (I := I) (M := M) (S.base.metric clock.time) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hB : 0 <= B) (hpsi : 0 < psi)
    (hP : forall a b c,
      |hamiltonPAt (I := I) (S.base.metric clock.time) x
        ![basis a, basis b, basis c]| <= B)
    (hMbar : forall a b,
      |hamiltonMbarAt (I := I) (S.base.metric clock.time) x
        ![basis a, basis b]| <= B) :
    hamiltonPerturbedHarnackQuadraticAt (I := I) S clock phi psi x U W >=
      psi / 2 * normSq0S (I := I) (S.base.metric clock.time) x 2 U.toTensor0S +
        (phi / clock.elapsed -
            B * (Module.finrank Real E : Real) -
            2 * B ^ 2 * (Module.finrank Real E : Real) ^ 3 / psi) *
          normSq0S (I := I) (S.base.metric clock.time) x 1 W := by
  classical
  have hinv : MetricInverseInBasis (I := I)
      (S.base.metric clock.time) x basis
      (identityInvMetric (Idx := Fin (Module.finrank Real E))) :=
    metricInverseInBasis_of_orthonormal (I := I)
      (S.base.metric clock.time) basis horth
  rw [hamiltonPerturbedHarnackQuadraticAt_eq_block
    (I := I) S clock phi psi x U W basis hinv]
  have hUskew : forall a b,
      U ![basis a, basis b] = -U ![basis b, basis a] := by
    intro a b
    calc
      U ![basis a, basis b] = U (fun i => basis (![a, b] i)) := by
        exact congrArg U (by funext i; fin_cases i <;> rfl)
      _ = -U (fun i => basis (![b, a] i)) := by
        simpa only [HamiltonHarnackTwoForm.component, component0S_apply,
          HamiltonHarnackTwoForm.toTensor0S_apply] using
            HamiltonHarnackTwoForm.component_skew (I := I) basis U a b
      _ = -U ![basis b, basis a] := by
        congr 1
        exact congrArg U (by funext i; fin_cases i <;> rfl)
  have hK := hamilton_curvature_block_coordinates_nonneg
    (I := I)
    (metricAlgebraicCurvatureTensorAt
      (I := I) (M := M) (S.base.metric clock.time) x)
    hR basis (fun a b => U ![basis a, basis b])
  have htrace : curvatureRicciTraceComponents
      (fun a b c d => tensor04StandardAt (I := I) (M := M)
        (metricAlgebraicCurvatureTensorAt
          (I := I) (M := M) (S.base.metric clock.time) x :
            Tensor04At (I := I) (M := M) x)
        (basis a) (basis b) (basis c) (basis d))
      (fun a b => metricRicci (I := I) (M := M)
        (S.base.metric clock.time) x
        (vec2 (I := I) (basis a) (basis b))) := by
    intro a b
    symm
    simpa [metricAlgebraicCurvatureTensorAt_coe, metricRm04_apply,
      SolutionOn.family, SolutionFamily.rm04,
      SolutionOn.ricci, SolutionFamily.ricci] using
      (ricci_diag_eq_sum_rm04_diag_of_orthonormal
        (I := I) (S.base.metric clock.time) basis
        (S.ricci clock.time) (S.base.rm13 clock.time) (S.base.rm04 clock.time)
        (ricciTraceOfSolution (I := I) S clock.time)
        (solution_rm04LowersRm13At (I := I) S clock.time x) horth a b)
  have hRic := hamilton_ricci_coordinates_nonneg
    (I := I)
    (metricAlgebraicCurvatureTensorAt
      (I := I) (M := M) (S.base.metric clock.time) x)
    hR basis
    (fun a b => metricRicci (I := I) (M := M)
      (S.base.metric clock.time) x
      (vec2 (I := I) (basis a) (basis b))) htrace
    (fun a => W ![basis a])
  have hMform :
      (fun a b => hamiltonMAt (I := I) clock
        (S.base.metric clock.time) x ![basis a, basis b]) =
        fun a b =>
          hamiltonMbarAt (I := I) (S.base.metric clock.time) x
              ![basis a, basis b] +
            (1 / (2 * clock.elapsed)) *
              metricRicci (I := I) (M := M) (S.base.metric clock.time) x
                (vec2 (I := I) (basis a) (basis b)) := by
    funext a b
    have hslots : ![basis a, basis b] =
        vec2 (I := I) (basis a) (basis b) := by
      funext i
      fin_cases i <;> rfl
    rw [hslots]
    simp only [hamiltonMAt, Tensor0SSpace.add_apply,
      Tensor0SSpace.smul_apply, smul_eq_mul]
  rw [hMform]
  have hbound := hamiltonPerturbedBlockQuadratic_ge_of_unshifted_bounds clock
    (fun a b c d => tensor04StandardAt (I := I) (M := M)
      (S.base.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c))
    (fun a b c => hamiltonPAt (I := I)
      (S.base.metric clock.time) x ![basis a, basis b, basis c])
    (fun a b => hamiltonMbarAt (I := I) (S.base.metric clock.time) x
      ![basis a, basis b])
    (fun a b => metricRicci (I := I) (M := M)
      (S.base.metric clock.time) x
      (vec2 (I := I) (basis a) (basis b)))
    phi psi B (fun a b => U ![basis a, basis b])
    (fun a => W ![basis a]) hUskew (by
      simpa only [metricAlgebraicCurvatureTensorAt_coe,
        SolutionOn.family, SolutionFamily.rm04, metricRm04_apply] using hK)
    hRic hB hpsi hP hMbar
  have hUnorm :
      normSq0S (I := I) (S.base.metric clock.time) x 2 U.toTensor0S =
        ∑ a, ∑ b, (U ![basis a, basis b]) ^ 2 := by
    rw [Tensor0SBundle.normSq0S_identity_eq_sum_sq
      (I := I) (S.base.metric clock.time) x 2 basis hinv U.toTensor0S]
    rw [Tensor0SBundle.sum_fin_two_fun]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [component0S_apply, HamiltonHarnackTwoForm.toTensor0S_apply]
    congr 1
    exact congrArg U (by funext i; fin_cases i <;> rfl)
  have hWnorm :
      normSq0S (I := I) (S.base.metric clock.time) x 1 W =
        ∑ a, (W ![basis a]) ^ 2 := by
    rw [Tensor0SBundle.normSq0S_identity_eq_sum_sq
      (I := I) (S.base.metric clock.time) x 1 basis hinv W]
    rw [Tensor0SBundle.sum_fin_one_fun]
    apply Finset.sum_congr rfl
    intro a _
    simp only [component0S_apply]
    congr 1
    exact congrArg W (by funext i; fin_cases i; rfl)
  rw [hUnorm, hWnorm]
  simpa only [Fintype.card_fin] using hbound

private theorem exists_hamiltonPerturbedHarnackQuadratic_slab_lower_bound
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {alpha beta stop C : Real}
    (halphaBeta : alpha < beta)
    (hbetaStop : beta <= stop)
    (hslab : Set.Icc alpha stop ⊆ D.carrier)
    (hreg : Set.Ioc alpha stop ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric alpha))
    (hC : 0 <= C)
    (hcurv : forall t, t ∈ Set.Icc alpha stop -> forall x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) <= C)
    (hR : forall t, t ∈ Set.Icc beta stop -> forall x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    exists B : Real, 0 <= B ∧
      forall (clock : HarnackClock), clock.time ∈ Set.Icc beta stop ->
      forall (x : M), forall phi psi : Real, 0 < psi ->
      forall U : HamiltonHarnackTwoForm (TangentSpace I x),
      forall W : Tensor0SSpace 1 I x,
      hamiltonPerturbedHarnackQuadraticAt (I := I) S clock phi psi x U W >=
        psi / 2 * normSq0S (I := I) (S.base.metric clock.time) x 2 U.toTensor0S +
          (phi / clock.elapsed -
              B * (Module.finrank Real E : Real) -
              2 * B ^ 2 * (Module.finrank Real E : Real) ^ 3 / psi) *
            normSq0S (I := I) (S.base.metric clock.time) x 1 W := by
  obtain ⟨B, hB, hcoeff⟩ := hamilton_unshifted_coefficients_bound_on_slab
    (I := I) S hS halphaBeta hbetaStop hslab hreg hcomplete hC hcurv
  refine ⟨B, hB, ?_⟩
  intro clock htime x phi psi hpsi U W
  obtain ⟨basis0, horth0⟩ := exists_orthonormal_basis
    (I := I) (S.base.metric clock.time) x
  have hdim : Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
  let basis : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x) :=
    basis0.reindex (finCongr hdim)
  have horth : forall i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0 := by
    intro i j
    simp only [basis, Module.Basis.reindex_apply]
    rw [horth0]
    simp
  have hbounds := hcoeff clock.time htime x basis horth
  apply hamiltonPerturbedHarnackQuadraticAt_ge_of_unshifted_coefficients
    (I := I) S clock x phi psi B U W basis horth (hR clock.time htime x)
      hB hpsi
  · intro a b c
    have hslots : ![basis a, basis b, basis c] =
        vec3 (I := I) (basis a) (basis b) (basis c) := by
      funext i
      fin_cases i <;> rfl
    rw [hslots, hamiltonPAt, hamiltonP_apply]
    exact hbounds.1 a b c
  · intro a b
    have hslots : ![basis a, basis b] =
        vec2 (I := I) (basis a) (basis b) := by
      funext i
      fin_cases i <;> rfl
    rw [hslots]
    exact hbounds.2 a b

private theorem exists_hamilton_barrier_parameters
    {C Ch S : Real} (hC : 0 <= C) (hCh : 0 <= Ch) :
    exists A B kappa : Real,
      0 < kappa ∧ C < A - Ch ∧ C < B ∧
        forall s, s ∈ Set.Icc (0 : Real) S ->
          C * kappa * Real.exp ((B - A) * s) < 1 := by
  let A := C + Ch + 1
  let B := A + 1
  let kappa := (2 * (C + 1) * Real.exp S)⁻¹
  have hC1 : 0 < C + 1 := by linarith
  have hden : 0 < 2 * (C + 1) * Real.exp S := by positivity
  refine ⟨A, B, kappa, inv_pos.mpr hden, ?_, ?_, ?_⟩
  · dsimp only [A]
    linarith
  · dsimp only [B, A]
    linarith
  · intro s hs
    have hexp : Real.exp s <= Real.exp S := Real.exp_le_exp.mpr hs.2
    have hfactor : 0 <= C * kappa := mul_nonneg hC (inv_pos.mpr hden).le
    calc
      C * kappa * Real.exp ((B - A) * s) =
          C * kappa * Real.exp s := by
            congr 2
            dsimp only [B]
            ring
      _ <= C * kappa * Real.exp S :=
        mul_le_mul_of_nonneg_left hexp hfactor
      _ = C / (2 * (C + 1)) := by
        dsimp only [kappa]
        field_simp [Real.exp_ne_zero]
      _ < 1 := by
        rw [div_lt_one (by positivity : 0 < 2 * (C + 1))]
        linarith

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [TopologicalSpace M] in
private theorem hamilton_barrier_phi_gt_control_mul_psi
    {C A B kappa epsilon origin stop t h : Real} {x : M}
    (hclock : origin <= t) (htstop : t <= stop)
    (hepsilon : 0 < epsilon) (hh : 1 <= h)
    (hsmall : forall s, s ∈ Set.Icc (0 : Real) (stop - origin) ->
      C * kappa * Real.exp ((B - A) * s) < 1) :
    C * hamiltonBarrierPsi kappa epsilon B origin t <
      hamiltonBarrierPhi (M := M) epsilon A origin (fun _ => h) t x := by
  have htau : t - origin ∈ Set.Icc (0 : Real) (stop - origin) := by
    constructor <;> linarith
  have hfactor : 0 < epsilon * Real.exp (A * (t - origin)) := by
    positivity
  have hstrict : C * kappa * Real.exp ((B - A) * (t - origin)) < h :=
    (hsmall (t - origin) htau).trans_le hh
  have hexp : Real.exp (B * (t - origin)) =
      Real.exp (A * (t - origin)) *
        Real.exp ((B - A) * (t - origin)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold hamiltonBarrierPsi hamiltonBarrierPhi
  rw [hexp]
  nlinarith

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_barrier_psi_derivative_gt_control_mul_psi
    {C B kappa epsilon origin t : Real}
    (hCB : C < B) (hkappa : 0 < kappa) (hepsilon : 0 < epsilon) :
    C * hamiltonBarrierPsi kappa epsilon B origin t <
      B * hamiltonBarrierPsi kappa epsilon B origin t := by
  have hpsi : 0 < hamiltonBarrierPsi kappa epsilon B origin t := by
    unfold hamiltonBarrierPsi
    positivity
  exact mul_lt_mul_of_pos_right hCB hpsi

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_barrier_supported_phi_heat_gt_control_mul_phi
    {C Ch A epsilon origin t h lap : Real}
    (hCA : C < A - Ch) (hepsilon : 0 < epsilon)
    (hh : 1 <= h) (hlap : lap <= Ch * h) :
    C * (epsilon * Real.exp (A * (t - origin)) * h) <
      A * (epsilon * Real.exp (A * (t - origin)) * h) -
        epsilon * Real.exp (A * (t - origin)) * lap := by
  let factor := epsilon * Real.exp (A * (t - origin))
  have hfactor : 0 < factor := by
    dsimp only [factor]
    positivity
  have hphi : 0 < factor * h :=
    mul_pos hfactor (lt_of_lt_of_le zero_lt_one hh)
  have hlapScaled : factor * lap <= Ch * (factor * h) := by
    calc
      factor * lap <= factor * (Ch * h) :=
        mul_le_mul_of_nonneg_left hlap hfactor.le
      _ = Ch * (factor * h) := by ring
  dsimp only [factor] at hphi hlapScaled ⊢
  nlinarith

private theorem exists_hamiltonPerturbedHarnackQuadraticValue_strict_support
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {origin stop reactionK S0 reactionB reactionC Ch barrierA barrierB
      kappa epsilon t : Real}
    (ht : t ∈ Set.Ioc origin stop)
    (hreg : Set.Ioc origin stop ⊆ D.regular)
    (hS0 : 0 ≤ S0) (helapsed : t - origin ≤ S0)
    (hderiv : ∀ k : Nat, k ≤ 2 → ∀ x : M,
      nablaKRm04NormSqIntrinsic (I := I) S k t x ≤ reactionK)
    (hReactionB : reactionB = Real.sqrt reactionK +
      (Module.finrank Real E : Real) * Real.sqrt reactionK +
      (Module.finrank Real E : Real) * Real.sqrt reactionK +
      S0 * ((Module.finrank Real E : Real) ^ 2 * Real.sqrt reactionK +
        (Module.finrank Real E : Real) ^ 3 * (Real.sqrt reactionK) ^ 2) +
      (Module.finrank Real E : Real) * Real.sqrt reactionK / 2)
    (hReactionCphi : 2 * (reactionB + 1) *
      (Module.finrank Real E : Real) ^ 3 ≤ reactionC)
    (hReactionCpsiW :
      2 * reactionB * S0 * (Module.finrank Real E : Real) ^ 3 +
        4 * reactionB * S0 ^ 2 * (Module.finrank Real E : Real) ^ 4 +
        reactionB * S0 ^ 2 * (Module.finrank Real E : Real) ^ 2 +
        4 * reactionB ^ 2 * S0 ^ 2 *
          (Module.finrank Real E : Real) ^ 2 +
        (Module.finrank Real E : Real) ^ 2 ≤ reactionC)
    (hReactionCpsiU :
      4 * reactionB * (Module.finrank Real E : Real) ^ 3 +
        (8 * reactionB + 4) * (Module.finrank Real E : Real) ^ 4 +
        reactionB * (Module.finrank Real E : Real) +
        2 * reactionB * (Module.finrank Real E : Real) ^ 2 + 1 ≤ reactionC)
    (hCA : reactionC < barrierA - Ch) (hCB : reactionC < barrierB)
    (hkappa : 0 < kappa) (hepsilon : 0 < epsilon)
    (hsmall : ∀ s, s ∈ Set.Icc (0 : Real) (stop - origin) →
      reactionC * kappa * Real.exp ((barrierB - barrierA) * s) < 1)
    (hpsi1 : hamiltonBarrierPsi kappa epsilon barrierB origin t ≤ 1)
    (h : M → Real) (hh : ∀ y, 1 ≤ h y)
    (x : M) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U)
    (hbar : M → Real)
    (hbarSmooth : ContMDiffOn I 𝓘(Real, Real) ∞ hbar U)
    (hbarEq : hbar x = h x)
    (hbarUpper : ∀ᶠ y in nhds x, h y ≤ hbar y)
    (hbarLap : laplacian (I := I)
      (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t) hbar x ≤
        Ch * h x)
    (hnonnegative : ∀ y z,
      0 ≤ hamiltonPerturbedHarnackQuadraticValue
        (E := E) (I := I) (M := M) S origin
        (hamiltonBarrierPhi epsilon barrierA origin h)
        (hamiltonBarrierPsi kappa epsilon barrierB origin) t y z)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x)
    (hnull : hamiltonPerturbedHarnackQuadraticValue
      (E := E) (I := I) (M := M) S origin
      (hamiltonBarrierPhi epsilon barrierA origin h)
      (hamiltonBarrierPsi kappa epsilon barrierB origin) t x z = 0) :
    ∃ (extension : Real → ∀ y,
        HarnackCarrierFiber (E := E) (I := I) (M := M) y)
      (f : Real → M → Real) (timeDeriv : Real),
      extension t x = z ∧
      f t x = hamiltonPerturbedHarnackQuadraticValue
        (E := E) (I := I) (M := M) S origin
        (hamiltonBarrierPhi epsilon barrierA origin h)
        (hamiltonBarrierPsi kappa epsilon barrierB origin)
          t x (extension t x) ∧
      (∀ᶠ p in nhdsWithin (t, x) (Set.Ioc origin stop ×ˢ Set.univ),
        hamiltonPerturbedHarnackQuadraticValue
          (E := E) (I := I) (M := M) S origin
          (hamiltonBarrierPhi epsilon barrierA origin h)
          (hamiltonBarrierPsi kappa epsilon barrierB origin)
            p.1 p.2 (extension p.1 p.2) ≤ f p.1 p.2) ∧
      HasDerivWithinAt (fun s : Real ↦ f s x) timeDeriv
        (Set.Ioc origin stop) t ∧
      MDifferentiableAt I 𝓘(Real, Real) (f t) x ∧
      (∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) (f t) y) ∧
      MDiffAt (T% fun y : M ↦
        gradientFun (I := I) (S.base.metric t) (f t) y) x ∧
      0 < timeDeriv - laplacian (I := I)
        (LeviCivita (I := I) (S.base.metric t))
          (S.base.metric t) (f t) x := by
  classical
  let _ := ‹SigmaCompactSpace M›
  let clock : HarnackClock := ⟨origin, t, ht.1⟩
  obtain ⟨basis0, horth0⟩ :=
    exists_orthonormal_basis (I := I) (S.base.metric t) x
  have hdim : Module.finrank Real (TangentSpace I x) =
      Module.finrank Real E := rfl
  let basis : Module.Basis (Fin (Module.finrank Real E)) Real
      (TangentSpace I x) := basis0.reindex (finCongr hdim)
  have horth : ∀ i j,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0 := by
    intro i j
    simp only [basis, Module.Basis.reindex_apply]
    rw [horth0]
    simp
  obtain ⟨htilde, htildeSmooth, htildeEq⟩ :=
    exists_contMDiff_eqOn_nhd_of_contMDiffOn
      (I := I) hbar U hU hbarSmooth x hxU
  have htildeEqX : htilde x = hbar x := htildeEq.self_of_nhds
  have hUpper : ∀ᶠ y in nhds x, h y ≤ htilde y := by
    filter_upwards [hbarUpper, htildeEq] with y hy hyEq
    rwa [hyEq]
  let a : Real → Real := fun r ↦
    epsilon * Real.exp (barrierA * (r - origin))
  let psi : Real → Real := fun r ↦
    kappa * epsilon * Real.exp (barrierB * (r - origin))
  have ha : HasDerivAt a (barrierA * a t) t := by
    have hraw : HasDerivAt a
        (epsilon * (Real.exp (barrierA * (t - origin)) * barrierA)) t := by
      simpa only [a, id_eq, mul_one] using
        (((((hasDerivAt_id t).sub_const origin).const_mul barrierA).exp).const_mul
          epsilon)
    convert hraw using 1
    simp only [a]
    ring
  have hpsi : HasDerivAt psi (barrierB * psi t) t := by
    have hraw : HasDerivAt psi
        ((kappa * epsilon) *
          (Real.exp (barrierB * (t - origin)) * barrierB)) t := by
      simpa only [psi, id_eq, mul_one] using
        (((((hasDerivAt_id t).sub_const origin).const_mul barrierB).exp).const_mul
          (kappa * epsilon))
    convert hraw using 1
    simp only [psi]
    ring
  let W₀ : StrongDual Real (TangentSpace I x) :=
    tensor0SOneFormToStrongDual (I := I) z.2
  obtain ⟨testU, testUTensor, testW, htestUTensor, htestUJoint,
      htestWJoint, htestUValue, htestWValue, hexact⟩ :=
    hamilton_perturbed_harnack_block_exact_evolution
      (I := I) S hS clock (hreg ht) x basis horth z.1 W₀ a psi htilde
        (barrierA * a t) (barrierB * psi t) ha hpsi htildeSmooth
  let extension : Real → ∀ y,
      HarnackCarrierFiber (E := E) (I := I) (M := M) y :=
    fun r y ↦ (testU r y, testW r y)
  let f : Real → M → Real := fun r y ↦
    inner0S (I := I) (S.base.metric r) y 4
        (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
          (S.base.rm04 r) y)
        ((testUTensor r y).product (testUTensor r y)) +
      2 * inner0S (I := I) (S.base.metric r) y 3
        (hamiltonPField (I := I) (S.base.metric r) y)
        ((testUTensor r y).product (testW r y)) +
      inner0S (I := I) (S.base.metric r) y 2
        (hamiltonMOriginField (I := I) origin r (S.base.metric r) y)
        ((testW r y).product (testW r y)) +
      a r / (r - origin) *
        (htilde y * normSq0S (I := I) (S.base.metric r) y 1 (testW r y)) +
      psi r * normSq0S (I := I) (S.base.metric r) y 2 (testUTensor r y)
  let timeDeriv : Real := deriv (fun r : Real ↦ f r x) t
  have htestWBase : testW t x = z.2 := by
    ext slots
    calc
      testW t x slots = testW t x (fun _ : Fin 1 ↦ slots 0) := by
        congr 1
        funext i
        fin_cases i
        rfl
      _ = W₀ (slots 0) := htestWValue (slots 0)
      _ = z.2 (fun _ : Fin 1 ↦ slots 0) :=
        tensor0SOneFormToStrongDual_apply (I := I) z.2 (slots 0)
      _ = z.2 slots := by
        congr 1
        funext i
        fin_cases i
        rfl
  have htestUTensorBase : testUTensor t x = z.1.toTensor0S := by
    rw [← htestUTensor t x, htestUValue]
  have hextension : extension t x = z := by
    apply Prod.ext
    · exact htestUValue
    · exact htestWBase
  have hz : z ≠ 0 := by
    intro hz
    rw [hz, hamiltonPerturbedHarnackQuadraticValue_zero] at hnull
    norm_num at hnull
  have hbaseNe : (testU t x, testW t x) ≠ 0 := by
    intro hzero
    apply hz
    rw [← hextension]
    exact hzero
  have hfSmooth : ContMDiff I 𝓘(Real, Real) ∞ (f t) := by
    exact hamilton_perturbed_test_scalar_contMDiff
      (I := I) S origin t (testUTensor t) (testW t) (a t) (psi t)
        htilde htildeSmooth
  have hextensionNear : ∀ᶠ p in nhds (t, x), extension p.1 p.2 ≠ 0 := by
    exact hamilton_test_carrier_eventually_ne_zero
      (I := I) t x testU testUTensor testW
        htestUTensor htestUJoint htestWJoint hbaseNe
  have hupperWithin : ∀ᶠ p in nhdsWithin (t, x)
      (Set.Ioc origin stop ×ˢ Set.univ),
      hamiltonPerturbedHarnackQuadraticValue
        (E := E) (I := I) (M := M) S origin
        (hamiltonBarrierPhi epsilon barrierA origin h)
        (hamiltonBarrierPsi kappa epsilon barrierB origin)
          p.1 p.2 (extension p.1 p.2) ≤ f p.1 p.2 := by
    have hspace : Filter.Tendsto (fun p : Real × M ↦ p.2)
        (nhdsWithin (t, x) (Set.Ioc origin stop ×ˢ Set.univ))
        (nhds x) := continuousAt_snd.mono_left inf_le_left
    filter_upwards [hextensionNear.filter_mono inf_le_left, hspace hUpper,
      self_mem_nhdsWithin] with p hpne hpUpper hpDomain
    have hpReg : p.1 ∈ D.regular := by
      exact hreg hpDomain.1
    have hpOrigin : origin < p.1 := hpDomain.1.1
    rw [hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
      S origin (hamiltonBarrierPhi epsilon barrierA origin h)
        (hamiltonBarrierPsi kappa epsilon barrierB origin)
          p.1 hpOrigin p.2 (extension p.1 p.2) hpne]
    change hamiltonPerturbedHarnackQuadraticAt (I := I) S
        ⟨origin, p.1, hpOrigin⟩
          (hamiltonBarrierPhi epsilon barrierA origin h p.1 p.2)
          (hamiltonBarrierPsi kappa epsilon barrierB origin p.1)
          p.2 (testU p.1 p.2) (testW p.1 p.2) ≤ f p.1 p.2
    have hfQp : f p.1 p.2 =
        hamiltonPerturbedHarnackQuadraticAt (I := I) S
          ⟨origin, p.1, hpOrigin⟩
            (a p.1 * htilde p.2) (psi p.1) p.2
            (testU p.1 p.2) (testW p.1 p.2) := by
      rw [hamiltonPerturbedHarnackQuadraticAt_eq_inner
        (I := I) S hS ⟨origin, p.1, hpOrigin⟩ hpReg]
      simp only [f, htestUTensor, hamiltonMField, HarnackClock.elapsed,
        normSq0S_eq_inner, Tensor0SField.domDomCongr_apply]
      ring_nf
    rw [hfQp]
    have hfactorNonneg :
        0 ≤ epsilon * Real.exp (barrierA * (p.1 - origin)) := by
      positivity
    have hphiLe :
        epsilon * Real.exp (barrierA * (p.1 - origin)) * h p.2 ≤
          epsilon * Real.exp (barrierA * (p.1 - origin)) * htilde p.2 :=
      mul_le_mul_of_nonneg_left hpUpper hfactorNonneg
    have hshiftLe :
        (epsilon * Real.exp (barrierA * (p.1 - origin)) * h p.2 /
            (p.1 - origin)) *
              normSq0S (I := I) (S.base.metric p.1) p.2 1 (testW p.1 p.2) ≤
          (epsilon * Real.exp (barrierA * (p.1 - origin)) * htilde p.2 /
            (p.1 - origin)) *
              normSq0S (I := I) (S.base.metric p.1) p.2 1
                (testW p.1 p.2) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hphiLe (sub_nonneg.mpr hpOrigin.le))
        (normSq0S_nonneg (I := I) (S.base.metric p.1) p.2 1
          (testW p.1 p.2))
    unfold hamiltonPerturbedHarnackQuadraticAt
    dsimp only [hamiltonBarrierPhi, hamiltonBarrierPsi, a, psi,
      HarnackClock.elapsed]
    linarith only [hshiftLe]
  have htime : HasDerivWithinAt (fun r : Real ↦ f r x) timeDeriv
      (Set.Ioc origin stop) t := by
    have htimeAt : HasDerivAt (fun r : Real ↦ f r x) timeDeriv t := by
      simpa only [f, timeDeriv] using hexact.1
    exact htimeAt.hasDerivWithinAt
  have hlapEq : laplacian (I := I)
      (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t) htilde x =
        laplacian (I := I) (LeviCivita (I := I) (S.base.metric t))
          (S.base.metric t) hbar x :=
    laplacian_congr_of_eventuallyEq (I := I)
      (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t)
      htildeSmooth.contMDiffAt
      ((hbarSmooth x hxU).contMDiffAt (hU.mem_nhds hxU)) htildeEq
  let phi0 : Real := a t * htilde x
  let Lphi0 : Real := barrierA * a t * htilde x - a t *
    laplacian (I := I) (LeviCivita (I := I) (S.base.metric t))
      (S.base.metric t) htilde x
  let psi0 : Real := psi t
  have hphi0 : 0 ≤ phi0 := by
    have hhtilde : 0 ≤ htilde x := by
      rw [htildeEqX, hbarEq]
      exact (zero_le_one.trans (hh x))
    exact mul_nonneg (by dsimp only [a]; positivity) hhtilde
  have hpsi0 : 0 ≤ psi0 := by
    dsimp only [psi0, psi]
    positivity
  have hpsi0one : psi0 ≤ 1 := by
    simpa only [psi0, psi, hamiltonBarrierPsi] using hpsi1
  have hphiPsi : reactionC * psi0 < phi0 := by
    have hraw := hamilton_barrier_phi_gt_control_mul_psi
      (M := M) (x := x) ht.1.le ht.2 hepsilon (hh x) hsmall
    simpa only [phi0, psi0, a, psi, htildeEqX, hbarEq,
      hamiltonBarrierPhi, hamiltonBarrierPsi] using hraw
  have hLphi : reactionC * phi0 < Lphi0 := by
    have hlap : laplacian (I := I)
        (LeviCivita (I := I) (S.base.metric t))
          (S.base.metric t) htilde x ≤ Ch * htilde x := by
      rw [hlapEq, htildeEqX, hbarEq]
      exact hbarLap
    have hraw := hamilton_barrier_supported_phi_heat_gt_control_mul_phi
      (origin := origin) (t := t) hCA hepsilon
        (by simpa only [htildeEqX, hbarEq] using hh x) hlap
    dsimp only [phi0, Lphi0, a]
    nlinarith only [hraw]
  have hpsiDeriv : reactionC * psi0 < barrierB * psi0 := by
    simpa only [psi0, psi, hamiltonBarrierPsi] using
      (hamilton_barrier_psi_derivative_gt_control_mul_psi
        hCB hkappa hepsilon :
          reactionC * hamiltonBarrierPsi kappa epsilon barrierB origin t <
            barrierB * hamiltonBarrierPsi kappa epsilon barrierB origin t)
  have hWcoefficient : 0 < Lphi0 / clock.elapsed +
      phi0 / clock.elapsed ^ 2 - reactionC * psi0 / clock.elapsed ^ 2 -
        reactionC * phi0 / clock.elapsed := by
    have hfirst : 0 < (Lphi0 - reactionC * phi0) / clock.elapsed :=
      div_pos (sub_pos.mpr hLphi) clock.elapsed_pos
    have hsecond : 0 < (phi0 - reactionC * psi0) / clock.elapsed ^ 2 :=
      div_pos (sub_pos.mpr hphiPsi) (sq_pos_of_pos clock.elapsed_pos)
    rw [show Lphi0 / clock.elapsed + phi0 / clock.elapsed ^ 2 -
        reactionC * psi0 / clock.elapsed ^ 2 -
          reactionC * phi0 / clock.elapsed =
        (Lphi0 - reactionC * phi0) / clock.elapsed +
          (phi0 - reactionC * psi0) / clock.elapsed ^ 2 by ring]
    exact add_pos hfirst hsecond
  have hQnonnegative : ∀
      (U₀ : HamiltonHarnackTwoForm (TangentSpace I x))
      (W : Tensor0SSpace 1 I x),
      0 ≤ hamiltonPerturbedHarnackQuadraticAt
        (I := I) S clock phi0 psi0 x U₀ W := by
    intro U₀ W
    by_cases hcarrier : (U₀, W) = 0
    · have hU₀ : U₀ = 0 := congrArg Prod.fst hcarrier
      have hW : W = 0 := congrArg Prod.snd hcarrier
      rw [hU₀, hW]
      have hscale := hamiltonPerturbedHarnackQuadraticAt_smul
        (I := I) S clock phi0 psi0 x 0 U₀ W
      have hzero : hamiltonPerturbedHarnackQuadraticAt
          (I := I) S clock phi0 psi0 x 0 0 = 0 := by
        simpa using hscale
      exact hzero.ge
    · have hvalue := hnonnegative x (U₀, W)
      rw [hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
        S origin (hamiltonBarrierPhi epsilon barrierA origin h)
          (hamiltonBarrierPsi kappa epsilon barrierB origin)
            t ht.1 x (U₀, W) hcarrier] at hvalue
      simpa only [phi0, psi0, a, psi, htildeEqX, hbarEq,
        hamiltonBarrierPhi, hamiltonBarrierPsi] using hvalue
  have hQzero : hamiltonPerturbedHarnackQuadraticAt
      (I := I) S clock phi0 psi0 x z.1 z.2 = 0 := by
    have hvalueZero := hnull
    rw [hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
      S origin (hamiltonBarrierPhi epsilon barrierA origin h)
        (hamiltonBarrierPsi kappa epsilon barrierB origin) t ht.1 x z hz] at hvalueZero
    simpa only [phi0, psi0, a, psi, htildeEqX, hbarEq,
      hamiltonBarrierPhi, hamiltonBarrierPsi] using hvalueZero
  have hRhs := hamilton_perturbed_harnack_exact_rhs_pos_of_null
    (I := I) S hS clock (hreg ht) x basis horth reactionK S0 reactionB reactionC
      phi0 Lphi0 psi0 (barrierB * psi0) hS0 (by
        simpa only [clock, HarnackClock.elapsed] using helapsed)
      (fun k hk ↦ hderiv k hk x) (by
        simpa only using hReactionB) (by simpa only using hReactionCphi)
      (by simpa only using hReactionCpsiW) (by simpa only using hReactionCpsiU)
      hphi0 hpsi0 hpsi0one hQnonnegative z.1 z.2 hQzero hz
      hWcoefficient (sub_pos.mpr hpsiDeriv)
  have hstrict : 0 < timeDeriv - laplacian (I := I)
      (LeviCivita (I := I) (S.base.metric t))
        (S.base.metric t) (f t) x := by
    have hevolution := hexact.2
    have hWcomp (i : Fin (Module.finrank Real E)) :
        z.2 (fun _ : Fin 1 ↦ basis i) = z.2 ![basis i] := by
      congr 1
      funext j
      fin_cases j
      rfl
    have hevolution' : timeDeriv - laplacian (I := I)
        (LeviCivita (I := I) (S.base.metric t))
          (S.base.metric t) (f t) x =
        hamiltonBlockJ
            (fun i j k l ↦ S.base.rm04 t x
              (vec4 (I := I) (basis i) (basis j) (basis l) (basis k)))
            (fun i j k ↦ hamiltonPField (I := I)
              (S.base.metric t) x
                (vec3 (I := I) (basis i) (basis j) (basis k)))
            (fun i j ↦ hamiltonMOriginField (I := I) origin t
              (S.base.metric t) x (vec2 (I := I) (basis i) (basis j)))
            (fun i j ↦ z.1 ![basis i, basis j])
            (fun i ↦ z.2 ![basis i]) +
          hamiltonBlockSigmaSquare
            (fun i j k l ↦ S.base.rm04 t x
              (vec4 (I := I) (basis i) (basis j) (basis l) (basis k)))
            (fun i j k ↦ hamiltonPField (I := I)
              (S.base.metric t) x
                (vec3 (I := I) (basis i) (basis j) (basis k)))
            (fun i j ↦ z.1 ![basis i, basis j])
            (fun i ↦ z.2 ![basis i]) +
          (Lphi0 / clock.elapsed + phi0 / clock.elapsed ^ 2) *
            (∑ i, (z.2 ![basis i]) ^ 2) +
          barrierB * psi0 *
            (∑ i, ∑ j, (z.1 ![basis i, basis j]) ^ 2) -
          2 * psi0 *
            (∑ e, ∑ i, ∑ j,
              (hamiltonTestJetDU clock
                (fun p q ↦ metricRicci (I := I) (M := M)
                  (S.base.metric t) x
                    (vec2 (I := I) (basis p) (basis q)))
                (fun p q ↦ if p = q then (1 : Real) else 0)
                (fun p ↦ z.2 ![basis p]) e i j) ^ 2) := by
      simpa only [f, timeDeriv, clock, phi0, Lphi0, psi0,
        W₀, tensor0SOneFormToStrongDual_apply, hWcomp, hamiltonBarrierPhi,
        hamiltonBarrierPsi, laplacianAt, flowG, SolutionFamily.connection,
        LeviCivita] using hevolution
    rw [hevolution']
    exact hRhs
  have hvalue : f t x = hamiltonPerturbedHarnackQuadraticValue
      (E := E) (I := I) (M := M) S origin
      (hamiltonBarrierPhi epsilon barrierA origin h)
      (hamiltonBarrierPsi kappa epsilon barrierB origin)
        t x (extension t x) := by
    rw [hextension]
    rw [hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
      S origin (hamiltonBarrierPhi epsilon barrierA origin h)
        (hamiltonBarrierPsi kappa epsilon barrierB origin) t ht.1 x z hz]
    have hfQt : f t x = hamiltonPerturbedHarnackQuadraticAt
        (I := I) S clock phi0 psi0 x z.1 z.2 := by
      rw [hamiltonPerturbedHarnackQuadraticAt_eq_inner
        (I := I) S hS clock (hreg ht)]
      simp only [f, clock, phi0, psi0, a, psi, htestUTensorBase,
        htestWBase, htildeEqX, hbarEq, hamiltonMField,
        HarnackClock.elapsed, normSq0S_eq_inner,
        Tensor0SField.domDomCongr_apply]
      ring_nf
    simpa only [clock, phi0, psi0, a, psi, htildeEqX, hbarEq,
      hamiltonBarrierPhi, hamiltonBarrierPsi] using hfQt
  refine ⟨extension, f, timeDeriv, hextension, hvalue, hupperWithin, htime,
    hfSmooth.mdifferentiableAt (by simp),
    Filter.Eventually.of_forall (fun y ↦ hfSmooth.mdifferentiableAt (by simp)),
    gradientFun_mdiffAt (I := I) (S.base.metric t) hfSmooth x, hstrict⟩

private theorem exists_hamilton_barrier_early_interval
    {B n kappa epsilon S : Real}
    (hB : 0 <= B) (hn : 0 <= n) (hkappa : 0 < kappa)
    (hepsilon : 0 < epsilon) (hS : 0 < S) :
    exists eta : Real, 0 < eta ∧ eta <= S ∧
      forall tau phi psi : Real, 0 < tau -> tau <= eta ->
        epsilon <= phi -> kappa * epsilon <= psi ->
        0 < phi / tau - B * n - 2 * B ^ 2 * n ^ 3 / psi := by
  let D := B * n + 2 * B ^ 2 * n ^ 3 / (kappa * epsilon)
  have hke : 0 < kappa * epsilon := mul_pos hkappa hepsilon
  have hD : 0 <= D := by
    dsimp only [D]
    positivity
  let eta := min S (epsilon / (2 * (D + 1)))
  have hden : 0 < 2 * (D + 1) := by positivity
  have heta : 0 < eta := lt_min hS (div_pos hepsilon hden)
  refine ⟨eta, heta, min_le_left _ _, ?_⟩
  intro tau phi psi htau htauEta hphi hpsi
  have htauRatio : tau <= epsilon / (2 * (D + 1)) :=
    htauEta.trans (min_le_right _ _)
  have hDmul : D * tau < epsilon := by
    calc
      D * tau <= D * (epsilon / (2 * (D + 1))) :=
        mul_le_mul_of_nonneg_left htauRatio hD
      _ < epsilon := by
        rw [show D * (epsilon / (2 * (D + 1))) =
          D * epsilon / (2 * (D + 1)) by ring]
        apply (div_lt_iff₀ hden).2
        nlinarith [mul_pos hepsilon (show 0 < D + 2 by linarith)]
  have hDdiv : D < epsilon / tau := (lt_div_iff₀ htau).2 hDmul
  have hphiDiv : epsilon / tau <= phi / tau :=
    div_le_div_of_nonneg_right hphi htau.le
  have hnum : 0 <= 2 * B ^ 2 * n ^ 3 := by positivity
  have hfrac :
      2 * B ^ 2 * n ^ 3 / psi <=
        2 * B ^ 2 * n ^ 3 / (kappa * epsilon) :=
    div_le_div_of_nonneg_left hnum hke hpsi
  dsimp only [D] at hDdiv
  linarith

private theorem hamilton_barrier_tail_coefficient_pos
    {B n kappa epsilon S tau h phi psi : Real}
    (hB : 0 <= B) (hn : 0 <= n) (hkappa : 0 < kappa)
    (hepsilon : 0 < epsilon) (hS : 0 < S)
    (htau : 0 < tau) (htauS : tau <= S)
    (hphi : epsilon * h <= phi) (hpsi : kappa * epsilon <= psi)
    (hh : S / epsilon *
        (B * n + 2 * B ^ 2 * n ^ 3 / (kappa * epsilon) + 1) < h) :
    0 < phi / tau - B * n - 2 * B ^ 2 * n ^ 3 / psi := by
  have hke : 0 < kappa * epsilon := mul_pos hkappa hepsilon
  have hD : 0 <= B * n + 2 * B ^ 2 * n ^ 3 / (kappa * epsilon) := by
    positivity
  have hhpos : 0 < h := by
    have : 0 <= S / epsilon *
        (B * n + 2 * B ^ 2 * n ^ 3 / (kappa * epsilon) + 1) := by
      positivity
    linarith
  have hscale :
      B * n + 2 * B ^ 2 * n ^ 3 / (kappa * epsilon) + 1 <
        epsilon * h / S := by
    apply (lt_div_iff₀ hS).2
    calc
      (B * n + 2 * B ^ 2 * n ^ 3 / (kappa * epsilon) + 1) * S =
          epsilon * (S / epsilon *
            (B * n + 2 * B ^ 2 * n ^ 3 / (kappa * epsilon) + 1)) := by
        field_simp
      _ < epsilon * h := mul_lt_mul_of_pos_left hh hepsilon
  have hphiTau : epsilon * h / S <= phi / tau := by
    have hfirst : epsilon * h / S <= epsilon * h / tau := by
      exact div_le_div_of_nonneg_left
        (mul_nonneg hepsilon.le hhpos.le) htau htauS
    exact hfirst.trans (div_le_div_of_nonneg_right hphi htau.le)
  have hnum : 0 <= 2 * B ^ 2 * n ^ 3 := by positivity
  have hfrac :
      2 * B ^ 2 * n ^ 3 / psi <=
        2 * B ^ 2 * n ^ 3 / (kappa * epsilon) :=
    div_le_div_of_nonneg_left hnum hke hpsi
  linarith

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackQuadraticAt_pos_of_lower_bound
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (phi psi coefficient : Real)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x)
    (hpsi : 0 < psi) (hcoefficient : 0 < coefficient)
    (hne : (U, W) ≠ 0)
    (hlower :
      hamiltonPerturbedHarnackQuadraticAt (I := I) S clock phi psi x U W >=
        psi / 2 * normSq0S (I := I) (S.base.metric clock.time) x 2
            U.toTensor0S +
          coefficient *
            normSq0S (I := I) (S.base.metric clock.time) x 1 W) :
    0 < hamiltonPerturbedHarnackQuadraticAt
      (I := I) S clock phi psi x U W := by
  by_cases hU : U = 0
  · have hW : W ≠ 0 := by
      intro hW
      apply hne
      simp [hU, hW]
    have hfirst : 0 <=
        psi / 2 * normSq0S (I := I) (S.base.metric clock.time) x 2
          U.toTensor0S :=
      mul_nonneg (div_nonneg hpsi.le (by norm_num))
        (normSq0S_nonneg (I := I) (S.base.metric clock.time) x 2 U.toTensor0S)
    have hsecond : 0 < coefficient *
        normSq0S (I := I) (S.base.metric clock.time) x 1 W :=
      mul_pos hcoefficient
        ((tensor0SMetricData (I := I) (S.base.metric clock.time) x 1).inner_pos_of_ne_zero
          hW)
    exact (add_pos_of_nonneg_of_pos hfirst hsecond).trans_le hlower
  · have hfirst : 0 <
        psi / 2 * normSq0S (I := I) (S.base.metric clock.time) x 2
          U.toTensor0S :=
      mul_pos (div_pos hpsi (by norm_num))
        ((tensor0SMetricData (I := I) (S.base.metric clock.time) x 2).inner_pos_of_ne_zero
          (harnackTwoForm_toTensor0S_ne_zero (I := I) hU))
    have hsecond : 0 <= coefficient *
        normSq0S (I := I) (S.base.metric clock.time) x 1 W :=
      mul_nonneg hcoefficient.le
        (normSq0S_nonneg (I := I) (S.base.metric clock.time) x 1 W)
    exact (add_pos_of_pos_of_nonneg hfirst hsecond).trans_le hlower

private theorem exists_hamiltonPerturbedHarnackQuadratic_barrier_localization
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {alphaMinus origin stop C A B kappa epsilon : Real}
    (hbuffer : alphaMinus < origin)
    (horiginStop : origin < stop)
    (hslab : Set.Icc alphaMinus stop ⊆ D.carrier)
    (hreg : Set.Ioc alphaMinus stop ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric alphaMinus))
    (hC : 0 <= C)
    (hcurv : forall t, t ∈ Set.Icc alphaMinus stop -> forall x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) <= C)
    (hR : forall t, t ∈ Set.Icc origin stop -> forall x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hA : 0 <= A) (hB : 0 <= B) (hkappa : 0 < kappa)
    (hepsilon : 0 < epsilon)
    (h : M -> Real) (hproper : IsProperMap h) (hh : forall x, 1 <= h x) :
    exists eta : Real, exists K : Set M,
      0 < eta ∧ eta <= stop - origin ∧ IsCompact K ∧
        (forall clock : HarnackClock, clock.origin = origin ->
          clock.time ∈ Set.Ioc origin (origin + eta) -> forall x : M,
          forall U : HamiltonHarnackTwoForm (TangentSpace I x),
          forall W : Tensor0SSpace 1 I x, (U, W) ≠ 0 ->
            0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S
              clock
              (hamiltonBarrierPhi epsilon A origin h clock.time x)
              (hamiltonBarrierPsi kappa epsilon B origin clock.time) x U W) ∧
        (forall clock : HarnackClock, clock.origin = origin ->
          clock.time ∈ Set.Icc (origin + eta) stop -> forall x : M,
          x ∉ K -> forall U : HamiltonHarnackTwoForm (TangentSpace I x),
          forall W : Tensor0SSpace 1 I x, (U, W) ≠ 0 ->
            0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S
              clock
              (hamiltonBarrierPhi epsilon A origin h clock.time x)
              (hamiltonBarrierPsi kappa epsilon B origin clock.time) x U W) := by
  obtain ⟨B0, hB0, hlower⟩ :=
    exists_hamiltonPerturbedHarnackQuadratic_slab_lower_bound
      (I := I) S hS hbuffer horiginStop.le hslab hreg hcomplete hC hcurv hR
  let n : Real := Module.finrank Real E
  have hn : 0 <= n := by positivity
  obtain ⟨eta, heta, hetaS, hearlyCoefficient⟩ :=
    exists_hamilton_barrier_early_interval hB0 hn hkappa hepsilon
      (sub_pos.mpr horiginStop)
  let threshold : Real := (stop - origin) / epsilon *
    (B0 * n + 2 * B0 ^ 2 * n ^ 3 / (kappa * epsilon) + 1)
  let K : Set M := h ⁻¹' Set.Icc 1 threshold
  have hK : IsCompact K := hproper.isCompact_preimage isCompact_Icc
  refine ⟨eta, K, heta, hetaS, hK, ?_, ?_⟩
  · intro clock hclock ht x U W hne
    rcases ht with ⟨htorigin, htupper⟩
    have htstop : clock.time <= stop := by linarith
    have htime : clock.time ∈ Set.Icc origin stop := ⟨htorigin.le, htstop⟩
    have htau : 0 < clock.elapsed := clock.elapsed_pos
    have htauEta : clock.elapsed <= eta := by
      rw [HarnackClock.elapsed, hclock]
      linarith
    have hAexp : 1 <= Real.exp (A * (clock.time - origin)) :=
      Real.one_le_exp (mul_nonneg hA (sub_nonneg.mpr htorigin.le))
    have hBexp : 1 <= Real.exp (B * (clock.time - origin)) :=
      Real.one_le_exp (mul_nonneg hB (sub_nonneg.mpr htorigin.le))
    have hphi : epsilon <=
        hamiltonBarrierPhi epsilon A origin h clock.time x := by
      calc
        epsilon <= epsilon * Real.exp (A * (clock.time - origin)) := by
          simpa using mul_le_mul_of_nonneg_left hAexp hepsilon.le
        _ = epsilon * Real.exp (A * (clock.time - origin)) * 1 := by ring
        _ <= epsilon * Real.exp (A * (clock.time - origin)) * h x :=
          mul_le_mul_of_nonneg_left (hh x)
            (mul_nonneg hepsilon.le (Real.exp_nonneg _))
        _ = hamiltonBarrierPhi epsilon A origin h clock.time x := rfl
    have hpsiLower : kappa * epsilon <=
        hamiltonBarrierPsi kappa epsilon B origin clock.time := by
      calc
        kappa * epsilon = kappa * epsilon * 1 := by ring
        _ <= kappa * epsilon * Real.exp (B * (clock.time - origin)) :=
          mul_le_mul_of_nonneg_left hBexp (mul_pos hkappa hepsilon).le
        _ = hamiltonBarrierPsi kappa epsilon B origin clock.time := rfl
    have hpsi : 0 <
        hamiltonBarrierPsi kappa epsilon B origin clock.time := by
      unfold hamiltonBarrierPsi
      positivity
    have hcoefficient := hearlyCoefficient clock.elapsed
      (hamiltonBarrierPhi epsilon A origin h clock.time x)
      (hamiltonBarrierPsi kappa epsilon B origin clock.time)
      htau htauEta hphi hpsiLower
    have hQ := hlower clock htime x
      (hamiltonBarrierPhi epsilon A origin h clock.time x)
      (hamiltonBarrierPsi kappa epsilon B origin clock.time) hpsi U W
    exact hamiltonPerturbedHarnackQuadraticAt_pos_of_lower_bound
      (I := I) S clock x _ _ _ U W hpsi hcoefficient hne hQ
  · intro clock hclock ht x hxK U W hne
    rcases ht with ⟨htlower, htstop⟩
    have horiginT : origin < clock.time :=
      lt_of_lt_of_le (lt_add_of_pos_right origin heta) htlower
    have htime : clock.time ∈ Set.Icc origin stop :=
      ⟨horiginT.le, htstop⟩
    have htau : 0 < clock.elapsed := clock.elapsed_pos
    have htauS : clock.elapsed <= stop - origin := by
      rw [HarnackClock.elapsed, hclock]
      linarith
    have hxThreshold : threshold < h x := by
      by_contra hnot
      apply hxK
      exact ⟨hh x, le_of_not_gt hnot⟩
    have hAexp : 1 <= Real.exp (A * (clock.time - origin)) :=
      Real.one_le_exp (mul_nonneg hA (sub_nonneg.mpr horiginT.le))
    have hBexp : 1 <= Real.exp (B * (clock.time - origin)) :=
      Real.one_le_exp (mul_nonneg hB (sub_nonneg.mpr horiginT.le))
    have hphi : epsilon * h x <=
        hamiltonBarrierPhi epsilon A origin h clock.time x := by
      calc
        epsilon * h x = epsilon * 1 * h x := by ring
        _ <= epsilon * Real.exp (A * (clock.time - origin)) * h x := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hAexp hepsilon.le) (le_trans zero_le_one (hh x))
        _ = hamiltonBarrierPhi epsilon A origin h clock.time x := rfl
    have hpsiLower : kappa * epsilon <=
        hamiltonBarrierPsi kappa epsilon B origin clock.time := by
      calc
        kappa * epsilon = kappa * epsilon * 1 := by ring
        _ <= kappa * epsilon * Real.exp (B * (clock.time - origin)) :=
          mul_le_mul_of_nonneg_left hBexp (mul_pos hkappa hepsilon).le
        _ = hamiltonBarrierPsi kappa epsilon B origin clock.time := rfl
    have hpsi : 0 <
        hamiltonBarrierPsi kappa epsilon B origin clock.time := by
      unfold hamiltonBarrierPsi
      positivity
    have hcoefficient := hamilton_barrier_tail_coefficient_pos
      hB0 hn hkappa hepsilon (sub_pos.mpr horiginStop)
      htau htauS hphi hpsiLower (by
        simpa only [threshold, n] using hxThreshold)
    have hQ := hlower clock htime x
      (hamiltonBarrierPhi epsilon A origin h clock.time x)
      (hamiltonBarrierPsi kappa epsilon B origin clock.time) hpsi U W
    exact hamiltonPerturbedHarnackQuadraticAt_pos_of_lower_bound
      (I := I) S clock x _ _ _ U W hpsi hcoefficient hne hQ

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackQuadraticValue_compact_representatives
    [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (origin stop eta : Real) (phi : Real -> M -> Real) (psi : Real -> Real)
    (gRef : SmoothRiemannianMetric I M) (K : Set M)
    (heta : 0 < eta) (hK : IsCompact K)
    (hearly : forall clock : HarnackClock, clock.origin = origin ->
      clock.time ∈ Set.Ioc origin (origin + eta) -> forall x : M,
      forall U : HamiltonHarnackTwoForm (TangentSpace I x),
      forall W : Tensor0SSpace 1 I x, (U, W) ≠ 0 ->
        0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S clock
          (phi clock.time x) (psi clock.time) x U W)
    (htail : forall clock : HarnackClock, clock.origin = origin ->
      clock.time ∈ Set.Icc (origin + eta) stop -> forall x : M,
      x ∉ K -> forall U : HamiltonHarnackTwoForm (TangentSpace I x),
      forall W : Tensor0SSpace 1 I x, (U, W) ≠ 0 ->
        0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S clock
          (phi clock.time x) (psi clock.time) x U W) :
    let L : Set (HarnackCarrierTotal (E := E) (I := I) (M := M)) :=
      {z | z.proj ∈ K ∧
        harnackCarrierNormSq (E := E) (I := I) (M := M) gRef z = 1}
    IsCompact L ∧
      (forall t, t ∈ Set.Ioc origin (origin + eta) -> forall x : M,
        forall z : HarnackCarrierFiber (E := E) (I := I) (M := M) x,
          0 < hamiltonPerturbedHarnackQuadraticValue
            (E := E) (I := I) (M := M) S origin phi psi t x z) ∧
      (forall t, t ∈ Set.Icc (origin + eta) stop ->
        forall z : HarnackCarrierTotal (E := E) (I := I) (M := M),
          hamiltonPerturbedHarnackQuadraticValue
              (E := E) (I := I) (M := M) S origin phi psi
                t z.proj z.2 <= 0 ->
            exists w, w ∈ L ∧
              hamiltonPerturbedHarnackQuadraticValue
                  (E := E) (I := I) (M := M) S origin phi psi
                    t w.proj w.2 <= 0 ∧
                (hamiltonPerturbedHarnackQuadraticValue
                    (E := E) (I := I) (M := M) S origin phi psi
                      t z.proj z.2 < 0 ->
                  hamiltonPerturbedHarnackQuadraticValue
                    (E := E) (I := I) (M := M) S origin phi psi
                      t w.proj w.2 < 0)) := by
  dsimp only
  let L : Set (HarnackCarrierTotal (E := E) (I := I) (M := M)) :=
    {z | z.proj ∈ K ∧
      harnackCarrierNormSq (E := E) (I := I) (M := M) gRef z = 1}
  have hL : IsCompact L := harnackCarrierNormSq_level_isCompact
    (E := E) (I := I) (M := M) gRef hK
  refine ⟨hL, ?_, ?_⟩
  · intro t ht x z
    by_cases hz : z = 0
    · subst z
      rw [hamiltonPerturbedHarnackQuadraticValue_zero]
      norm_num
    · let clock : HarnackClock := ⟨origin, t, ht.1⟩
      rw [hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
        S origin phi psi t ht.1 x z hz]
      exact hearly clock rfl ht x z.1 z.2 hz
  · intro t ht z hzq
    have horiginT : origin < t :=
      lt_of_lt_of_le (lt_add_of_pos_right origin heta) ht.1
    have hz : z.2 ≠ 0 := by
      intro hz0
      rw [hz0, hamiltonPerturbedHarnackQuadraticValue_zero] at hzq
      norm_num at hzq
    let clock : HarnackClock := ⟨origin, t, horiginT⟩
    have hzbase : z.proj ∈ K := by
      by_contra hzK
      have hQ : 0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S clock
          (phi t z.proj) (psi t) z.proj z.2.1 z.2.2 :=
        htail clock rfl ht z.proj hzK z.2.1 z.2.2 hz
      have hqeq := hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
        S origin phi psi
          t horiginT z.proj z.2 hz
      exact (not_lt_of_ge hzq) (hqeq.symm ▸ hQ)
    let qnorm := harnackCarrierNormSq
      (E := E) (I := I) (M := M) gRef z
    have hqnorm : 0 < qnorm :=
      harnackCarrierNormSq_pos (E := E) (I := I) (M := M) gRef z hz
    let c := (Real.sqrt qnorm)⁻¹
    have hc : c ≠ 0 := inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 hqnorm))
    let zn := normalizeHarnackCarrier
      (E := E) (I := I) (M := M) gRef z.proj z.2
    have hzn : zn = c • z.2 := by
      simp only [zn, normalizeHarnackCarrier, ite_eq_right hz, c, qnorm]
    have hznne : zn ≠ 0 := by
      rw [hzn]
      exact smul_ne_zero hc hz
    let w : HarnackCarrierTotal (E := E) (I := I) (M := M) :=
      Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) z.proj zn
    have hwnorm : harnackCarrierNormSq
        (E := E) (I := I) (M := M) gRef w = 1 := by
      exact normalizeHarnackCarrier_normSq
        (E := E) (I := I) (M := M) gRef z.proj z.2 hz
    have hwL : w ∈ L := ⟨hzbase, hwnorm⟩
    have hqz := hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
      S origin phi psi
        t horiginT z.proj z.2 hz
    have hqw := hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
      S origin phi psi
        t horiginT w.proj w.2 hznne
    have hscale :
        hamiltonPerturbedHarnackQuadraticAt (I := I) S clock
            (phi t z.proj) (psi t) z.proj zn.1 zn.2 =
          c ^ 2 * hamiltonPerturbedHarnackQuadraticAt (I := I) S clock
            (phi t z.proj) (psi t) z.proj z.2.1 z.2.2 := by
      rw [hzn]
      exact hamiltonPerturbedHarnackQuadraticAt_smul
        (I := I) S clock (phi t z.proj) (psi t) z.proj c z.2.1 z.2.2
    have hvalue : hamiltonPerturbedHarnackQuadraticValue
          (E := E) (I := I) (M := M) S origin phi psi t w.proj w.2 =
        c ^ 2 * hamiltonPerturbedHarnackQuadraticValue
          (E := E) (I := I) (M := M) S origin phi psi t z.proj z.2 := by
      rw [hqw, hqz]
      exact hscale
    refine ⟨w, hwL, ?_, ?_⟩
    · rw [hvalue]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hzq
    · intro hstrict
      rw [hvalue]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) hstrict

private theorem hamiltonCoordinateQuadratic_continuous
    {Idx : Type*} [Fintype Idx]
    {P : Type*} [TopologicalSpace P]
    (gInv : P → Idx → Idx → Real)
    (R : P → (Fin 4 → Idx) → Real)
    (Pterm : P → (Fin 3 → Idx) → Real)
    (Mterm : P → (Fin 2 → Idx) → Real)
    (U : P → (Fin 2 → Idx) → Real)
    (W : P → (Fin 1 → Idx) → Real)
    (hgInv : ∀ i j, Continuous (fun q => gInv q i j))
    (hR : ∀ slots, Continuous (fun q => R q slots))
    (hP : ∀ slots, Continuous (fun q => Pterm q slots))
    (hM : ∀ slots, Continuous (fun q => Mterm q slots))
    (hU : ∀ slots, Continuous (fun q => U q slots))
    (hW : ∀ slots, Continuous (fun q => W q slots)) :
    Continuous (hamiltonCoordinateQuadratic gInv R Pterm Mterm U W) := by
  have hInvProd {s : Nat} (A B : Fin s → Idx) : Continuous
      (fun q : P => ∏ a : Fin s, gInv q (A a) (B a)) :=
    continuous_finsetProd Finset.univ fun a _ => hgInv (A a) (B a)
  have hcurvSummand (A B : Fin 4 → Idx) : Continuous
      (fun q : P =>
        (∏ a : Fin 4, gInv q (A a) (B a)) *
          R q (fun a => A (curvatureSlotSwap a)) *
            (U q (fun a => B (Fin.castAdd 2 a)) *
              U q (fun a => B (Fin.natAdd 2 a)))) :=
    ((hInvProd A B).mul (hR (fun a => A (curvatureSlotSwap a)))).mul
      ((hU (fun a => B (Fin.castAdd 2 a))).mul
        (hU (fun a => B (Fin.natAdd 2 a))))
  have hpSummand (A B : Fin 3 → Idx) : Continuous
      (fun q : P =>
        (∏ a : Fin 3, gInv q (A a) (B a)) * Pterm q A *
          (U q (fun a => B (Fin.castAdd 1 a)) *
            W q (fun a => B (Fin.natAdd 2 a)))) :=
    ((hInvProd A B).mul (hP A)).mul
      ((hU (fun a => B (Fin.castAdd 1 a))).mul
        (hW (fun a => B (Fin.natAdd 2 a))))
  have hmSummand (A B : Fin 2 → Idx) : Continuous
      (fun q : P =>
        (∏ a : Fin 2, gInv q (A a) (B a)) * Mterm q A *
          (W q (fun a => B (Fin.castAdd 1 a)) *
            W q (fun a => B (Fin.natAdd 1 a)))) :=
    ((hInvProd A B).mul (hM A)).mul
      ((hW (fun a => B (Fin.castAdd 1 a))).mul
        (hW (fun a => B (Fin.natAdd 1 a))))
  unfold hamiltonCoordinateQuadratic
  exact ((continuous_finsetSum Finset.univ fun A _ =>
    continuous_finsetSum Finset.univ fun B _ => hcurvSummand A B).add
      (continuous_const.mul
        (continuous_finsetSum Finset.univ fun A _ =>
          continuous_finsetSum Finset.univ fun B _ => hpSummand A B))).add
    (continuous_finsetSum Finset.univ fun A _ =>
      continuous_finsetSum Finset.univ fun B _ => hmSummand A B)

private def tensorCoordinateNormSq
    {Idx : Type*} [Fintype Idx] {P : Type*} {s : Nat}
    (gInv : P → Idx → Idx → Real)
    (A : P → (Fin s → Idx) → Real) (q : P) : Real :=
  ∑ I0 : Fin s → Idx, ∑ J0 : Fin s → Idx,
    (∏ a : Fin s, gInv q (I0 a) (J0 a)) * A q I0 * A q J0

private theorem tensorCoordinateNormSq_continuous
    {Idx : Type*} [Fintype Idx] {P : Type*} [TopologicalSpace P]
    {s : Nat}
    (gInv : P → Idx → Idx → Real)
    (A : P → (Fin s → Idx) → Real)
    (hgInv : ∀ i j, Continuous (fun q => gInv q i j))
    (hA : ∀ slots, Continuous (fun q => A q slots)) :
    Continuous (tensorCoordinateNormSq gInv A) := by
  apply continuous_finsetSum
  intro I0 _
  apply continuous_finsetSum
  intro J0 _
  exact ((continuous_finsetProd Finset.univ fun a _ =>
    hgInv (I0 a) (J0 a)).mul (hA I0)).mul (hA J0)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem metricFamilyNormSq_sections_continuous
    [I.Boundaryless]
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {K : Set Real} (hK : K ⊆ D.regular)
    {P : Type*} [TopologicalSpace P] {s : Nat}
    (time : P → {t : Real // t ∈ K}) (htime : Continuous time)
    (b : P → M) (hb : Continuous b)
    (A : (q : P) → Tensor0SSpace s I (b q))
    (hA : Continuous
      (fun q : P => Bundle.TotalSpace.mk' (Tensor0SModel s Real E) (b q) (A q))) :
    Continuous (fun q : P => normSq0S (I := I) (G.metric (time q).1)
      (b q) s (A q)) := by
  rw [continuous_iff_continuousAt]
  intro q0
  let alpha : M := b q0
  let V : Set P := {q | b q ∈ chartLeviCivitaGoodSet (I := I) alpha}
  have hVopen : IsOpen V :=
    (chartLeviCivitaGoodSet_isOpen (I := I) alpha).preimage hb
  have hq0V : q0 ∈ V := self_mem_chartLeviCivitaGoodSet (I := I) (α := alpha)
  have hlocal : ContinuousOn
      (fun q : P => normSq0S (I := I) (G.metric (time q).1)
        (b q) s (A q)) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    let Q := {q : P // q ∈ V}
    let bQ : Q → M := fun q => b q.1
    let pull : Q → {t : Real // t ∈ K} × M := fun q => (time q.1, b q.1)
    have hbQ : Continuous bQ := hb.comp continuous_subtype_val
    have hpull : Continuous pull :=
      (htime.comp continuous_subtype_val).prodMk hbQ
    have hbase (q : Q) :
        bQ q ∈ (trivializationAt E (TangentSpace I) alpha).baseSet :=
      chartLeviCivitaGoodSet_mem_baseSet (I := I) q.2
    have hslot (i : Fin (Module.finrank Real E)) : Continuous
        (fun q : Q => Bundle.TotalSpace.mk' E (bQ q)
          (chartBasisVecFiber (I := I) alpha i (bQ q))) :=
      (chartBasisVec_contMDiffOn (I := I) alpha i).continuousOn.comp_continuous
        hbQ hbase
    have hinv (i j : Fin (Module.finrank Real E)) : Continuous
        (fun q : Q => chartInvGramMatrix (I := I) (G.metric (time q.1).1)
          alpha (bQ q) i j) := by
      exact chartInvGramMatrix_family_comp_continuous
        (I := I) hG hK alpha pull hpull (fun q => q.2) i j
    have hcomp (slots : Fin s → Fin (Module.finrank Real E)) : Continuous
        (fun q : Q => A q.1
          (fun a => chartBasisVecFiber (I := I) alpha (slots a) (bQ q))) :=
      TensorMultilinear.continuous_section_apply_base
        (𝕜 := Real) (I := I) (M := M) bQ hbQ (fun q : Q => A q.1)
        (hA.comp continuous_subtype_val)
        (fun a q => chartBasisVecFiber (I := I) alpha (slots a) (bQ q))
        (fun a => hslot (slots a))
    let gInv : Q → Fin (Module.finrank Real E) →
        Fin (Module.finrank Real E) → Real := fun q i j =>
      chartInvGramMatrix (I := I) (G.metric (time q.1).1) alpha (bQ q) i j
    let Acomp : Q → (Fin s → Fin (Module.finrank Real E)) → Real :=
      fun q slots => A q.1
        (fun a => chartBasisVecFiber (I := I) alpha (slots a) (bQ q))
    have hsum : Continuous (tensorCoordinateNormSq gInv Acomp) :=
      tensorCoordinateNormSq_continuous gInv Acomp
        (fun i j => by simpa only [gInv] using hinv i j)
        (fun slots => by simpa only [Acomp] using hcomp slots)
    refine hsum.congr ?_
    intro q
    let basis := chartBasisFamily (I := I) alpha (hbase q)
    have hinverse : MetricInverseInBasis (I := I)
        (G.metric (time q.1).1) (bQ q) basis
        (fun i j => chartInvGramMatrix (I := I)
          (G.metric (time q.1).1) alpha (bQ q) i j) := by
      simpa only [basis] using chartInvGram_inverse
        (I := I) (G.metric (time q.1).1) alpha (hbase q)
    change tensorCoordinateNormSq gInv Acomp q =
      normSq0S (I := I) (G.metric (time q.1).1) (bQ q) s (A q.1)
    symm
    rw [normSq0S_eq_coord (I := I) (G.metric (time q.1).1)
      (bQ q) s basis _ hinverse]
    unfold coordInner0S tensorCoordinateNormSq tensor0SComponent gInv Acomp
    simp only [basis, chartBasisFamily_apply]
  exact hlocal.continuousAt (hVopen.mem_nhds hq0V)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamiltonCoordinateQuadratic_sections_continuous
    {P : Type*} [TopologicalSpace P]
    (b : P → M) (hb : Continuous b)
    (v : Fin (Module.finrank Real E) →
      (q : P) → TangentSpace I (b q))
    (hv : ∀ i, Continuous
      (fun q : P => Bundle.TotalSpace.mk' E (b q) (v i q)))
    (gInv : P → Fin (Module.finrank Real E) →
      Fin (Module.finrank Real E) → Real)
    (hgInv : ∀ i j, Continuous (fun q => gInv q i j))
    (R : (q : P) → Tensor0SSpace 4 I (b q))
    (hR : Continuous
      (fun q : P => Bundle.TotalSpace.mk' (Tensor0SModel 4 Real E) (b q) (R q)))
    (Pterm : (q : P) → Tensor0SSpace 3 I (b q))
    (hP : Continuous
      (fun q : P => Bundle.TotalSpace.mk' (Tensor0SModel 3 Real E) (b q) (Pterm q)))
    (Mterm : (q : P) → Tensor0SSpace 2 I (b q))
    (hM : Continuous
      (fun q : P => Bundle.TotalSpace.mk' (Tensor0SModel 2 Real E) (b q) (Mterm q)))
    (U : (q : P) → Tensor0SSpace 2 I (b q))
    (hU : Continuous
      (fun q : P => Bundle.TotalSpace.mk' (Tensor0SModel 2 Real E) (b q) (U q)))
    (W : (q : P) → Tensor0SSpace 1 I (b q))
    (hW : Continuous
      (fun q : P => Bundle.TotalSpace.mk' (Tensor0SModel 1 Real E) (b q) (W q))) :
    Continuous
      (hamiltonCoordinateQuadratic gInv
        (fun q slots => R q (fun a => v (slots a) q))
        (fun q slots => Pterm q (fun a => v (slots a) q))
        (fun q slots => Mterm q (fun a => v (slots a) q))
        (fun q slots => U q (fun a => v (slots a) q))
        (fun q slots => W q (fun a => v (slots a) q))) := by
  have hRcomp (slots : Fin 4 → Fin (Module.finrank Real E)) : Continuous
      (fun q : P => R q (fun a => v (slots a) q)) :=
    TensorMultilinear.continuous_section_apply_base
      (𝕜 := Real) (I := I) (M := M) b hb R hR
      (fun a q => v (slots a) q) (fun a => hv (slots a))
  have hPcomp (slots : Fin 3 → Fin (Module.finrank Real E)) : Continuous
      (fun q : P => Pterm q (fun a => v (slots a) q)) :=
    TensorMultilinear.continuous_section_apply_base
      (𝕜 := Real) (I := I) (M := M) b hb Pterm hP
      (fun a q => v (slots a) q) (fun a => hv (slots a))
  have hMcomp (slots : Fin 2 → Fin (Module.finrank Real E)) : Continuous
      (fun q : P => Mterm q (fun a => v (slots a) q)) :=
    TensorMultilinear.continuous_section_apply_base
      (𝕜 := Real) (I := I) (M := M) b hb Mterm hM
      (fun a q => v (slots a) q) (fun a => hv (slots a))
  have hUcomp (slots : Fin 2 → Fin (Module.finrank Real E)) : Continuous
      (fun q : P => U q (fun a => v (slots a) q)) :=
    TensorMultilinear.continuous_section_apply_base
      (𝕜 := Real) (I := I) (M := M) b hb U hU
      (fun a q => v (slots a) q) (fun a => hv (slots a))
  have hWcomp (slots : Fin 1 → Fin (Module.finrank Real E)) : Continuous
      (fun q : P => W q (fun a => v (slots a) q)) :=
    TensorMultilinear.continuous_section_apply_base
      (𝕜 := Real) (I := I) (M := M) b hb W hW
      (fun a q => v (slots a) q) (fun a => hv (slots a))
  exact hamiltonCoordinateQuadratic_continuous _ _ _ _ _ _ hgInv
    hRcomp hPcomp hMcomp hUcomp hWcomp

omit [SigmaCompactSpace M] in
theorem hamiltonHarnackQuadratic_continuous [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (origin : Real) {K : Set Real}
    (hK : K ⊆ D.regular) (horigin : ∀ t ∈ K, origin < t) :
    Continuous
      (fun q : {t : Real // t ∈ K} ×
          HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        hamiltonHarnackQuadraticAt (I := I) S
          ⟨origin, q.1.1, horigin q.1.1 q.1.2⟩
          q.2.proj q.2.2.1 q.2.2.2) := by
  classical
  let P := {t : Real // t ∈ K} ×
    HarnackCarrierTotal (E := E) (I := I) (M := M)
  have hbaseP : Continuous (fun q : P => q.2.proj) :=
    (FiberBundle.continuous_proj (HarnackCarrierModel (E := E))
      (HarnackCarrierFiber (E := E) (I := I) (M := M))).comp continuous_snd
  have hKcarrier : K ⊆ D.carrier := fun _ ht => D.regular_subset (hK ht)
  have hrmFamily := hS.rm04Cont.mono hKcarrier
  have hpFamily := hamiltonPAt_family_continuous (I := I) S hS hK
  have hmFamily := hamiltonMAt_origin_family_continuous
    (I := I) S hS origin hK horigin
  rw [continuous_iff_continuousAt]
  intro q0
  let alpha : M := q0.2.proj
  let V : Set P :=
    {q | q.2.proj ∈ chartLeviCivitaGoodSet (I := I) alpha}
  have hVopen : IsOpen V :=
    (chartLeviCivitaGoodSet_isOpen (I := I) alpha).preimage hbaseP
  have hq0V : q0 ∈ V := by
    exact self_mem_chartLeviCivitaGoodSet (I := I) (α := alpha)
  have hlocal : ContinuousOn
      (fun q : P =>
        hamiltonHarnackQuadraticAt (I := I) S
          ⟨origin, q.1.1, horigin q.1.1 q.1.2⟩
          q.2.proj q.2.2.1 q.2.2.2) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    let Q := {q : P // q ∈ V}
    let b : Q → M := fun q => q.1.2.proj
    have hb : Continuous b := hbaseP.comp continuous_subtype_val
    let pull : Q → {t : Real // t ∈ K} × M :=
      fun q => (q.1.1, q.1.2.proj)
    have hpull : Continuous pull :=
      (continuous_fst.comp continuous_subtype_val).prodMk hb
    have hbase (q : Q) :
        b q ∈ (trivializationAt E (TangentSpace I) alpha).baseSet := by
      exact chartLeviCivitaGoodSet_mem_baseSet (I := I) q.2
    have hslot (i : Fin (Module.finrank Real E)) : Continuous
        (fun q : Q => Bundle.TotalSpace.mk' E (b q)
          (chartBasisVecFiber (I := I) alpha i (b q))) := by
      exact (chartBasisVec_contMDiffOn (I := I) alpha i).continuousOn.comp_continuous
        hb hbase
    have hrmTotal : Continuous
        (fun q : Q => Bundle.TotalSpace.mk' (Tensor0SModel 4 Real E) (b q)
          (S.base.rm04 q.1.1.1 (b q))) := by
      unfold tensor0SFamilyContinuousOnSet at hrmFamily
      exact hrmFamily.comp hpull
    have hpTotal : Continuous
        (fun q : Q => Bundle.TotalSpace.mk' (Tensor0SModel 3 Real E) (b q)
          (hamiltonPAt (I := I) (S.base.metric q.1.1.1) (b q))) := by
      unfold tensor0SFamilyContinuousOnSet at hpFamily
      change Continuous
        ((fun q : {t : Real // t ∈ K} × M =>
          Bundle.TotalSpace.mk' (Tensor0SModel 3 Real E) q.2
            (hamiltonPAt (I := I) (S.base.metric q.1.1) q.2)) ∘ pull)
      simpa only [SolutionOn.family_metric] using hpFamily.comp hpull
    have hmTotal : Continuous
        (fun q : Q => Bundle.TotalSpace.mk' (Tensor0SModel 2 Real E) (b q)
          (hamiltonMbarAt (I := I) (S.base.metric q.1.1.1) (b q) +
            (1 / (2 * (q.1.1.1 - origin)) : Real) •
              metricRicci (I := I) (M := M)
                (S.base.metric q.1.1.1) (b q))) := by
      unfold tensor0SFamilyContinuousOnSet at hmFamily
      change Continuous
        ((fun q : {t : Real // t ∈ K} × M =>
          Bundle.TotalSpace.mk' (Tensor0SModel 2 Real E) q.2
            (hamiltonMbarAt (I := I) (S.base.metric q.1.1) q.2 +
              (1 / (2 * (q.1.1 - origin)) : Real) •
                metricRicci (I := I) (M := M)
                  (S.base.metric q.1.1) q.2)) ∘ pull)
      simpa only [SolutionOn.family_metric] using hmFamily.comp hpull
    have huTotal : Continuous
        (fun q : Q => Bundle.TotalSpace.mk' (Tensor0SModel 2 Real E) (b q)
          (HamiltonHarnackTwoForm.toTensor0S (I := I) q.1.2.2.1)) := by
      exact (harnackTwoFormToTensorTotal_continuous.comp
        harnackCarrier_first_continuous).comp
          (continuous_snd.comp continuous_subtype_val)
    have hwTotal : Continuous
        (fun q : Q => Bundle.TotalSpace.mk' (Tensor0SModel 1 Real E) (b q)
          q.1.2.2.2) := by
      exact harnackCarrier_second_continuous.comp
        (continuous_snd.comp continuous_subtype_val)
    have hinv (i j : Fin (Module.finrank Real E)) : Continuous
        (fun q : Q =>
          (chartInvGramMatrix (I := I) (S.base.metric q.1.1.1)
            alpha (b q)) i j) := by
      have hraw := chartInvGramMatrix_family_comp_continuous
        (I := I) (G := S.family) hS.smoothMetric hK alpha pull hpull
        (fun q => q.2) i j
      simpa only [pull, b, SolutionOn.family_metric] using hraw
    let gInv : Q → Fin (Module.finrank Real E) →
        Fin (Module.finrank Real E) → Real := fun q i j =>
      (chartInvGramMatrix (I := I) (S.base.metric q.1.1.1)
        alpha (b q)) i j
    let Rcomp : Q → (Fin 4 → Fin (Module.finrank Real E)) → Real := fun q slots =>
      S.base.rm04 q.1.1.1 (b q)
        (fun a => chartBasisVecFiber (I := I) alpha (slots a) (b q))
    let Pcomp : Q → (Fin 3 → Fin (Module.finrank Real E)) → Real := fun q slots =>
      hamiltonPAt (I := I) (S.base.metric q.1.1.1) (b q)
        (fun a => chartBasisVecFiber (I := I) alpha (slots a) (b q))
    let Mcomp : Q → (Fin 2 → Fin (Module.finrank Real E)) → Real := fun q slots =>
      (hamiltonMbarAt (I := I) (S.base.metric q.1.1.1) (b q) +
        (1 / (2 * (q.1.1.1 - origin)) : Real) •
          metricRicci (I := I) (M := M) (S.base.metric q.1.1.1) (b q))
        (fun a => chartBasisVecFiber (I := I) alpha (slots a) (b q))
    let Ucomp : Q → (Fin 2 → Fin (Module.finrank Real E)) → Real := fun q slots =>
      HamiltonHarnackTwoForm.toTensor0S (I := I) q.1.2.2.1
        (fun a => chartBasisVecFiber (I := I) alpha (slots a) (b q))
    let Wcomp : Q → (Fin 1 → Fin (Module.finrank Real E)) → Real := fun q slots =>
      q.1.2.2.2 (fun a => chartBasisVecFiber (I := I) alpha (slots a) (b q))
    have hsum : Continuous
        (hamiltonCoordinateQuadratic gInv Rcomp Pcomp Mcomp Ucomp Wcomp) :=
      hamiltonCoordinateQuadratic_sections_continuous
        (I := I) (M := M) b hb
        (fun i q => chartBasisVecFiber (I := I) alpha i (b q)) hslot
        gInv (fun i j => by simpa only [gInv] using hinv i j)
        (fun q => S.base.rm04 q.1.1.1 (b q)) hrmTotal
        (fun q => hamiltonPAt (I := I)
          (S.base.metric q.1.1.1) (b q)) hpTotal
        (fun q => hamiltonMbarAt (I := I) (S.base.metric q.1.1.1) (b q) +
          (1 / (2 * (q.1.1.1 - origin)) : Real) •
            metricRicci (I := I) (M := M)
              (S.base.metric q.1.1.1) (b q)) hmTotal
        (fun q => HamiltonHarnackTwoForm.toTensor0S (I := I) q.1.2.2.1) huTotal
        (fun q => q.1.2.2.2) hwTotal
    refine hsum.congr ?_
    intro q
    have hxbase : b q ∈ (trivializationAt E (TangentSpace I) alpha).baseSet :=
      hbase q
    let basis := chartBasisFamily (I := I) alpha hxbase
    have hinverse : MetricInverseInBasis (I := I)
        (S.base.metric q.1.1.1) (b q) basis
        (fun i j => (chartInvGramMatrix (I := I)
          (S.base.metric q.1.1.1) alpha (b q)) i j) := by
      simpa only [basis] using chartInvGram_inverse
        (I := I) (S.base.metric q.1.1.1) alpha hxbase
    let clock : HarnackClock :=
      ⟨origin, q.1.1.1, horigin q.1.1.1 q.1.1.2⟩
    have hM :
        hamiltonMbarAt (I := I) (S.base.metric q.1.1.1) (b q) +
            (1 / (2 * (q.1.1.1 - origin)) : Real) •
              metricRicci (I := I) (M := M)
                (S.base.metric q.1.1.1) (b q) =
          hamiltonMAt (I := I) clock
            (S.base.metric q.1.1.1) (b q) := by
      simp [hamiltonMAt, clock, HarnackClock.elapsed]
    symm
    change hamiltonHarnackQuadraticAt (I := I) S clock
      (b q) q.1.2.2.1 q.1.2.2.2 = _
    dsimp only [clock]
    rw [hamiltonHarnackQuadraticAt, hamiltonQuadraticAt, curvatureBlock]
    rw [inner0S_eq_coord (I := I) (S.base.metric q.1.1.1)
      (b q) 4 basis _ hinverse]
    rw [inner0S_eq_coord (I := I) (S.base.metric q.1.1.1)
      (b q) 3 basis _ hinverse]
    rw [inner0S_eq_coord (I := I) (S.base.metric q.1.1.1)
      (b q) 2 basis _ hinverse]
    rw [← hM]
    have hUprod (B : Fin 4 → Fin (Module.finrank Real E)) :
        (HamiltonHarnackTwoForm.toTensor0S (I := I) q.1.2.2.1).product
            (HamiltonHarnackTwoForm.toTensor0S (I := I) q.1.2.2.1)
            (fun a => basis (B a)) =
          q.1.2.2.1 (fun a => basis (B (Fin.castAdd 2 a))) *
            q.1.2.2.1 (fun a => basis (B (Fin.natAdd 2 a))) := by
      rw [Tensor0SSpace.product_apply,
        HamiltonHarnackTwoForm.toTensor0S_apply,
        HamiltonHarnackTwoForm.toTensor0S_apply]
      rfl
    have hPprod (B : Fin 3 → Fin (Module.finrank Real E)) :
        (HamiltonHarnackTwoForm.toTensor0S (I := I) q.1.2.2.1).product
            q.1.2.2.2 (fun a => basis (B a)) =
          q.1.2.2.1 (fun a => basis (B (Fin.castAdd 1 a))) *
            q.1.2.2.2 (fun a => basis (B (Fin.natAdd 2 a))) := by
      rw [Tensor0SSpace.product_apply,
        HamiltonHarnackTwoForm.toTensor0S_apply]
      rfl
    have hWprod (B : Fin 2 → Fin (Module.finrank Real E)) :
        q.1.2.2.2.product q.1.2.2.2 (fun a => basis (B a)) =
          q.1.2.2.2 (fun a => basis (B (Fin.castAdd 1 a))) *
            q.1.2.2.2 (fun a => basis (B (Fin.natAdd 1 a))) := by
      rw [Tensor0SSpace.product_apply]
      rfl
    unfold hamiltonCoordinateQuadratic gInv Rcomp Pcomp Mcomp Ucomp Wcomp
    unfold coordInner0S tensor0SComponent
    simp_rw [hUprod, hPprod, hWprod]
    simp only [Tensor0SSpace.domDomCongr_apply,
      HamiltonHarnackTwoForm.toTensor0S_apply, basis, chartBasisFamily_apply]
  exact hlocal.continuousAt (hVopen.mem_nhds hq0V)

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackQuadratic_continuous [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (origin : Real) {K : Set Real}
    (hK : K ⊆ D.regular) (horigin : ∀ t ∈ K, origin < t)
    (phi : Real → M → Real) (psi : Real → Real)
    (hphi : Continuous (fun q : {t : Real // t ∈ K} × M =>
      phi q.1.1 q.2))
    (hpsi : Continuous (fun t : {t : Real // t ∈ K} => psi t.1)) :
    Continuous
      (fun q : {t : Real // t ∈ K} ×
          HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        hamiltonPerturbedHarnackQuadraticAt (I := I) S
          ⟨origin, q.1.1, horigin q.1.1 q.1.2⟩
          (phi q.1.1 q.2.proj) (psi q.1.1)
          q.2.proj q.2.2.1 q.2.2.2) := by
  let P := {t : Real // t ∈ K} ×
    HarnackCarrierTotal (E := E) (I := I) (M := M)
  have hbase : Continuous (fun q : P => q.2.proj) :=
    (FiberBundle.continuous_proj (HarnackCarrierModel (E := E))
      (HarnackCarrierFiber (E := E) (I := I) (M := M))).comp continuous_snd
  have hpull : Continuous (fun q : P => (q.1, q.2.proj)) :=
    continuous_fst.prodMk hbase
  have hQ : Continuous
      (fun q : P => hamiltonHarnackQuadraticAt (I := I) S
        ⟨origin, q.1.1, horigin q.1.1 q.1.2⟩
        q.2.proj q.2.2.1 q.2.2.2) :=
    hamiltonHarnackQuadratic_continuous (I := I) S hS origin hK horigin
  have hW : Continuous (fun q : P =>
      normSq0S (I := I) (S.base.metric q.1.1) q.2.proj 1 q.2.2.2) := by
    simpa only [SolutionOn.family_metric] using
      metricFamilyNormSq_sections_continuous
        (I := I) (G := S.family) hS.smoothMetric hK
        (fun q : P => q.1) continuous_fst
        (fun q : P => q.2.proj) hbase (fun q : P => q.2.2.2)
        (harnackCarrier_second_continuous.comp continuous_snd)
  have hU : Continuous (fun q : P =>
      normSq0S (I := I) (S.base.metric q.1.1) q.2.proj 2 q.2.2.1.toTensor0S) := by
    simpa only [SolutionOn.family_metric] using
      metricFamilyNormSq_sections_continuous
        (I := I) (G := S.family) hS.smoothMetric hK
        (fun q : P => q.1) continuous_fst
        (fun q : P => q.2.proj) hbase
        (fun q : P => q.2.2.1.toTensor0S)
        (harnackTwoFormToTensorTotal_continuous.comp
          (harnackCarrier_first_continuous.comp continuous_snd))
  have hphiP : Continuous (fun q : P => phi q.1.1 q.2.proj) :=
    hphi.comp hpull
  have hpsiP : Continuous (fun q : P => psi q.1.1) :=
    hpsi.comp continuous_fst
  have helapsed : Continuous (fun q : P => q.1.1 - origin) :=
    (continuous_subtype_val.comp continuous_fst).sub continuous_const
  have hne : ∀ q : P, q.1.1 - origin ≠ 0 := by
    intro q hzero
    have := horigin q.1.1 q.1.2
    linarith
  have hfrac : Continuous (fun q : P => phi q.1.1 q.2.proj / (q.1.1 - origin)) :=
    hphiP.div helapsed hne
  have htotal := (hQ.add (hfrac.mul hW)).add (hpsiP.mul hU)
  change Continuous (fun q : P =>
    hamiltonHarnackQuadraticAt (I := I) S
        ⟨origin, q.1.1, horigin q.1.1 q.1.2⟩
        q.2.proj q.2.2.1 q.2.2.2 +
      phi q.1.1 q.2.proj / (q.1.1 - origin) *
        normSq0S (I := I) (S.base.metric q.1.1) q.2.proj 1 q.2.2.2 +
      psi q.1.1 * normSq0S (I := I) (S.base.metric q.1.1)
        q.2.proj 2 q.2.2.1.toTensor0S)
  exact htotal.congr fun _ => rfl

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackRayleigh_continuousOn_level
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (origin : Real) {K : Set Real}
    (hK : K ⊆ D.regular) (horigin : ∀ t ∈ K, origin < t)
    (phi : Real → M → Real) (psi : Real → Real)
    (hphi : Continuous (fun q : {t : Real // t ∈ K} × M =>
      phi q.1.1 q.2))
    (hpsi : Continuous (fun t : {t : Real // t ∈ K} => psi t.1))
    (gRef : SmoothRiemannianMetric I M) (C : Set M) :
    ContinuousOn
      (fun q : {t : Real // t ∈ K} ×
          HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        hamiltonPerturbedHarnackRayleigh (E := E) (I := I) (M := M)
          S origin phi psi gRef q.1.1 q.2.proj q.2.2)
      {q | q.2.proj ∈ C ∧
        harnackCarrierNormSq (E := E) (I := I) (M := M) gRef q.2 = 1} := by
  refine (hamiltonPerturbedHarnackQuadratic_continuous
    (I := I) S hS origin hK horigin phi psi hphi hpsi).continuousOn.congr ?_
  intro q hq
  have hlevel :
      harnackCarrierNormSq (E := E) (I := I) (M := M) gRef q.2 = 1 := hq.2
  have hz : q.2.2 ≠ 0 := by
    intro hz
    have hzero : harnackCarrierNormSq (E := E) (I := I) (M := M) gRef q.2 = 0 := by
      have hsmul := harnackCarrierNormSq_smul
        (E := E) (I := I) (M := M) gRef q.2.proj 0 q.2.2
      rw [show q.2 = Bundle.TotalSpace.mk'
          (HarnackCarrierModel (E := E)) q.2.proj 0 by
        refine Bundle.TotalSpace.ext rfl ?_
        exact heq_of_eq hz]
      simpa using hsmul
    rw [hzero] at hlevel
    norm_num at hlevel
  classical
  simp only [hamiltonPerturbedHarnackRayleigh,
    dite_eq_left (horigin q.1.1 q.1.2)]
  rw [ite_eq_right hz, hlevel, div_one]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamiltonBarrierPhi_continuous
    {K : Set Real} (epsilon A origin : Real) (h : M -> Real)
    (hh : Continuous h) :
    Continuous (fun q : {t : Real // t ∈ K} × M =>
      hamiltonBarrierPhi epsilon A origin h q.1.1 q.2) := by
  have htime : Continuous (fun q : {t : Real // t ∈ K} × M =>
      q.1.1 - origin) :=
    (continuous_subtype_val.comp continuous_fst).sub continuous_const
  exact (continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul htime))).mul
      (hh.comp continuous_snd)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamiltonBarrierPsi_continuous
    {K : Set Real} (kappa epsilon B origin : Real) :
    Continuous (fun t : {t : Real // t ∈ K} =>
      hamiltonBarrierPsi kappa epsilon B origin t.1) := by
  have htime : Continuous (fun t : {t : Real // t ∈ K} =>
      t.1 - origin) := continuous_subtype_val.sub continuous_const
  exact continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul htime))

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackRayleigh_continuousOn_compact_level
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (origin : Real) {T : Set Real}
    (hTD : T ⊆ D.regular) (horigin : forall t, t ∈ T -> origin < t)
    (phi : Real -> M -> Real) (psi : Real -> Real)
    (hphi : Continuous (fun q : {t : Real // t ∈ T} × M =>
      phi q.1.1 q.2))
    (hpsi : Continuous (fun t : {t : Real // t ∈ T} => psi t.1))
    (gRef : SmoothRiemannianMetric I M) (C : Set M) :
    ContinuousOn
      (fun q : Real × HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        hamiltonPerturbedHarnackRayleigh (E := E) (I := I) (M := M)
          S origin phi psi gRef q.1 q.2.proj q.2.2)
      (T ×ˢ {z : HarnackCarrierTotal (E := E) (I := I) (M := M) |
        z.proj ∈ C ∧
          harnackCarrierNormSq (E := E) (I := I) (M := M) gRef z = 1}) := by
  let L : Set (HarnackCarrierTotal (E := E) (I := I) (M := M)) :=
    {z | z.proj ∈ C ∧
      harnackCarrierNormSq (E := E) (I := I) (M := M) gRef z = 1}
  rw [continuousOn_iff_continuous_domRestrict]
  let P := {q : Real × HarnackCarrierTotal (E := E) (I := I) (M := M) //
    q ∈ T ×ˢ L}
  let pull : P -> {t : Real // t ∈ T} ×
      HarnackCarrierTotal (E := E) (I := I) (M := M) :=
    fun q => (⟨q.1.1, q.2.1⟩, q.1.2)
  have hpull : Continuous pull := by
    exact (continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun q => q.2.1) |>.prodMk
        (continuous_snd.comp continuous_subtype_val)
  have hpullLevel : forall q : P,
      (pull q).2.proj ∈ C ∧
        harnackCarrierNormSq (E := E) (I := I) (M := M) gRef
          (pull q).2 = 1 := by
    intro q
    exact q.2.2
  have hcont := hamiltonPerturbedHarnackRayleigh_continuousOn_level
    (I := I) S hS origin hTD horigin phi psi hphi hpsi gRef C
  have hcomp := hcont.comp_continuous hpull hpullLevel
  change Continuous (fun q : P =>
    hamiltonPerturbedHarnackRayleigh (E := E) (I := I) (M := M)
      S origin phi psi gRef q.1.1 q.1.2.proj q.1.2.2)
  refine hcomp.congr ?_
  intro q
  rfl

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackQuadraticValue_continuousOn_compact_level
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (origin : Real) {T : Set Real}
    (hTD : T ⊆ D.regular) (horigin : forall t, t ∈ T -> origin < t)
    (phi : Real -> M -> Real) (psi : Real -> Real)
    (hphi : Continuous (fun q : {t : Real // t ∈ T} × M =>
      phi q.1.1 q.2))
    (hpsi : Continuous (fun t : {t : Real // t ∈ T} => psi t.1))
    (gRef : SmoothRiemannianMetric I M) (C : Set M) :
    ContinuousOn
      (fun q : Real × HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        hamiltonPerturbedHarnackQuadraticValue
          (E := E) (I := I) (M := M) S origin phi psi
            q.1 q.2.proj q.2.2)
      (T ×ˢ {z : HarnackCarrierTotal (E := E) (I := I) (M := M) |
        z.proj ∈ C ∧
          harnackCarrierNormSq (E := E) (I := I) (M := M) gRef z = 1}) := by
  have hcont := hamiltonPerturbedHarnackRayleigh_continuousOn_compact_level
    (I := I) S hS origin hTD horigin phi psi hphi hpsi gRef C
  refine hcont.congr ?_
  intro q hq
  have hlevel :
      harnackCarrierNormSq (E := E) (I := I) (M := M) gRef q.2 = 1 := hq.2.2
  have hz : q.2.2 ≠ 0 := by
    intro hz
    have hzero : harnackCarrierNormSq
        (E := E) (I := I) (M := M) gRef q.2 = 0 := by
      have hsmul := harnackCarrierNormSq_smul
        (E := E) (I := I) (M := M) gRef q.2.proj 0 q.2.2
      rw [show q.2 = Bundle.TotalSpace.mk'
          (HarnackCarrierModel (E := E)) q.2.proj 0 by
        refine Bundle.TotalSpace.ext rfl ?_
        exact heq_of_eq hz]
      simpa using hsmul
    rw [hzero] at hlevel
    norm_num at hlevel
  change hamiltonPerturbedHarnackQuadraticValue
      (E := E) (I := I) (M := M) S origin phi psi q.1 q.2.proj q.2.2 =
    hamiltonPerturbedHarnackRayleigh
      (E := E) (I := I) (M := M) S origin phi psi gRef q.1 q.2.proj q.2.2
  rw [hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
    S origin phi psi q.1 (horigin q.1 hq.1) q.2.proj q.2.2 hz]
  classical
  simp only [hamiltonPerturbedHarnackRayleigh,
    dite_eq_left (horigin q.1 hq.1), ite_eq_right hz, hlevel, div_one]

private theorem exists_hamiltonPerturbedHarnackQuadraticAt_pos_on_connected_slab
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    [T2Space (TangentBundle I M)] [ConnectedSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {alphaMinus origin stop C : Real}
    (hbuffer : alphaMinus < origin)
    (horiginStop : origin < stop)
    (hslab : Set.Icc alphaMinus stop ⊆ D.carrier)
    (hreg : Set.Ioc alphaMinus stop ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete
      (I := I) (S.base.metric alphaMinus))
    (hC : 0 ≤ C)
    (hcurv : ∀ t ∈ Set.Icc alphaMinus stop, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ Set.Icc origin stop, ∀ x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∃ h : M → Real, ∃ barrierA barrierB kappa epsilon0 : Real,
      0 < epsilon0 ∧ ∀ epsilon ∈ Set.Ioc (0 : Real) epsilon0,
          ∀ t, ∀ ht : t ∈ Set.Ioc origin stop, ∀ x : M,
            ∀ U : HamiltonHarnackTwoForm (TangentSpace I x),
            ∀ W : Tensor0SSpace 1 I x, (U, W) ≠ 0 →
              0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S
                ⟨origin, t, ht.1⟩
                (hamiltonBarrierPhi epsilon barrierA origin h t x)
                (hamiltonBarrierPsi kappa epsilon barrierB origin t) x U W := by
  obtain ⟨reactionK, reactionB, reactionC, hreactionK, _hreactionB,
      hreactionC, hReactionB, hReactionCphi, hReactionCpsiW,
      hReactionCpsiU, hderiv⟩ :=
    exists_hamiltonPerturbedBlock_slab_control
      (I := I) S hS hbuffer horiginStop.le hslab hreg hcomplete hC hcurv
  have hsec : ∀ x : M, metricRm04At (I := I) (S.base.metric origin) x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M) := by
    intro x
    exact algebraicCurvatureOperatorNonnegativeCone_le_sectionalNonnegativeCone
      (hR origin ⟨le_rfl, horiginStop.le⟩ x)
  obtain ⟨h, hcont, hproper, hh, Ch, hCh, hsupport⟩ :=
    exists_proper_exhaustion_with_gradient_laplacian_bound_on_slab
      (I := I) S hS hbuffer horiginStop hslab hreg hcomplete hC hcurv hsec
  obtain ⟨barrierA, barrierB, kappa, hkappa, hCA, hCB, hsmall⟩ :=
    exists_hamilton_barrier_parameters
      (S := stop - origin) hreactionC (zero_le_one.trans hCh)
  have hbarrierA : 0 ≤ barrierA := by linarith
  have hbarrierB : 0 ≤ barrierB := by linarith
  let epsilon0 :=
    (kappa * Real.exp (barrierB * (stop - origin)))⁻¹
  have hepsilon0 : 0 < epsilon0 := by
    dsimp only [epsilon0]
    positivity
  refine ⟨h, barrierA, barrierB, kappa, epsilon0, hepsilon0, ?_⟩
  intro epsilon hepsilon
  have hpsi1 : ∀ t ∈ Set.Ioc origin stop,
      hamiltonBarrierPsi kappa epsilon barrierB origin t ≤ 1 := by
    intro t ht
    have hexp : Real.exp (barrierB * (t - origin)) ≤
        Real.exp (barrierB * (stop - origin)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 origin) hbarrierB
    have hfactor : 0 ≤ kappa * epsilon :=
      (mul_pos hkappa hepsilon.1).le
    calc
      hamiltonBarrierPsi kappa epsilon barrierB origin t =
          kappa * epsilon * Real.exp (barrierB * (t - origin)) := rfl
      _ ≤ kappa * epsilon * Real.exp (barrierB * (stop - origin)) :=
        mul_le_mul_of_nonneg_left hexp hfactor
      _ ≤ kappa * epsilon0 * Real.exp (barrierB * (stop - origin)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hepsilon.2 hkappa.le)
          (Real.exp_nonneg _)
      _ = 1 := by
        dsimp only [epsilon0]
        field_simp
  obtain ⟨eta, K, heta, hetaStop, hK, hearly, htail⟩ :=
    exists_hamiltonPerturbedHarnackQuadratic_barrier_localization
      (I := I) S hS hbuffer horiginStop hslab hreg hcomplete hC hcurv hR
      hbarrierA hbarrierB hkappa hepsilon.1 h hproper hh
  let phi : Real → M → Real :=
    hamiltonBarrierPhi epsilon barrierA origin h
  let psi : Real → Real :=
    hamiltonBarrierPsi kappa epsilon barrierB origin
  let gRef : SmoothRiemannianMetric I M := S.base.metric origin
  let L : Set (HarnackCarrierTotal (E := E) (I := I) (M := M)) :=
    {z | z.proj ∈ K ∧
      harnackCarrierNormSq (E := E) (I := I) (M := M) gRef z = 1}
  have hrepresentatives :=
    hamiltonPerturbedHarnackQuadraticValue_compact_representatives
      (E := E) (I := I) (M := M) S origin stop eta phi psi gRef K
      heta hK (by simpa only [phi, psi] using hearly)
        (by simpa only [phi, psi] using htail)
  have hL : IsCompact L := by
    simpa only [L] using hrepresentatives.1
  have hearlyValue : ∀ t, t ∈ Set.Ioc origin (origin + eta) →
      ∀ x : M, ∀ z : HarnackCarrierFiber (E := E) (I := I) (M := M) x,
        0 < hamiltonPerturbedHarnackQuadraticValue
          (E := E) (I := I) (M := M) S origin phi psi t x z := by
    simpa only [L] using hrepresentatives.2.1
  have hrepresent : ∀ t, t ∈ Set.Icc (origin + eta) stop →
      ∀ z : HarnackCarrierTotal (E := E) (I := I) (M := M),
        hamiltonPerturbedHarnackQuadraticValue
            (E := E) (I := I) (M := M) S origin phi psi
              t z.proj z.2 ≤ 0 →
          ∃ w, w ∈ L ∧
            hamiltonPerturbedHarnackQuadraticValue
                (E := E) (I := I) (M := M) S origin phi psi
                  t w.proj w.2 ≤ 0 ∧
              (hamiltonPerturbedHarnackQuadraticValue
                    (E := E) (I := I) (M := M) S origin phi psi
                      t z.proj z.2 < 0 →
                hamiltonPerturbedHarnackQuadraticValue
                    (E := E) (I := I) (M := M) S origin phi psi
                      t w.proj w.2 < 0) := by
    simpa only [L] using hrepresentatives.2.2
  have htimeReg : Set.Icc (origin + eta) stop ⊆ D.regular := by
    intro t ht
    apply hreg
    constructor
    · exact hbuffer.trans
        ((lt_add_of_pos_right origin heta).trans_le ht.1)
    · exact ht.2
  have hregOrigin : Set.Ioc origin stop ⊆ D.regular := by
    intro t ht
    exact hreg ⟨hbuffer.trans ht.1, ht.2⟩
  have horiginTime : ∀ t ∈ Set.Icc (origin + eta) stop, origin < t := by
    intro t ht
    exact (lt_add_of_pos_right origin heta).trans_le ht.1
  have hphiContinuous : Continuous
      (fun q : {t : Real // t ∈ Set.Icc (origin + eta) stop} × M =>
        phi q.1.1 q.2) := by
    simpa only [phi] using hamiltonBarrierPhi_continuous
      epsilon barrierA origin h hcont
  have hpsiContinuous : Continuous
      (fun t : {t : Real // t ∈ Set.Icc (origin + eta) stop} => psi t.1) := by
    simpa only [psi] using hamiltonBarrierPsi_continuous
      kappa epsilon barrierB origin
  have hcontinuous : ContinuousOn
      (fun q : Real × HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        hamiltonPerturbedHarnackQuadraticValue
          (E := E) (I := I) (M := M) S origin phi psi
            q.1 q.2.proj q.2.2)
      (Set.Icc (origin + eta) stop ×ˢ L) := by
    simpa only [L] using
      hamiltonPerturbedHarnackQuadraticValue_continuousOn_compact_level
        (E := E) (I := I) (M := M) S hS origin htimeReg horiginTime
          phi psi hphiContinuous hpsiContinuous gRef K
  have hmetricCompatible : ∀ t,
      IsMetricCompatible (I := I)
        (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t) := by
    intro t
    simpa only [LeviCivita] using
      (leviCivitaConnectionOfMetric_isMetricCompatible
        (I := I) (S.base.metric t))
  have hstrictSupport : ∀ t, t ∈ Set.Ioc (origin + eta) stop →
      (∀ x z, 0 ≤ hamiltonPerturbedHarnackQuadraticValue
        (E := E) (I := I) (M := M) S origin phi psi t x z) →
      ∀ x z, hamiltonPerturbedHarnackQuadraticValue
          (E := E) (I := I) (M := M) S origin phi psi t x z = 0 →
        ∃ (extension : Real → ∀ y,
            HarnackCarrierFiber (E := E) (I := I) (M := M) y)
          (f : Real → M → Real) (timeDeriv : Real),
          extension t x = z ∧
          f t x = hamiltonPerturbedHarnackQuadraticValue
            (E := E) (I := I) (M := M) S origin phi psi
              t x (extension t x) ∧
          (∀ᶠ p in nhdsWithin (t, x)
              (Set.Ioc origin stop ×ˢ Set.univ),
            hamiltonPerturbedHarnackQuadraticValue
              (E := E) (I := I) (M := M) S origin phi psi
                p.1 p.2 (extension p.1 p.2) ≤ f p.1 p.2) ∧
          HasDerivWithinAt (fun s : Real => f s x) timeDeriv
            (Set.Ioc origin stop) t ∧
          MDifferentiableAt I 𝓘(Real, Real) (f t) x ∧
          (∀ᶠ y in nhds x,
            MDifferentiableAt I 𝓘(Real, Real) (f t) y) ∧
          MDiffAt (T% fun y : M =>
            gradientFun (I := I) (S.base.metric t) (f t) y) x ∧
          0 < timeDeriv - laplacian (I := I)
            (LeviCivita (I := I) (S.base.metric t))
              (S.base.metric t) (f t) x := by
    intro t ht hnonnegative x z hnull
    have htorigin : origin < t :=
      (lt_add_of_pos_right origin heta).trans ht.1
    have htOrigin : t ∈ Set.Ioc origin stop := ⟨htorigin, ht.2⟩
    have htClosed : t ∈ Set.Icc origin stop := ⟨htorigin.le, ht.2⟩
    have helapsed : t - origin ≤ stop - origin :=
      sub_le_sub_right ht.2 origin
    obtain ⟨U, hU, hxU, hbar, hbarSmooth, hbarEq, hbarUpper,
        _hbarGrad, hbarLap⟩ := hsupport t htClosed x
    apply exists_hamiltonPerturbedHarnackQuadraticValue_strict_support
      (I := I) (reactionK := reactionK) (S0 := stop - origin)
      (reactionB := reactionB) (reactionC := reactionC)
      (Ch := Ch) (barrierA := barrierA) (barrierB := barrierB)
      (kappa := kappa) (epsilon := epsilon)
      S hS htOrigin hregOrigin (sub_nonneg.mpr horiginStop.le) helapsed
      (fun k hk y => hderiv k hk t htClosed y)
      hReactionB hReactionCphi hReactionCpsiW hReactionCpsiU hCA hCB
      hkappa hepsilon.1 hsmall (hpsi1 t htOrigin)
      h hh x hU hxU hbar hbarSmooth hbarEq hbarUpper hbarLap
      (by simpa only [phi, psi] using hnonnegative) z
      (by simpa only [phi, psi] using hnull)
  have hpositive :=
    DifferentialGeometry.Analysis.Parabolic.strict_rank_one_support_of_compact_representatives
      (I := I)
      (fun t => LeviCivita (I := I) (S.base.metric t))
      (fun t => S.base.metric t)
      (fun t x z => hamiltonPerturbedHarnackQuadraticValue
        (E := E) (I := I) (M := M) S origin phi psi t x z)
      origin stop eta L heta hL hcontinuous hearlyValue hrepresent
      hmetricCompatible hstrictSupport
  intro t ht x U W hne
  have hvalue := hpositive t ht x (U, W)
  rw [hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
    S origin phi psi t ht.1 x (U, W) hne] at hvalue
  simpa only [phi, psi] using hvalue

private theorem hamiltonHarnackQuadraticAt_nonneg_on_connected_slab
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    [T2Space (TangentBundle I M)] [ConnectedSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {alphaMinus origin stop C : Real}
    (hbuffer : alphaMinus < origin)
    (horiginStop : origin < stop)
    (hslab : Set.Icc alphaMinus stop ⊆ D.carrier)
    (hreg : Set.Ioc alphaMinus stop ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete
      (I := I) (S.base.metric alphaMinus))
    (hC : 0 ≤ C)
    (hcurv : ∀ t ∈ Set.Icc alphaMinus stop, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ Set.Icc origin stop, ∀ x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∀ t, ∀ ht : t ∈ Set.Ioc origin stop, ∀ x : M,
      ∀ U : HamiltonHarnackTwoForm (TangentSpace I x),
      ∀ W : Tensor0SSpace 1 I x,
        0 ≤ hamiltonHarnackQuadraticAt (I := I) S
          ⟨origin, t, ht.1⟩ x U W := by
  obtain ⟨h, barrierA, barrierB, kappa, epsilon0, hepsilon0, hpositive⟩ :=
    exists_hamiltonPerturbedHarnackQuadraticAt_pos_on_connected_slab
      (I := I) S hS hbuffer horiginStop hslab hreg hcomplete hC hcurv hR
  intro t ht x U W
  by_cases hne : (U, W) = 0
  · have hU : U = 0 := congrArg Prod.fst hne
    have hW : W = 0 := congrArg Prod.snd hne
    rw [hU, hW]
    have hscale := hamiltonHarnackQuadraticAt_smul
      (I := I) S ⟨origin, t, ht.1⟩ x 0 U W
    have hzero : hamiltonHarnackQuadraticAt
        (I := I) S ⟨origin, t, ht.1⟩ x 0 0 = 0 := by
      simpa using hscale
    exact hzero.ge
  let q0 := hamiltonHarnackQuadraticAt
    (I := I) S ⟨origin, t, ht.1⟩ x U W
  let coefficient :=
    Real.exp (barrierA * (t - origin)) * h x / (t - origin) *
        normSq0S (I := I) (S.base.metric t) x 1 W +
      kappa * Real.exp (barrierB * (t - origin)) *
        normSq0S (I := I) (S.base.metric t) x 2 U.toTensor0S
  let epsilon : Nat → Real := fun n => epsilon0 * (1 / (n + 1 : Real))
  have hepsilon : Filter.Tendsto epsilon Filter.atTop (nhds 0) := by
    simpa only [epsilon, mul_zero] using
      (tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real)))
  have hlimit : Filter.Tendsto
      (fun n => hamiltonPerturbedHarnackQuadraticAt (I := I) S
        ⟨origin, t, ht.1⟩
        (hamiltonBarrierPhi (epsilon n) barrierA origin h t x)
        (hamiltonBarrierPsi kappa (epsilon n) barrierB origin t) x U W)
      Filter.atTop (nhds q0) := by
    have hraw : Filter.Tendsto
        (fun n => q0 + epsilon n * coefficient) Filter.atTop (nhds q0) := by
      simpa using
        ((tendsto_const_nhds (x := q0)).add (hepsilon.mul_const coefficient))
    refine hraw.congr' (Filter.Eventually.of_forall fun n => ?_)
    simp only [hamiltonPerturbedHarnackQuadraticAt, hamiltonBarrierPhi,
      hamiltonBarrierPsi, HarnackClock.elapsed, q0, coefficient]
    ring
  have hnonnegative : ∀ n : Nat, 0 ≤
      hamiltonPerturbedHarnackQuadraticAt (I := I) S
        ⟨origin, t, ht.1⟩
        (hamiltonBarrierPhi (epsilon n) barrierA origin h t x)
        (hamiltonBarrierPsi kappa (epsilon n) barrierB origin t) x U W := by
    intro n
    have hepsilonPos : 0 < epsilon n := by
      dsimp only [epsilon]
      positivity
    have hepsilonLe : epsilon n ≤ epsilon0 := by
      dsimp only [epsilon]
      have hfrac : (1 / (n + 1 : Real)) ≤ 1 := by
        apply (div_le_one (by positivity : 0 < (n + 1 : Real))).2
        norm_num
      exact mul_le_of_le_one_right hepsilon0.le hfrac
    exact (hpositive (epsilon n) ⟨hepsilonPos, hepsilonLe⟩
      t ht x U W hne).le
  exact ge_of_tendsto hlimit (Filter.Eventually.of_forall hnonnegative)

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] in
private theorem restrictOpenTangentEquiv_apply
    (O : TopologicalSpace.Opens M) (x : O) (V : TangentSpace I x) :
    restrictOpenTangentEquiv (I := I) O x V = V := by
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)).injective
  change tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)
      ((tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)).symm
        (tangentSpaceModelContinuousLinearEquiv (I := I) x V)) =
    tangentSpaceModelContinuousLinearEquiv (I := I) (x : M) V
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (tangentSpaceModelContinuousLinearEquiv_apply (I := I) x V).trans
    (tangentSpaceModelContinuousLinearEquiv_apply (I := I) (x : M) V).symm

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] in
private theorem restrictOpenTangentEquiv_symm_apply
    (O : TopologicalSpace.Opens M) (x : O) (V : TangentSpace I (x : M)) :
    (restrictOpenTangentEquiv (I := I) O x).symm V = V := by
  exact (restrictOpenTangentEquiv_apply (I := I) O x
    ((restrictOpenTangentEquiv (I := I) O x).symm V)).symm.trans
      ((restrictOpenTangentEquiv (I := I) O x).apply_symm_apply V)

omit [SigmaCompactSpace M] in
private theorem hamiltonPAt_restrictOpen
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (O : TopologicalSpace.Opens M)
    [T2Space O] [BoundarylessManifold I O]
    [IsManifold I 1 O] [IsManifold I 2 O]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) O]
    (x : O) (A B C : TangentSpace I (x : M)) :
    hamiltonPAt (I := I) (g.restrictOpen (I := I) O) x
        ![(restrictOpenTangentEquiv (I := I) O x).symm A,
          (restrictOpenTangentEquiv (I := I) O x).symm B,
          (restrictOpenTangentEquiv (I := I) O x).symm C] =
      hamiltonPAt (I := I) g (x : M) ![A, B, C] := by
  let eM := restrictOpenTangentEquiv (I := I) O x
  change hamiltonPAt (I := I) (g.restrictOpen (I := I) O) x
      ![eM.symm A, eM.symm B, eM.symm C] =
    hamiltonPAt (I := I) g (x : M) ![A, B, C]
  have hABC := DifferentialGeometry.CheegerGromovCompactness.ricCovTower_restrictOpen
    (I := I) g O 1 x ![eM.symm A, eM.symm B, eM.symm C]
  have hBAC := DifferentialGeometry.CheegerGromovCompactness.ricCovTower_restrictOpen
    (I := I) g O 1 x ![eM.symm B, eM.symm A, eM.symm C]
  have hABC' : DifferentialGeometry.CheegerGromovCompactness.ricCovTower
        (I := I) (g.restrictOpen (I := I) O)
        (g.restrictOpen (I := I) O) 1 x
          ![eM.symm A, eM.symm B, eM.symm C] =
      DifferentialGeometry.CheegerGromovCompactness.ricCovTower
        (I := I) g g 1 (x : M) ![A, B, C] := by
    calc
      _ = DifferentialGeometry.CheegerGromovCompactness.ricCovTower
          (I := I) g g 1 (x : M)
            ![eM.symm A, eM.symm B, eM.symm C] := hABC
      _ = _ := by congr 1
  have hBAC' : DifferentialGeometry.CheegerGromovCompactness.ricCovTower
        (I := I) (g.restrictOpen (I := I) O)
        (g.restrictOpen (I := I) O) 1 x
          ![eM.symm B, eM.symm A, eM.symm C] =
      DifferentialGeometry.CheegerGromovCompactness.ricCovTower
        (I := I) g g 1 (x : M) ![B, A, C] := by
    calc
      _ = DifferentialGeometry.CheegerGromovCompactness.ricCovTower
          (I := I) g g 1 (x : M)
            ![eM.symm B, eM.symm A, eM.symm C] := hBAC
      _ = _ := by congr 1
  have hswapO :
      (fun i => ![eM.symm A, eM.symm B, eM.symm C]
        ((Equiv.swap (0 : Fin 3) 1) i)) =
        ![eM.symm B, eM.symm A, eM.symm C] := by
    funext i
    fin_cases i <;> rfl
  have hswapM :
      (fun i => ![A, B, C] ((Equiv.swap (0 : Fin 3) 1) i)) =
        ![B, A, C] := by
    funext i
    fin_cases i <;> rfl
  unfold hamiltonPAt hamiltonP
  simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.domDomCongr_apply]
  rw [hswapO, hswapM]
  simpa [DifferentialGeometry.CheegerGromovCompactness.ricCovTower,
    DifferentialGeometry.CheegerGromovCompactness.iterCov, metricNablaRic,
    metricRicci, metricCov, DifferentialGeometry.CheegerGromovCompactness.covStep] using
    congrArg₂ (fun p q : Real => p - q) hABC' hBAC'

omit [SigmaCompactSpace M] in
private theorem metricNabla2Ric_restrictOpen
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (O : TopologicalSpace.Opens M)
    [T2Space O] [BoundarylessManifold I O]
    [IsManifold I 1 O] [IsManifold I 2 O]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) O]
    (x : O) (A B C D : TangentSpace I (x : M)) :
    metricNabla2Ric (I := I) (M := O) (g.restrictOpen (I := I) O) x
        ![(restrictOpenTangentEquiv (I := I) O x).symm A,
          (restrictOpenTangentEquiv (I := I) O x).symm B,
          (restrictOpenTangentEquiv (I := I) O x).symm C,
          (restrictOpenTangentEquiv (I := I) O x).symm D] =
      metricNabla2Ric (I := I) (M := M) g (x : M) ![A, B, C, D] := by
  let eM := restrictOpenTangentEquiv (I := I) O x
  have h := DifferentialGeometry.CheegerGromovCompactness.ricCovTower_restrictOpen
    (I := I) g O 2 x ![eM.symm A, eM.symm B, eM.symm C, eM.symm D]
  have hleft : metricNabla2Ric (I := I) (M := O)
      (g.restrictOpen (I := I) O) x
        ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] =
      DifferentialGeometry.CheegerGromovCompactness.ricCovTower
        (I := I) (g.restrictOpen (I := I) O)
          (g.restrictOpen (I := I) O) 2 x
            ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] := by rfl
  have hright : metricNabla2Ric (I := I) (M := M) g (x : M)
        ![A, B, C, D] =
      DifferentialGeometry.CheegerGromovCompactness.ricCovTower
        (I := I) g g 2 (x : M) ![A, B, C, D] := by rfl
  rw [hleft, hright]
  calc
    _ = DifferentialGeometry.CheegerGromovCompactness.ricCovTower
        (I := I) g g 2 (x : M)
          ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] := h
    _ = _ := by congr 1

omit [SigmaCompactSpace M] in
private theorem metricRm04_restrictOpen
    (g : SmoothRiemannianMetric I M) (O : TopologicalSpace.Opens M)
    [T2Space O] [IsManifold I 1 O]
    (x : O) (A B C D : TangentSpace I (x : M)) :
    metricRm04 (I := I) (M := O) (g.restrictOpen (I := I) O) x
        ![(restrictOpenTangentEquiv (I := I) O x).symm A,
          (restrictOpenTangentEquiv (I := I) O x).symm B,
          (restrictOpenTangentEquiv (I := I) O x).symm C,
          (restrictOpenTangentEquiv (I := I) O x).symm D] =
      metricRm04 (I := I) (M := M) g (x : M) ![A, B, C, D] := by
  let eM := restrictOpenTangentEquiv (I := I) O x
  have hrestrict : metricRm04 (I := I) (M := O)
        (g.restrictOpen (I := I) O) x
          ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] =
      metricRm04 (I := I) (M := M) g (x : M)
        ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] := by
    have hraw := DifferentialGeometry.CheegerGromovCompactness.metricRm04_restrictOpen_eval
      (I := I) g O x ![eM.symm A, eM.symm B, eM.symm C, eM.symm D]
    simp only [mfderiv_subtype_val_apply (I := I) O x] at hraw
    exact hraw.trans (congrArg (metricRm04 (I := I) (M := M) g (x : M))
      (by funext i; rfl))
  calc
    _ = metricRm04 (I := I) (M := M) g (x : M)
        ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] := hrestrict
    _ = _ := by
      apply congrArg (metricRm04 (I := I) (M := M) g (x : M))
      funext i
      fin_cases i <;>
        apply restrictOpenTangentEquiv_symm_apply

omit [SigmaCompactSpace M] in
private theorem metricRicci_restrictOpen
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (O : TopologicalSpace.Opens M)
    [T2Space O] [BoundarylessManifold I O]
    [IsManifold I 1 O]
    (x : O) (A B : TangentSpace I (x : M)) :
    metricRicci (I := I) (M := O) (g.restrictOpen (I := I) O) x
        ![(restrictOpenTangentEquiv (I := I) O x).symm A,
          (restrictOpenTangentEquiv (I := I) O x).symm B] =
      metricRicci (I := I) (M := M) g (x : M) ![A, B] := by
  let eM := restrictOpenTangentEquiv (I := I) O x
  have hrestrict : metricRicci (I := I) (M := O)
        (g.restrictOpen (I := I) O) x ![eM.symm A, eM.symm B] =
      metricRicci (I := I) (M := M) g (x : M)
        ![eM.symm A, eM.symm B] := by
    have hraw := DifferentialGeometry.CheegerGromovCompactness.metricRicci_restrictOpen_eval
      (I := I) g O x ![eM.symm A, eM.symm B]
    simp only [mfderiv_subtype_val_apply (I := I) O x] at hraw
    exact hraw.trans (congrArg (metricRicci (I := I) (M := M) g (x : M))
      (by funext i; rfl))
  calc
    _ = metricRicci (I := I) (M := M) g (x : M)
        ![eM.symm A, eM.symm B] := hrestrict
    _ = _ := by
      apply congrArg (metricRicci (I := I) (M := M) g (x : M))
      funext i
      fin_cases i <;>
        apply restrictOpenTangentEquiv_symm_apply

omit [SigmaCompactSpace M] in
private theorem hamiltonHarnackQuadraticAt_restrictOpen
    [BoundarylessManifold I M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (O : TopologicalSpace.Opens M)
    [SigmaCompactSpace O] [T2Space O] [BoundarylessManifold I O]
    [IsManifold I 1 O] [IsManifold I 2 O]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) O]
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : O)
    (U : HamiltonHarnackTwoForm (TangentSpace I (x : M)))
    (W : Tensor0SSpace 1 I (x : M)) :
    let eM := restrictOpenTangentEquiv (I := I) O x
    let UO : HamiltonHarnackTwoForm (TangentSpace I x) :=
      U.compContinuousLinearMap eM.toContinuousLinearMap
    let WO : Tensor0SSpace 1 I x :=
      W.compContinuousLinearMap (fun _ => eM.toContinuousLinearMap)
    hamiltonHarnackQuadraticAt (I := I)
        (DifferentialGeometry.CheegerGromovCompactness.solutionOnRestrictOpen
          (I := I) S O) clock x UO WO =
      hamiltonHarnackQuadraticAt (I := I) S clock (x : M) U W := by
  dsimp only
  let eM := restrictOpenTangentEquiv (I := I) O x
  let UO : HamiltonHarnackTwoForm (TangentSpace I x) :=
    U.compContinuousLinearMap eM.toContinuousLinearMap
  let WO : Tensor0SSpace 1 I x :=
    W.compContinuousLinearMap (fun _ => eM.toContinuousLinearMap)
  let SO := DifferentialGeometry.CheegerGromovCompactness.solutionOnRestrictOpen
    (I := I) S O
  have hSO : IsSolutionOn (I := I) SO :=
    DifferentialGeometry.CheegerGromovCompactness.isSolutionOn_restrictOpen
      (I := I) S hS O
  obtain ⟨basisM, horthM⟩ := exists_orthonormal_basis
    (I := I) (M := M) (S.base.metric clock.time) (x : M)
  let basisO := basisM.map eM.symm.toLinearEquiv
  have hbasisO (a) : basisO a = eM.symm (basisM a) := by
    rfl
  have horthO : ∀ i j,
      (SO.base.metric clock.time).inner x (basisO i) (basisO j) =
        if i = j then (1 : Real) else 0 := by
    intro i j
    change (S.base.metric clock.time).inner (x : M)
      (eM.symm (basisM i)) (eM.symm (basisM j)) = _
    rw [restrictOpenTangentEquiv_symm_apply,
      restrictOpenTangentEquiv_symm_apply]
    exact horthM i j
  have hinvM : MetricInverseInBasis (I := I) (M := M)
      (S.base.metric clock.time) (x : M) basisM
        (identityInvMetric
          (Idx := Fin (Module.finrank Real (TangentSpace I (x : M))))) :=
    metricInverseInBasis_of_orthonormal (I := I) (M := M)
      (S.base.metric clock.time) basisM horthM
  have hinvO : MetricInverseInBasis (I := I) (M := O)
      (SO.base.metric clock.time) x basisO
        (identityInvMetric
          (Idx := Fin (Module.finrank Real (TangentSpace I (x : M))))) :=
    metricInverseInBasis_of_orthonormal (I := I) (M := O)
      (SO.base.metric clock.time) basisO horthO
  have hquadraticO := hamiltonHarnackQuadraticAt_eq_hamiltonBlockQuadratic
    (I := I) SO clock x UO WO basisO hinvO
  have hquadraticM := hamiltonHarnackQuadraticAt_eq_hamiltonBlockQuadratic
    (I := I) S clock (x : M) U W basisM hinvM
  have hK (a b c d : Fin (Module.finrank Real (TangentSpace I (x : M)))) :
      tensor04StandardAt (I := I) (M := O) (SO.base.rm04 clock.time x)
          (basisO a) (basisO b) (basisO d) (basisO c) =
        tensor04StandardAt (I := I) (M := M) (S.base.rm04 clock.time (x : M))
          (basisM a) (basisM b) (basisM d) (basisM c) := by
    change metricRm04 (I := I) (M := O)
        ((S.base.metric clock.time).restrictOpen (I := I) O) x
          (vec4 (basisO a) (basisO b) (basisO d) (basisO c)) =
      metricRm04 (I := I) (M := M) (S.base.metric clock.time) (x : M)
        (vec4 (basisM a) (basisM b) (basisM d) (basisM c))
    have hvecO : vec4 (basisO a) (basisO b) (basisO d) (basisO c) =
        ![basisO a, basisO b, basisO d, basisO c] := by
      funext i
      fin_cases i <;> rfl
    have hvecM : vec4 (basisM a) (basisM b) (basisM d) (basisM c) =
        ![basisM a, basisM b, basisM d, basisM c] := by
      funext i
      fin_cases i <;> rfl
    rw [hvecO, hvecM]
    simpa only [hbasisO] using metricRm04_restrictOpen
      (I := I) (S.base.metric clock.time) O x
        (basisM a) (basisM b) (basisM d) (basisM c)
  have hP (a b c : Fin (Module.finrank Real (TangentSpace I (x : M)))) :
      hamiltonPAt (I := I) (SO.base.metric clock.time) x
          ![basisO a, basisO b, basisO c] =
        hamiltonPAt (I := I) (S.base.metric clock.time) (x : M)
          ![basisM a, basisM b, basisM c] := by
    change hamiltonPAt (I := I)
        ((S.base.metric clock.time).restrictOpen (I := I) O) x
          ![basisO a, basisO b, basisO c] =
      hamiltonPAt (I := I) (S.base.metric clock.time) (x : M)
        ![basisM a, basisM b, basisM c]
    simpa only [hbasisO] using hamiltonPAt_restrictOpen
      (I := I) (S.base.metric clock.time) O x
        (basisM a) (basisM b) (basisM c)
  have hM (a b : Fin (Module.finrank Real (TangentSpace I (x : M)))) :
      hamiltonMAt (I := I) clock (SO.base.metric clock.time) x
          ![basisO a, basisO b] =
        hamiltonMAt (I := I) clock (S.base.metric clock.time) (x : M)
          ![basisM a, basisM b] := by
    have hvecO : vec2 (basisO a) (basisO b) = ![basisO a, basisO b] := by
      funext i
      fin_cases i <;> rfl
    have hvecM : vec2 (basisM a) (basisM b) = ![basisM a, basisM b] := by
      funext i
      fin_cases i <;> rfl
    change hamiltonMAt (I := I) clock (SO.family.metric clock.time) x
        ![basisO a, basisO b] =
      hamiltonMAt (I := I) clock (S.family.metric clock.time) (x : M)
        ![basisM a, basisM b]
    rw [← hvecO, ← hvecM,
      hamiltonMAt_apply_basis (I := I) SO hSO clock ht x basisO
        (identityInvMetric
          (Idx := Fin (Module.finrank Real (TangentSpace I (x : M))))) hinvO a b,
      hamiltonMAt_apply_basis (I := I) S hS clock ht (x : M) basisM
        (identityInvMetric
          (Idx := Fin (Module.finrank Real (TangentSpace I (x : M))))) hinvM a b]
    simp only [hbasisO]
    simp only [SolutionOn.family_metric]
    dsimp only [SO, DifferentialGeometry.CheegerGromovCompactness.solutionOnRestrictOpen]
    have hvec2 (A B : TangentSpace I x) : vec2 A B = ![A, B] := by
      funext i
      fin_cases i <;> rfl
    have hvec4 (A B C D : TangentSpace I x) :
        vec4 A B C D = ![A, B, C, D] := by
      funext i
      fin_cases i <;> rfl
    have hvec2M (A B : TangentSpace I (x : M)) : vec2 A B = ![A, B] := by
      funext i
      fin_cases i <;> rfl
    have hvec4M (A B C D : TangentSpace I (x : M)) :
        vec4 A B C D = ![A, B, C, D] := by
      funext i
      fin_cases i <;> rfl
    simp_rw [hvec2, hvec4, hvec2M, hvec4M]
    have hnabla2 (A B C D : TangentSpace I (x : M)) :
        metricNabla2Ric (I := I) (M := O)
            ((S.base.metric clock.time).restrictOpen (I := I) O) x
              ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] =
          metricNabla2Ric (I := I) (M := M) (S.base.metric clock.time)
            (x : M) ![A, B, C, D] := by
      simpa only [eM] using metricNabla2Ric_restrictOpen
        (I := I) (S.base.metric clock.time) O x A B C D
    have hRm (A B C D : TangentSpace I (x : M)) :
        metricRm04 (I := I) (M := O)
            ((S.base.metric clock.time).restrictOpen (I := I) O) x
              ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] =
          metricRm04 (I := I) (M := M) (S.base.metric clock.time)
            (x : M) ![A, B, C, D] := by
      simpa only [eM] using metricRm04_restrictOpen
        (I := I) (S.base.metric clock.time) O x A B C D
    have hRic (A B : TangentSpace I (x : M)) :
        metricRicci (I := I) (M := O)
            ((S.base.metric clock.time).restrictOpen (I := I) O) x
              ![eM.symm A, eM.symm B] =
          metricRicci (I := I) (M := M) (S.base.metric clock.time)
            (x : M) ![A, B] := by
      simpa only [eM] using metricRicci_restrictOpen
        (I := I) (S.base.metric clock.time) O x A B
    simp_rw [hnabla2, hRm, hRic]
  have hU (a b : Fin (Module.finrank Real (TangentSpace I (x : M)))) :
      UO ![basisO a, basisO b] = U ![basisM a, basisM b] := by
    change U (eM.toContinuousLinearMap ∘ ![basisO a, basisO b]) =
      U ![basisM a, basisM b]
    apply congrArg U
    funext i
    fin_cases i
    · change eM (basisO a) = basisM a
      rw [hbasisO]
      exact eM.apply_symm_apply (basisM a)
    · change eM (basisO b) = basisM b
      rw [hbasisO]
      exact eM.apply_symm_apply (basisM b)
  have hW (a : Fin (Module.finrank Real (TangentSpace I (x : M)))) :
      WO ![basisO a] = W ![basisM a] := by
    change W (fun i => eM.toContinuousLinearMap (![basisO a] i)) =
      W ![basisM a]
    apply congrArg W
    funext i
    fin_cases i
    change eM (basisO a) = basisM a
    rw [hbasisO]
    exact eM.apply_symm_apply (basisM a)
  rw [hquadraticO, hquadraticM]
  unfold hamiltonBlockQuadratic hamiltonBlockPolarized
  simp_rw [hK, hP, hM, hU, hW]

private theorem hamiltonHarnackQuadraticAt_nonneg_on_slab
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {alphaMinus origin stop C : Real}
    (hbuffer : alphaMinus < origin)
    (horiginStop : origin < stop)
    (hslab : Set.Icc alphaMinus stop ⊆ D.carrier)
    (hreg : Set.Ioc alphaMinus stop ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete
      (I := I) (S.base.metric alphaMinus))
    (hC : 0 ≤ C)
    (hcurv : ∀ t ∈ Set.Icc alphaMinus stop, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ Set.Icc origin stop, ∀ x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∀ t, ∀ ht : t ∈ Set.Ioc origin stop, ∀ x : M,
      ∀ U : HamiltonHarnackTwoForm (TangentSpace I x),
      ∀ W : Tensor0SSpace 1 I x,
        0 ≤ hamiltonHarnackQuadraticAt (I := I) S
          ⟨origin, t, ht.1⟩ x U W := by
  intro t ht x U W
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let O : TopologicalSpace.Opens M :=
    ⟨connectedComponent x, isOpen_connectedComponent⟩
  let : SigmaCompactSpace O := isClosed_connectedComponent.sigmaCompactSpace
  let xO : O := ⟨x, mem_connectedComponent⟩
  let : ConnectedSpace O :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : IsManifold I 1 O := IsManifold.of_le
    (I := I) (M := O) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 O := IsManifold.of_le
    (I := I) (M := O) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) O := by
    change IsManifold I ∞ O
    infer_instance
  let SO := DifferentialGeometry.CheegerGromovCompactness.solutionOnRestrictOpen
    (I := I) S O
  have hSO : IsSolutionOn (I := I) SO :=
    DifferentialGeometry.CheegerGromovCompactness.isSolutionOn_restrictOpen
      (I := I) S hS O
  have hcompleteO : RiemannianMetricComplete
      (I := I) (SO.base.metric alphaMinus) := by
    change RiemannianMetricComplete (I := I)
      ((S.base.metric alphaMinus).restrictOpen (I := I) O)
    exact hcomplete.restrictOpen O isClosed_connectedComponent
  have hcurvO : ∀ s ∈ Set.Icc alphaMinus stop, ∀ y : O,
      normSq0S (I := I) (SO.base.metric s) y 4 (SO.base.rm04 s y) ≤ C := by
    intro s hs y
    change normSq0S (I := I) ((S.base.metric s).restrictOpen (I := I) O)
      y 4 (metricRm04 (I := I) (M := O)
        ((S.base.metric s).restrictOpen (I := I) O) y) ≤ C
    rw [DifferentialGeometry.Tensor0SBundle.normSq0S_restrictOpen_apply]
    have htensor : metricRm04 (I := I) (M := O)
          ((S.base.metric s).restrictOpen (I := I) O) y =
        metricRm04 (I := I) (M := M) (S.base.metric s) (y : M) := by
      ext slots
      have h := DifferentialGeometry.CheegerGromovCompactness.metricRm04_restrictOpen_eval
        (I := I) (S.base.metric s) O y slots
      simp only [mfderiv_subtype_val_apply (I := I) O y] at h
      exact h.trans (congrArg
        (metricRm04 (I := I) (M := M) (S.base.metric s) (y : M))
          (by funext i; rfl))
    rw [htensor]
    exact hcurv s hs (y : M)
  have hRO : ∀ s ∈ Set.Icc origin stop, ∀ y : O,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := O) (SO.base.metric s) y ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := O) := by
    intro s hs y
    rw [metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff]
    intro n c v w
    have h :=
      (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
        (I := I) (M := M) (S.base.metric s) (y : M)).mp
        (hR s hs (y : M)) n c (fun i => v i) (fun i => w i)
    simpa only [SO, DifferentialGeometry.CheegerGromovCompactness.solutionOnRestrictOpen,
      metricRm04StandardAt_restrictOpen,
      mfderiv_subtype_val_apply (I := I) O y] using h
  let clock : HarnackClock := ⟨origin, t, ht.1⟩
  have htreg : t ∈ D.regular :=
    hreg ⟨hbuffer.trans ht.1, ht.2⟩
  let eM := restrictOpenTangentEquiv (I := I) O xO
  let UO : HamiltonHarnackTwoForm (TangentSpace I xO) :=
    U.compContinuousLinearMap eM.toContinuousLinearMap
  let WO : Tensor0SSpace 1 I xO :=
    W.compContinuousLinearMap (fun _ => eM.toContinuousLinearMap)
  have hnonnegative := hamiltonHarnackQuadraticAt_nonneg_on_connected_slab
    (I := I) SO hSO hbuffer horiginStop hslab hreg hcompleteO hC hcurvO hRO
      t ht xO UO WO
  have hrestrict := hamiltonHarnackQuadraticAt_restrictOpen
    (I := I) S hS O clock htreg xO U W
  change hamiltonHarnackQuadraticAt (I := I) SO clock xO UO WO =
    hamiltonHarnackQuadraticAt (I := I) S clock x U W at hrestrict
  rw [hrestrict] at hnonnegative
  exact hnonnegative

theorem hamilton_matrix_harnack
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (hcomplete : ∀ t ∈ D.regular,
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurv : ∀ a b : Real, Set.Icc a b ⊆ D.regular →
      ∃ C : Real, ∀ t ∈ Set.Icc a b, ∀ x : M,
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (clock : HarnackClock)
    (hclock : Set.Icc clock.origin clock.time ⊆ D.regular)
    (x : M) (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    0 ≤ hamiltonHarnackQuadraticAt (I := I) S clock x U W := by
  have horigin : clock.origin ∈ D.regular :=
    hclock ⟨le_rfl, clock.origin_lt_time.le⟩
  have htime : clock.time ∈ D.regular :=
    hclock ⟨clock.origin_lt_time.le, le_rfl⟩
  obtain ⟨alphaMinus, originUpper, horiginIoo, horiginRegular⟩ :=
    D.exists_Icc_regular horigin
  obtain ⟨timeLower, stop, htimeIoo, htimeRegular⟩ :=
    D.exists_Icc_regular htime
  have hregular : Set.Icc alphaMinus stop ⊆ D.regular := by
    intro s hs
    by_cases hsOrigin : s ≤ clock.origin
    · exact horiginRegular ⟨hs.1, hsOrigin.trans horiginIoo.2.le⟩
    by_cases hsTime : s ≤ clock.time
    · exact hclock ⟨le_of_not_ge hsOrigin, hsTime⟩
    · exact htimeRegular ⟨htimeIoo.1.le.trans (le_of_not_ge hsTime), hs.2⟩
  obtain ⟨C, hCbound⟩ := hcurv alphaMinus stop hregular
  have hC : 0 ≤ C :=
    (normSq0S_nonneg (I := I) (S.base.metric alphaMinus) x 4
      (S.base.rm04 alphaMinus x)).trans
        (hCbound alphaMinus ⟨le_rfl, horiginIoo.1.le.trans
          (clock.origin_lt_time.trans htimeIoo.2).le⟩ x)
  apply hamiltonHarnackQuadraticAt_nonneg_on_slab
      (I := I) S hS horiginIoo.1
      (clock.origin_lt_time.trans htimeIoo.2)
      (fun s hs ↦ D.regular_subset (hregular hs))
      (fun s hs ↦ hregular ⟨hs.1.le, hs.2⟩)
      (hcomplete alphaMinus (hregular ⟨le_rfl,
        horiginIoo.1.le.trans (clock.origin_lt_time.trans htimeIoo.2).le⟩))
      hC hCbound
      (fun s hs ↦ hR s (hregular
        ⟨horiginIoo.1.le.trans hs.1, hs.2⟩))
      clock.time ⟨clock.origin_lt_time, htimeIoo.2.le⟩ x U W

theorem hamilton_ancient_matrix_harnack
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (hcomplete : ∀ t ∈ D.regular,
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurv : ∀ a b : Real, Set.Icc a b ⊆ D.regular →
      ∃ C : Real, ∀ t ∈ Set.Icc a b, ∀ x : M,
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {t : Real} (hregular : Set.Iic t ⊆ D.regular)
    (x : M) (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    0 ≤ hamiltonUnshiftedHarnackQuadraticAt (I := I) S t x U W := by
  let q := hamiltonUnshiftedHarnackQuadraticAt (I := I) S t x U W
  let c := inner0S (I := I) (S.base.metric t) x 2
    (metricRicci (I := I) (M := M) (S.base.metric t) x) (W.product W)
  apply hamilton_ancient_matrix_limit_of_all_origins
    (q := q) (c := c) (t := t)
  intro alpha halpha
  let clock : HarnackClock := ⟨alpha, t, halpha⟩
  have hclock : Set.Icc alpha t ⊆ D.regular := by
    intro s hs
    exact hregular hs.2
  have hshift := hamilton_matrix_harnack (I := I) S hS hcomplete hcurv hR
    clock hclock x U W
  rw [hamiltonHarnackQuadraticAt_eq_unshifted_add
    (I := I) S clock x U W] at hshift
  simpa only [q, c, clock, HarnackClock.elapsed] using hshift

theorem hamilton_matrix_harnack_finite_origin
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (hcomplete : ∀ t ∈ D.regular,
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurv : ∀ a b : Real, Set.Icc a b ⊆ D.regular →
      ∃ C : Real, ∀ t ∈ Set.Icc a b, ∀ x : M,
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {t : Real} (ht : 0 < t) (hregular : Set.Ioc 0 t ⊆ D.regular)
    (x : M) (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    0 ≤ hamiltonHarnackQuadraticAt (I := I) S ⟨0, t, ht⟩ x U W := by
  let q := hamiltonUnshiftedHarnackQuadraticAt (I := I) S t x U W
  let c := inner0S (I := I) (S.base.metric t) x 2
    (metricRicci (I := I) (M := M) (S.base.metric t) x) (W.product W)
  have hlimit : 0 ≤ q + c / (2 * t) :=
    hamilton_finite_origin_matrix_limit ht (fun alpha halpha => by
      let clock : HarnackClock := ⟨alpha, t, halpha.2⟩
      have hclock : Set.Icc alpha t ⊆ D.regular := by
        intro s hs
        exact hregular ⟨halpha.1.trans_le hs.1, hs.2⟩
      have hshift := hamilton_matrix_harnack (I := I) S hS hcomplete hcurv hR
        clock hclock x U W
      rw [hamiltonHarnackQuadraticAt_eq_unshifted_add
        (I := I) S clock x U W] at hshift
      simpa only [q, c, clock, HarnackClock.elapsed] using hshift)
  rw [hamiltonHarnackQuadraticAt_eq_unshifted_add
    (I := I) S ⟨0, t, ht⟩ x U W]
  simpa only [q, c, HarnackClock.elapsed, sub_zero] using hlimit

omit [SigmaCompactSpace M] in
theorem hamilton_matrix_harnack_of_compact
    [I.Boundaryless] [NeZero (Module.finrank Real E)] [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {t : Real} (ht : 0 < t) (hregular : Set.Ioc 0 t ⊆ D.regular)
    (x : M) (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    0 ≤ hamiltonHarnackQuadraticAt (I := I) S ⟨0, t, ht⟩ x U W := by
  apply hamilton_matrix_harnack_finite_origin (I := I) S hS
    (fun s _ ↦ RiemannianMetricComplete.of_compact (I := I) (S.base.metric s))
    ?_ hR ht hregular x U W
  intro a b hab
  let P := {s : Real // s ∈ Set.Icc a b} × M
  let : CompactSpace {s : Real // s ∈ Set.Icc a b} :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace P := inferInstance
  have hRm : Continuous
      (fun q : P => Bundle.TotalSpace.mk' (Tensor0SModel 4 Real E) q.2
        (S.base.rm04 q.1.1 q.2)) :=
    hS.rm04Cont.mono (fun s hs ↦ D.regular_subset (hab hs))
  have hnorm : Continuous
      (fun q : P => normSq0S (I := I) (S.base.metric q.1.1)
        q.2 4 (S.base.rm04 q.1.1 q.2)) := by
    simpa only [SolutionOn.family_metric] using
      metricFamilyNormSq_sections_continuous
        (I := I) (G := S.family) hS.smoothMetric hab
        (fun q : P => q.1) continuous_fst
        (fun q : P => q.2) continuous_snd
        (fun q : P => S.base.rm04 q.1.1 q.2) hRm
  obtain ⟨C, hC⟩ := (isCompact_range hnorm).bddAbove
  exact ⟨C, fun s hs y ↦ hC ⟨(⟨s, hs⟩, y), rfl⟩⟩

omit [SigmaCompactSpace M] in
theorem hamilton_matrix_harnack_of_compact_of_initial_nonnegative
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    {T : Real}
    (hdim : ∀ y : M, Module.finrank Real (TangentSpace I y) = 3)
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hTreg : Set.Ioc 0 T ⊆ D.regular)
    (hinit : ∀ y : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric 0) y ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {t : Real} (ht : t ∈ Set.Ioo 0 T)
    (x : M) (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    0 ≤ hamiltonHarnackQuadraticAt (I := I) S ⟨0, t, ht.1⟩ x U W := by
  let : NeZero (Module.finrank Real E) := ⟨by
    have hx : Module.finrank Real E = 3 := hdim x
    omega⟩
  have hpreserved := metric_curvature_operator_nonnegative_preserved
    (I := I) hS hdim (le_of_lt (ht.1.trans ht.2)) hTsub hTreg hinit
  let D' := RealTimeInterval.openInterval 0 T t ht
  let S' := S.timeRestrict D'
  have hS' : IsSolutionOn (I := I) S' := by
    apply isSolutionOn_timeRestrict (I := I) hS.isSolution
    · intro s hs
      change s ∈ Set.Ioo 0 T at hs
      exact hTsub ⟨hs.1.le, hs.2.le⟩
    · intro s hs
      change s ∈ Set.Ioo 0 T at hs
      exact hTreg ⟨hs.1, hs.2.le⟩
  have hR' : ∀ s ∈ D'.regular, ∀ y : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S'.base.metric s) y ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
    intro s hs y
    change s ∈ Set.Ioo 0 T at hs
    change metricAlgebraicCurvatureTensorAt
      (I := I) (M := M) (S.base.metric s) y ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)
    exact hpreserved s ⟨hs.1.le, hs.2.le⟩ y
  have hregular' : Set.Ioc 0 t ⊆ D'.regular := by
    intro s hs
    change s ∈ Set.Ioo 0 T
    exact ⟨hs.1, hs.2.trans_lt ht.2⟩
  exact hamilton_matrix_harnack_of_compact
    (I := I) S' hS' hR' ht.1 hregular' x U W

omit [SigmaCompactSpace M] in
theorem exists_hamiltonHarnackQuadratic_minimizer
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (origin : Real) {T : Set Real}
    (hT : IsCompact T) (hTD : T ⊆ D.regular)
    (horigin : ∀ t ∈ T, origin < t)
    (gRef : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K)
    (hne : Set.Nonempty
      {q : {t : Real // t ∈ T} ×
          HarnackCarrierTotal (E := E) (I := I) (M := M) |
        q.2.proj ∈ K ∧
          harnackCarrierNormSq (E := E) (I := I) (M := M) gRef q.2 = 1}) :
    ∃ q ∈
        {q : {t : Real // t ∈ T} ×
            HarnackCarrierTotal (E := E) (I := I) (M := M) |
          q.2.proj ∈ K ∧
            harnackCarrierNormSq (E := E) (I := I) (M := M) gRef q.2 = 1},
      IsMinOn
        (fun p : {t : Real // t ∈ T} ×
            HarnackCarrierTotal (E := E) (I := I) (M := M) =>
          hamiltonHarnackQuadraticAt (I := I) S
            ⟨origin, p.1.1, horigin p.1.1 p.1.2⟩
            p.2.proj p.2.2.1 p.2.2.2)
        {p : {t : Real // t ∈ T} ×
            HarnackCarrierTotal (E := E) (I := I) (M := M) |
          p.2.proj ∈ K ∧
            harnackCarrierNormSq (E := E) (I := I) (M := M) gRef p.2 = 1}
        q := by
  have hcompact := harnackCarrierNormSq_time_level_isCompact
    (E := E) (I := I) (M := M) gRef hT hK
  exact hcompact.exists_isMinOn hne
    (hamiltonHarnackQuadratic_continuous
      (I := I) S hS origin hTD horigin).continuousOn

end DifferentialGeometry.RicciFlow
