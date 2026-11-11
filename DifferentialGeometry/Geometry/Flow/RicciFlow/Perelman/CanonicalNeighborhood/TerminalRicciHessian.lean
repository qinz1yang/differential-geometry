module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalChartJets
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.TerminalRicciHessian
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.RicciHessianConvergence
public import DifferentialGeometry.Geometry.Connection.ChartBridge.CovariantDerivativeCoordinates
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.DifferentiatedBasisIdentityOffCenter
public import DifferentialGeometry.Topology.LocalHomeomorphism
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Finite.Prod
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

export DifferentialGeometry.Geometry.Connection (totalNabla0S_chartComponent)

end Geometry

section Flow

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Multilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private theorem solution_chartNabla2Ric_tendsto_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (p : M) (d c i j : CoordinateIdx (𝕜 := ℝ) E) :
    Tendsto (fun t => chartNabla2RicComponent (S.base.metric t) p d c i j (extChartAt I p p))
      (𝓝[<] b) (𝓝 (chartNabla2RicComponent (S.base.metric b) p d c i j (extChartAt I p p))) := by
  obtain ⟨W, hW, hpW, hWt, hgram⟩ := solution_chartGram_jets_tendsto_terminal
    S hS hab hslab hreg p
  apply Filter.tendsto_of_seq_tendsto
  intro τ hτ
  have hseq (u v : CoordinateIdx (𝕜 := ℝ) E) : MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (I := I) (S.base.metric (τ n)) p u v)
      (chartGramOnE (I := I) (S.base.metric b) p u v) := by
    intro Q _hQ hQW m
    apply mapCPConvergenceOn_of_tendstoUniformlyOn hW hQW
      (fun n => ((chartGramOnE_contDiffOn (I := I) (S.base.metric (τ n)) p u v).mono hWt).of_le
        (by exact_mod_cast le_top))
      (((chartGramOnE_contDiffOn (I := I) (S.base.metric b) p u v).mono hWt).of_le
        (by exact_mod_cast le_top))
    intro q _hq
    exact ((hgram q u v).seq_tendstoUniformlyOn τ hτ).mono hQW
  exact tendsto_of_cInf (mapCInfConvergence_chartNabla2Ric_of_gram
    (fun n => S.base.metric (τ n)) (S.base.metric b) p hW hWt hseq d c i j) hpW

theorem solution_metricNabla2Ric_continuousWithinAt_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (x : M) :
    ContinuousWithinAt (fun t => metricNabla2Ric (S.base.metric t) x) (Set.Iio b) b := by
  classical
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x
  let hframe := e.isLocalFrameOn_localFrame_baseSet I (∞ : WithTop ℕ∞) (chartModelBasis E)
  let β := hframe.toBasisAt hx
  let B : Module.Basis (Fin 4 → CoordinateIdx (𝕜 := ℝ) E) ℝ (Tensor0SSpace 4 I x) :=
    tensor0SBasis (I := I) β 4
  have hβ (k : CoordinateIdx (𝕜 := ℝ) E) : β k = chartBasisVecFiber (I := I) x k x := by
    rw [IsLocalFrameOn.toBasisAt_coe]
    exact localFrame_eq_chartBasisVec x hx k
  have hleft : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hcoeff (σ : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) :
      Tendsto (fun t => B.equivFun (metricNabla2Ric (S.base.metric t) x) σ)
        (𝓝[<] b) (𝓝 (B.equivFun (metricNabla2Ric (S.base.metric b) x) σ)) := by
    simp only [Module.Basis.equivFun_apply, B, tensor0SBasis_repr, component0S_apply]
    have hslots : (fun r => β (σ r)) =
        vec4 (chartBasisVecFiber (I := I) x (σ 0) x)
          (chartBasisVecFiber (I := I) x (σ 1) x)
          (chartBasisVecFiber (I := I) x (σ 2) x)
          (chartBasisVecFiber (I := I) x (σ 3) x) := by
      funext r
      fin_cases r <;> exact hβ _
    rw [hslots]
    have hlimit := solution_chartNabla2Ric_tendsto_terminal
      S hS hab hslab hreg x (σ 0) (σ 1) (σ 2) (σ 3)
    dsimp only [chartNabla2RicComponent] at hlimit
    rw [hleft] at hlimit
    exact hlimit
  have hsum : ContinuousWithinAt
      (fun t => (∑ σ, B.repr (metricNabla2Ric (S.base.metric t) x) σ • B σ : Tensor0SSpace 4 I x))
      (Set.Iio b) b :=
    tendsto_finsetSum Finset.univ fun σ _ => (hcoeff σ).smul tendsto_const_nhds
  simpa only [B.sum_repr] using hsum

theorem solution_metricNabla2Ric_eval_continuousWithinAt_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (x : M) (v : Fin 4 → TangentSpace I x) :
    ContinuousWithinAt (fun t => metricNabla2Ric (S.base.metric t) x v) (Set.Iio b) b := by
  let e := tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) 4 x
  let w := fun r => tangentSpaceModelContinuousLinearEquiv (I := I) x (v r)
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => E) ℝ w
  have h := ev.continuous.continuousAt.comp_continuousWithinAt
    (e.continuous.continuousAt.comp_continuousWithinAt
      (solution_metricNabla2Ric_continuousWithinAt_terminal S hS hab hslab hreg x))
  change ContinuousWithinAt (fun t => e (metricNabla2Ric (S.base.metric t) x) w)
    (Set.Iio b) b at h
  simpa only [e, w, tensor0SSpace_continuousLinearEquiv_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply] using h

end Flow

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
