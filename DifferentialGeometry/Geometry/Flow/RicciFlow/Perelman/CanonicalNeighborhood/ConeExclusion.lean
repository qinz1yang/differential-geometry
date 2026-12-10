module

public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.SectionalRicci
public import DifferentialGeometry.Geometry.Comparison.Toponogov.PuncturedConeConvergence
public import DifferentialGeometry.Geometry.Connection.ChartBridge.CovariantDerivativeCoordinates
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.DifferentiatedBasisIdentityOffCenter
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.RicciHessianConvergence
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.TerminalRicciHessian
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Equation.Lichnerowicz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
public import DifferentialGeometry.Geometry.Curvature.Metric.ConcurrentKernelHessian
public import DifferentialGeometry.Geometry.Curvature.QuadraticContraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalRicciEvolution
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Metric.ConeChart.Defs
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import DifferentialGeometry.Analysis.Calculus.DerivativeTest
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalChartJets
public import DifferentialGeometry.Geometry.Metric.ConeChart.Construction
public import DifferentialGeometry.Geometry.Metric.ConeChart.Coordinates
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators
public import DifferentialGeometry.Geometry.Metric.Distance.Topology
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Finite.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Order.Field
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.Compactness.Paracompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

public section
public section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Coordinates

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

export DifferentialGeometry.Geometry.Connection (totalNabla0S_chartComponent)

end Geometry

section Flow

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private theorem solution_chartNabla2Ric_tendsto_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (p : M) (d c i j : CoordinateIdx (𝕜 := ℝ) E) :
    Tendsto (fun t => chartNabla2RicComponent (S.metric t) p d c i j (extChartAt I p p))
      (𝓝[<] b) (𝓝 (chartNabla2RicComponent (S.metric b) p d c i j (extChartAt I p p))) := by
  obtain ⟨W, hW, hpW, hWt, hgram⟩ := solution_chartGram_jets_tendsto_terminal
    S hS hab hslab hreg p
  apply Filter.tendsto_of_seq_tendsto
  intro τ hτ
  have hseq (u v : CoordinateIdx (𝕜 := ℝ) E) : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts W
      (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric (τ n)) p u v)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric b) p u v) := by
    intro Q _hQ hQW m
    apply Analysis.Calculus.MapConvergence.mapCPConvergenceOn_of_tendstoUniformlyOn hW hQW
      (fun n => ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S.metric (τ n)) p u v).mono hWt).of_le
        (by exact_mod_cast le_top))
      (((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S.metric b) p u v).mono hWt).of_le
        (by exact_mod_cast le_top))
    intro q _hq
    exact ((hgram q u v).seq_tendstoUniformlyOn τ hτ).mono hQW
  exact Analysis.Calculus.MapConvergence.tendsto_of_cInf (mapCInfConvergence_chartNabla2Ric_of_gram
    (fun n => S.metric (τ n)) (S.metric b) p hW hWt hseq d c i j) hpW

theorem solution_metricNabla2Ric_continuousWithinAt_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (x : M) :
    ContinuousWithinAt (fun t => metricNabla2Ric (S.metric t) x) (Set.Iio b) b := by
  classical
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x
  let hframe := e.isLocalFrameOn_localFrame_baseSet I (∞ : WithTop ℕ∞) (Analysis.Multilinear.Coordinates.chartModelBasis E)
  let β := hframe.toBasisAt hx
  let B : Module.Basis (Fin 4 → CoordinateIdx (𝕜 := ℝ) E) ℝ (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x) :=
    DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SBasis (I := I) β 4
  have hβ (k : CoordinateIdx (𝕜 := ℝ) E) : β k = DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x k x := by
    rw [IsLocalFrameOn.toBasisAt_coe]
    exact DifferentialGeometry.Geometry.Coordinates.Frame.localFrame_eq_chartBasisVec x hx k
  have hleft : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hcoeff (σ : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) :
      Tendsto (fun t => B.equivFun (metricNabla2Ric (S.metric t) x) σ)
        (𝓝[<] b) (𝓝 (B.equivFun (metricNabla2Ric (S.metric b) x) σ)) := by
    simp only [Module.Basis.equivFun_apply, B, DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SBasis_repr, DifferentialGeometry.Geometry.TensorField.Coordinates.component0S_apply]
    have hslots : (fun r => β (σ r)) =
        vec4 (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x (σ 0) x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x (σ 1) x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x (σ 2) x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x (σ 3) x) := by
      funext r
      fin_cases r <;> exact hβ _
    rw [hslots]
    have hlimit := solution_chartNabla2Ric_tendsto_terminal
      S hS hab hslab hreg x (σ 0) (σ 1) (σ 2) (σ 3)
    dsimp only [chartNabla2RicComponent] at hlimit
    rw [hleft] at hlimit
    exact hlimit
  have hsum : ContinuousWithinAt
      (fun t => (∑ σ, B.repr (metricNabla2Ric (S.metric t) x) σ • B σ : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x))
      (Set.Iio b) b :=
    tendsto_finsetSum Finset.univ fun σ _ => (hcoeff σ).smul tendsto_const_nhds
  simpa only [B.sum_repr] using hsum

theorem solution_metricNabla2Ric_eval_continuousWithinAt_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (x : M) (v : Fin 4 → TangentSpace I x) :
    ContinuousWithinAt (fun t => metricNabla2Ric (S.metric t) x v) (Set.Iio b) b := by
  let e := DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) 4 x
  let w := fun r => tangentSpaceModelContinuousLinearEquiv (I := I) x (v r)
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => E) ℝ w
  have h := ev.continuous.continuousAt.comp_continuousWithinAt
    (e.continuous.continuousAt.comp_continuousWithinAt
      (solution_metricNabla2Ric_continuousWithinAt_terminal S hS hab hslab hreg x))
  change ContinuousWithinAt (fun t => e (metricNabla2Ric (S.metric t) x) w)
    (Set.Iio b) b at h
  simpa only [e, w, DifferentialGeometry.Geometry.TensorField.tensor0SSpace_continuousLinearEquiv_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply] using h

end Flow

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end
public section

noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem solution_ricciPairRHS_continuousWithinAt_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (x : M) (v w : TangentSpace I x) :
    ContinuousWithinAt (fun t => ricciPairRHS S t x v w) (Set.Iio b) b := by
  classical
  let frame := coordinateFrameAt (I := I) x
  have hb : b ∈ D.carrier := hslab ⟨hab.le, le_rfl⟩
  have hnear : D.carrier ∈ 𝓝[<] b :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hab) (Set.Ioo_subset_Icc_self.trans hslab)
  have hInv (i j : CoordinateIdx (𝕜 := ℝ) E) :
      ContinuousWithinAt (fun t => coordInv S x t x i j) (Set.Iio b) b := by
    have hmap : ContinuousOn (fun t : ℝ => (t, x)) D.carrier :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hc := (coordInvContOn S hS x i j).comp hmap
      (fun t ht => ⟨ht, coordinateFrameAt_mem (I := I) x⟩)
    simpa only [Function.comp_def] using (hc b hb).mono_of_mem_nhdsWithin hnear
  have hRic (i j : CoordinateIdx (𝕜 := ℝ) E) :
      ContinuousWithinAt (fun t => ricciCompInFrame S frame t x i j) (Set.Iio b) b := by
    have hc : ContinuousOn (fun t => S.ricci t x (vec2 (frame i x) (frame j x))) D.carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hS.ricciCont.eval_continuous (P := {t : ℝ // t ∈ D.carrier})
        (τ := Subtype.val) (b := fun _ => x) continuous_subtype_val
        (fun t => t.2) continuous_const
        (v := fun k _ => vec2 (frame i x) (frame j x) k) (fun _ => continuous_const)
    exact (hc b hb).mono_of_mem_nhdsWithin hnear
  have hRm (i k j l : CoordinateIdx (𝕜 := ℝ) E) :
      ContinuousWithinAt (fun t => rm04Comp (S.rm04 t) frame x i k j l) (Set.Iio b) b := by
    have hc : ContinuousOn (fun t => S.rm04 t x
        (vec4 (frame i x) (frame k x) (frame j x) (frame l x))) D.carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hS.rm04Cont.eval_continuous (P := {t : ℝ // t ∈ D.carrier})
        (τ := Subtype.val) (b := fun _ => x) continuous_subtype_val
        (fun t => t.2) continuous_const
        (v := fun q _ => vec4 (frame i x) (frame k x) (frame j x) (frame l x) q)
        (fun _ => continuous_const)
    exact (hc b hb).mono_of_mem_nhdsWithin hnear
  have hN (c d i j : CoordinateIdx (𝕜 := ℝ) E) :
      ContinuousWithinAt (fun t => coordNab2Ric S x t x c d i j) (Set.Iio b) b := by
    simp only [coordNab2Ric_eq_metricNabla2Ric]
    exact solution_metricNabla2Ric_eval_continuousWithinAt_terminal S hS hab hslab hreg x _
  have hL (i j : CoordinateIdx (𝕜 := ℝ) E) : ContinuousWithinAt
      (fun t => coordRoughRic S x (coordNab2Ric S x) t x i j) (Set.Iio b) b := by
    exact tendsto_finsetSum Finset.univ fun c _ =>
      tendsto_finsetSum Finset.univ fun d _ => (hInv c d).mul (hN c d i j)
  have hRaised (i j : CoordinateIdx (𝕜 := ℝ) E) : ContinuousWithinAt
      (fun t => raisedRicciCompInFrame S (coordInv S x) frame t x i j) (Set.Iio b) b := by
    exact tendsto_finsetSum Finset.univ fun c _ =>
      tendsto_finsetSum Finset.univ fun d _ => ((hInv i c).mul (hInv j d)).mul (hRic c d)
  have hOne (i k : CoordinateIdx (𝕜 := ℝ) E) : ContinuousWithinAt
      (fun t => ricciOneUpCompInFrame S (coordInv S x) frame t x i k) (Set.Iio b) b := by
    exact tendsto_finsetSum Finset.univ fun c _ => (hInv k c).mul (hRic i c)
  have hR (i j : CoordinateIdx (𝕜 := ℝ) E) : ContinuousWithinAt
      (fun t => rmRicciContractionCompInFrame S S.rm04 (coordInv S x) frame t x i j)
      (Set.Iio b) b := by
    exact tendsto_finsetSum Finset.univ fun k _ =>
      tendsto_finsetSum Finset.univ fun l _ => (hRm i k j l).mul (hRaised k l)
  have hQ (i j : CoordinateIdx (𝕜 := ℝ) E) : ContinuousWithinAt
      (fun t => ricciQuadraticCompInFrame S (coordInv S x) frame t x i j) (Set.Iio b) b := by
    exact tendsto_finsetSum Finset.univ fun k _ => (hOne i k).mul (hRic k j)
  exact tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    continuousWithinAt_const.mul
      (((hL i j).sub (continuousWithinAt_const.mul (hR i j))).sub
        (continuousWithinAt_const.mul (hQ i j)))

theorem solution_ricciPair_hasDerivWithinAt_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun t => S.ricci t x (vec2 v w))
      (ricciPairRHS S b x v w) (Set.Iic b) b :=
  ricciPair_hasDerivWithinAt_terminal_of_rhsContinuous S hS hab hslab hreg x v w
    (solution_ricciPairRHS_continuousWithinAt_terminal S hS hab hslab hreg x v w)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end
public section

noncomputable section
open Bundle Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ricci_nonnegative_of_secLower {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {U : Set M} (hsec : SecLower g 0 U) {x : M} (hx : x ∈ U)
    (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) : 0 ≤ metricRicciAt g x (vec2 v v) := by
  rw [metricRicciAt_apply_eq_ricciTensor]
  apply DifferentialGeometry.Geometry.Comparison.BonnetMyers.ricci_nonneg_of_sec g x
  apply (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff g x).mpr
  intro u w
  have hslots : (fun i => ![u, w, w, u] i) = vec4 u w w u := by
    funext i
    fin_cases i <;> rfl
  simpa only [zero_mul, metricRm04StandardAt_apply, hslots] using hsec x hx u w

omit [SigmaCompactSpace M] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.scalar_nonnegative_of_secLower {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {U : Set M} (hsec : SecLower g 0 U) {x : M} (hx : x ∈ U) :
    0 ≤ metricScalarAt g x := by
  classical
  obtain ⟨β, hβ⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g β hβ
  have htrace : metricScalarAt g x = ∑ i, metricRicciAt g x (vec2 (β i) (β i)) := by
    rw [metricScalarAt_def, metricTracePair0SAt_eq_sum_basis g β _ hinv]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [identityInvMetric_apply_self, one_mul]
    · intro j _ hji
      rw [show identityInvMetric i j = 0 from
        diagonalInvMetric_eq_zero_of_ne hji.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [htrace]
  exact Finset.sum_nonneg fun i _ => DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ricci_nonnegative_of_secLower hsec hx (β i)

theorem solution_cone_terminal_exclusion
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular)
    (U : Set M) (cone : DifferentialGeometry.Geometry.Metric.ConeChart.{u, 0, 0, v} 2
      (S.metric b) U)
    (hsec : ∀ t ∈ Set.Icc a b, SecLower (S.metric t) 0 U)
    (hnonflat : ∃ x ∈ U, metricScalarAt (S.metric b) x ≠ 0) : False := by
  have : NeZero (Module.finrank ℝ ThreeSpace) := by
    change NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
    rw [finrank_euclideanSpace_fin]
    infer_instance
  obtain ⟨x, hxU, hxne⟩ := hnonflat
  obtain ⟨W, hxW, _hWU, Z, hZ⟩ :=
    DifferentialGeometry.Geometry.Metric.ConeChart.exists_concurrent_field cone hxU
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.isOpen)
  let : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 W := IsManifold.of_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W) (n := ∞) (by decide)
  let SW := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen S W
  have hSW : IsSolutionOn SW D := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen S hS W
  let y : W := ⟨x, hxW⟩
  have hconcurrent : ∀ᶠ z in 𝓝 y, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      metricCov (SW.metric b) Z z v = v := Filter.Eventually.of_forall hZ
  have hzero : SW.ricci b y (vec2 (Z y) (Z y)) = 0 :=
    metricRicci_concurrent_eq_zero (SW.metric b) Z hconcurrent (Z y)
  have hnonneg (t : ℝ) (ht : t ∈ Set.Icc a b) :
      0 ≤ SW.ricci t y (vec2 (Z y) (Z y)) := by
    change 0 ≤ metricRicciAt ((S.metric t).restrictOpen W) y (vec2 (Z y) (Z y))
    rw [← metricRicci_apply, RicciRestriction.metricRicci_restrictOpen_eval, metricRicci_apply]
    have hslots : (fun q => mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Subtype.val : W → M) y (vec2 (Z y) (Z y) q)) =
        vec2 (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Subtype.val : W → M) y (Z y))
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Subtype.val : W → M) y (Z y)) := by
      funext q
      fin_cases q <;> rfl
    rw [hslots]
    exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ricci_nonnegative_of_secLower (hsec t ht) hxU _
  have hnonpos := ricciPair_terminal_nonpos_of_nonnegative_of_rhsContinuous
    SW hSW hab hslab hreg y (Z y)
    (solution_ricciPairRHS_continuousWithinAt_terminal SW hSW hab hslab hreg y (Z y) (Z y))
    hnonneg hzero
  rw [ricciPairRHS_concurrent SW b Z hconcurrent] at hnonpos
  change 2 * metricScalarAt ((S.metric b).restrictOpen W) y ≤ 0 at hnonpos
  rw [RicciRestriction.metricScalarAt_restrictOpen] at hnonpos
  have hscalar := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.scalar_nonnegative_of_secLower (hsec b ⟨hab.le, le_rfl⟩) hxU
  apply hxne
  change 2 * metricScalarAt (S.metric b) x ≤ 0 at hnonpos
  linarith

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [SigmaCompactSpace M] {W : Type*} [MetricSpace W]

theorem solution_not_rescaled_cone_limit
    {tau : ℝ} (htau : 0 < tau)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-tau) 0 (by linarith)))
    (hmetric : ∀ a b : M, edist a b = riemannianEDistOf (S.metric 0) a b)
    (hsec : ∀ t ∈ Icc (-tau) 0, SecLower (S.metric t) 0 univ)
    (p : M) (hscalar : metricScalarAt (S.metric 0) p ≠ 0)
    {q : UniformSpace.Completion W} {d : ℝ}
    (cone : DifferentialGeometry.Toponogov.PuncturedConeApproximation q d)
    (x : ℕ → W) (f : ℕ → M → W) (rho : ℕ → ℝ)
    (hrho : ∀ i, 0 < rho i) (hrho0 : Tendsto rho atTop (𝓝 0))
    (hbase : ∀ i, f i p = x i)
    {R lower B : ℝ} (hR : 0 < R) (hlower : 0 < lower)
    (hcompact : IsCompact (Metric.closedBall p R))
    (hcenter : ∀ᶠ i in atTop, dist (x i : UniformSpace.Completion W) q / rho i ∈ Icc lower B)
    (hcover : ∀ᶠ i in atTop, Metric.closedBall (x i) (R / 4 * rho i) ⊆ f i '' Metric.closedBall p R)
    (hdist : ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
      ∀ a ∈ Metric.closedBall p R, ∀ b ∈ Metric.closedBall p R,
        |dist (f i a) (f i b) / rho i - dist a b| < eps) : False := by
  let _ := cone.angles.metricSpace
  obtain ⟨e, hp, hpositive, he⟩ := cone.exists_cone_coordinates_of_rescaled_convergence
    p x f rho hrho hrho0 hbase hR hlower hcompact hcenter hcover hdist
  obtain ⟨U, hpU, _, ⟨chart⟩⟩ := DifferentialGeometry.Geometry.Metric.ConeChart.exists_cone_chart_of_coneDistance
    (S.metric 0) hmetric e hpositive he (m := 2) (by simp [ThreeSpace]) hp
  exact solution_cone_terminal_exclusion S hS (show -tau < 0 by linarith)
    (subset_refl _) (subset_refl _) U chart
    (fun t ht a _ v w => hsec t ht a (mem_univ _) v w)
    ⟨p, hpU, hscalar⟩

theorem riemannian_rescaled_cone_solution_exclusion
    [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
    (gW : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (hWmetric : ∀ a b : W, edist a b = riemannianEDistOf gW a b)
    {q0 : UniformSpace.Completion W} {d : ℝ}
    (cone : DifferentialGeometry.Toponogov.PuncturedConeApproximation q0 d)
    (x : ℕ → W) (A : ℕ → ℝ) (hA : ∀ n, 0 < A n)
    (hAtop : Tendsto A atTop atTop) (lower B : ℝ) (hlower : 0 < lower)
    (hcenter : ∀ᶠ n in atTop, dist (x n : UniformSpace.Completion W) q0 /
      (1 / Real.sqrt (A n)) ∈ Icc lower B)
    (P : PointedRiemannianManifold.{0, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (hpath : PathConnectedSpace P.M)
    (tau : ℝ) (htau : 0 < tau)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M))
    (C : ℕ → P.M → W) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-tau) 0 (by linarith))) (hterminal : S.metric 0 = P.metric)
    (hsec : ∀ t ∈ Icc (-tau) 0, SecLower (S.metric t) 0 univ)
    (hscalar : metricScalarAt P.metric P.basepoint ≠ 0)
    (hbase : ∀ n, C n P.basepoint = x n)
    (r : ℝ) (hr : 0 < r) (hK : IsCompact (riemannianClosedBallOf P.metric P.basepoint r))
    (hcapture : ∀ᶠ n in atTop,
      riemannianClosedBallOf (scaleMetric (A n) (hA n) gW) (x n) (r / 4) ⊆
        (C n) '' riemannianClosedBallOf P.metric P.basepoint r)
    (hdist : ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
      ∀ a ∈ riemannianClosedBallOf P.metric P.basepoint r,
      ∀ b ∈ riemannianClosedBallOf P.metric P.basepoint r,
        |DifferentialGeometry.Geometry.Neck.metricDistance (scaleMetric (A n) (hA n) gW) (C n a) (C n b) -
          DifferentialGeometry.Geometry.Neck.metricDistance P.metric a b| < eta) : False := by
  let H := fun n => scaleMetric (A n) (hA n) gW
  let _ : PathConnectedSpace P.M := hpath
  let _ : PseudoMetricSpace P.M := P.metric.toPseudoMetricSpace
  let _ : MetricSpace P.M := MetricSpace.ofT0PseudoMetricSpace P.M
  have hPmetric : ∀ a b : P.M, edist a b = riemannianEDistOf P.metric a b := fun _ _ => rfl
  let rho := fun n => 1 / Real.sqrt (A n)
  have hrho (n : ℕ) : 0 < rho n := one_div_pos.mpr (Real.sqrt_pos.mpr (hA n))
  have hrho0 : Tendsto rho atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hAtop)
  have hballP : riemannianClosedBallOf P.metric P.basepoint r = Metric.closedBall P.basepoint r := by
    ext y
    change riemannianEDistOf P.metric P.basepoint y ≤ ENNReal.ofReal r ↔ dist y P.basepoint ≤ r
    rw [← hPmetric, edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le, dist_comm]
  have hballH (n : ℕ) : riemannianClosedBallOf (H n) (x n) (r / 4) =
      Metric.closedBall (x n) (r / 4 * rho n) := by
    have hscale : r / 4 = Real.sqrt (A n) * (r / 4 * rho n) := by
      dsimp [rho]
      field_simp [(Real.sqrt_pos.mpr (hA n)).ne']
    dsimp only [H]
    conv_lhs => rw [hscale]
    rw [riemannianClosedBallOf_scaleMetric]
    ext y
    change riemannianEDistOf gW (x n) y ≤ ENNReal.ofReal (r / 4 * rho n) ↔
      dist y (x n) ≤ r / 4 * rho n
    rw [← hWmetric, edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity), dist_comm]
  have hdistP (a b : P.M) : DifferentialGeometry.Geometry.Neck.metricDistance P.metric a b = dist a b := by
    rw [DifferentialGeometry.Geometry.Neck.metricDistance, ← hPmetric, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hdistH (n : ℕ) (a b : W) : DifferentialGeometry.Geometry.Neck.metricDistance (H n) a b = dist a b / rho n := by
    rw [DifferentialGeometry.Geometry.Neck.metricDistance, edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ← hWmetric, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
    dsimp [rho]
    rw [one_div, div_inv_eq_mul, mul_comm]
  apply solution_not_rescaled_cone_limit htau S hS
    (fun a b => by rw [hterminal]; exact hPmetric a b) hsec P.basepoint
    (by rw [hterminal]; exact hscalar) cone
    x C rho hrho hrho0 hbase hr hlower
    (by rwa [← hballP]) hcenter
  · filter_upwards [hcapture] with n hn
    have hc := hn
    change riemannianClosedBallOf (H n) (x n) (r / 4) ⊆
      (C n) '' riemannianClosedBallOf P.metric P.basepoint r at hc
    rwa [hballH, hballP] at hc
  · intro eta heta
    filter_upwards [hdist eta heta] with n hn
    intro a ha b hb
    have hh := hn a (hballP.symm ▸ ha) b (hballP.symm ▸ hb)
    change |DifferentialGeometry.Geometry.Neck.metricDistance (H n) (C n a) (C n b) - DifferentialGeometry.Geometry.Neck.metricDistance P.metric a b| < eta at hh
    rwa [hdistH, hdistP] at hh

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
