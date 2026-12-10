module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.Force
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import all Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Filter MeasureTheory Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear (chartCoordCLM)
open DifferentialGeometry.Geometry.Operator

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem integrableOn_lChartForce_of_spatial_derivatives
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    {J : Set Real}
    (htime : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ J)
    (hreg : ∀ r ∈ Ioo (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hGramFd : ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => Family.Gram.chartGramOp (I := I) (S.family D) p (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hScalFd : ContinuousOn (fun z : Real × E => fderiv Real
      (scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target)) :
    IntegrableOn (lChartForce (I := I) S D T a p u)
      (Icc (0 : Real) L) volume := by
  classical
  let lGramDir : (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) → (p : M) →
      Fin (Module.finrank Real E) → Real × E → E →L[Real] E :=
    fun S p i q =>
      (1 / 2 : Real) •
        (fderiv Real (fun y : E => Family.Gram.chartGramOp (I := I) (S.family D) p (q.1, y)) q.2)
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i)
  let lScalarDir : (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) → (p : M) →
      Fin (Module.finrank Real E) → Real × E → Real :=
    fun S p i q =>
      fderiv Real (scalarOnE (I := I) p (S.scalar q.1)) q.2
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i)
  let tau : Real → Real := fun r ↦ T - (a + r) ^ 2
  let U : Set (Real × E) := J ×ˢ interior (extChartAt I p).target
  have htau : ContinuousOn tau (Icc (0 : Real) L) :=
    continuousOn_const.sub ((continuousOn_const.add continuousOn_id).pow 2)
  have hpair : ContinuousOn (fun r ↦ (tau r, u.toFun r))
      (Icc (0 : Real) L) := htau.prodMk u.continuousOn_toFun
  have hpair_mem : MapsTo (fun r ↦ (tau r, u.toFun r))
      (Icc (0 : Real) L) U := by
    intro r hr
    exact ⟨htime r hr, hchart hr⟩
  let A : Fin (Module.finrank Real E) → Real → E →L[Real] E := fun i r ↦
    lGramDir S p i (tau r, u.toFun r)
  let g : Fin (Module.finrank Real E) → Real → Real := fun i r ↦
    2 * (a + r) ^ 2 * lScalarDir S p i (tau r, u.toFun r)
  have hAcont : ∀ i, ContinuousOn (A i) (Icc (0 : Real) L) := by
    intro i
    have hdir : ContinuousOn
        (fun q ↦ lGramDir S p i q) U :=
      (hGramFd.clm_apply continuousOn_const).const_smul (1 / 2 : Real)
    exact hdir.comp hpair hpair_mem
  have hgcont : ∀ i, ContinuousOn (g i) (Icc (0 : Real) L) := by
    intro i
    have hdir : ContinuousOn
        (fun q ↦ lScalarDir S p i q) U :=
      hScalFd.clm_apply continuousOn_const
    have hcomp : ContinuousOn
        (fun r ↦ lScalarDir S p i (tau r, u.toFun r))
        (Icc (0 : Real) L) :=
      hdir.comp hpair hpair_mem
    exact (continuousOn_const.mul
      ((continuousOn_const.add continuousOn_id).pow 2)).mul hcomp
  have hforce : IntegrableOn
      (fun r ↦ DifferentialGeometry.Analysis.Calculus.Variation.variationalForce
        A g (chartCoordCLM E) r (u.deriv r)) (Icc (0 : Real) L) volume :=
    DifferentialGeometry.Analysis.Calculus.Variation.integrableOn_variationalForce_of_continuousOn
      hL u A g (chartCoordCLM E) hAcont hgcont
  have hcov : IntegrableOn
      (fun r ↦ ∑ i : Fin (Module.finrank Real E),
        (inner Real
            (lGramDir S p i (tau r, u.toFun r) (u.deriv r))
            (u.deriv r) +
          2 * (a + r) ^ 2 *
            lScalarDir S p i (tau r, u.toFun r)) •
          chartCoordCLM E i)
      (Icc (0 : Real) L) volume := by
    with_unfolding_all exact hforce
  have haeReg : ∀ᵐ r ∂volume.restrict (Icc (0 : Real) L), r ∈ Ioo (0 : Real) L := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hpos : IntegrableOn
      (lChartPositionDerivative (I := I) S D T a p u) (Icc (0 : Real) L) volume := by
    refine hcov.congr ?_
    filter_upwards [haeReg] with r hr
    have hx := hchart ⟨hr.1.le, hr.2.le⟩
    have hG := Family.Gram.chartGramOp_spatial_fderiv_eq (S.family D) hS.smoothMetric p (hreg r hr) hx
    have hscalar (i : Fin (Module.finrank Real E)) :
        lScalarDir S p i (tau r, u.toFun r) =
          mvfderiv (I := I) (S.scalar (tau r)) ((extChartAt I p).symm (u.toFun r))
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) p i
              ((extChartAt I p).symm (u.toFun r))) := by
      dsimp only [lScalarDir]
      rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv]
      have hsrc : (extChartAt I p).symm (u.toFun r) ∈ (chartAt H p).source := by
        simpa only [extChartAt_source] using (extChartAt I p).map_target (interior_subset hx)
      have hright := (extChartAt I p).right_inv (interior_subset hx)
      have hf := scalarSmoothOfSolution (I := I) S (tau r)
      rw [mfderiv_chartBasisVecFiber_of_mdifferentiableAt
        (I := I) p (hf.mdifferentiableAt (by simp)) hsrc
          (by simpa only [hright] using hx) i]
      simp only [DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv, hright]
      rfl
    unfold lChartPositionDerivative
    apply Finset.sum_congr rfl
    intro i _
    rw [hscalar i]
    dsimp only [lGramDir]
    rw [hG]
    rfl
  have hadj : Continuous
      (fun A : E →L[Real] Real ↦ A.adjoint (1 : Real)) :=
    (ContinuousLinearMap.adjoint (E := E) (F := Real)).continuous.clm_apply
      continuous_const
  change Integrable (lChartForce (I := I) S D T a p u)
    (volume.restrict (Icc (0 : Real) L))
  refine Integrable.mono' hpos.norm
    (hadj.comp_aestronglyMeasurable hpos.aestronglyMeasurable) ?_
  filter_upwards [] with r
  change ‖(lChartPositionDerivative (I := I) S D T a p u r).adjoint (1 : Real)‖ ≤
    ‖lChartPositionDerivative (I := I) S D T a p u r‖
  simpa using
    (lChartPositionDerivative (I := I) S D T a p u r).adjoint.le_opNorm (1 : Real)

end DifferentialGeometry.RicciFlow.Perelman

end
