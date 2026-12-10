module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
public import DifferentialGeometry.Geometry.Operator.Family.Gram.Smoothness
public import DifferentialGeometry.Analysis.Calculus.Variation.Force

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Filter MeasureTheory Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear (chartCoordCLM)

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

noncomputable def lGramDir
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (p : M)
    (i : Fin (Module.finrank Real E)) (q : Real × E) : E →L[Real] E :=
  (1 / 2 : Real) •
    (fderiv Real (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p) q) (0, DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i)

noncomputable def lScalarDir
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (p : M)
    (i : Fin (Module.finrank Real E)) (q : Real × E) : Real :=
  let x := (extChartAt I p).symm q.2
  mvfderiv (I := I) (S.scalar q.1) x
    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) p i x)

noncomputable def lChartPositionDerivative
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (r : Real) : E →L[Real] Real :=
  ∑ i : Fin (Module.finrank Real E),
    (inner Real
        (lGramDir (I := I) S D p i
          (T - (a + r) ^ 2, u.toFun r) (u.deriv r))
        (u.deriv r) +
      2 * (a + r) ^ 2 *
        lScalarDir (I := I) S p i
          (T - (a + r) ^ 2, u.toFun r)) •
      chartCoordCLM E i

noncomputable def lChartForce
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (r : Real) : E :=
  (lChartPositionDerivative (I := I) S D T a p u r).adjoint 1

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
theorem inner_lChartForce
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (r : Real) (v : E) :
    inner Real (lChartForce (I := I) S D T a p u r) v =
      lChartPositionDerivative (I := I) S D T a p u r v := by
  rw [lChartForce, ContinuousLinearMap.adjoint_inner_left]
  rw [real_inner_eq_re_inner, RCLike.inner_apply]
  simp

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem integrableOn_lChartForce
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    (hreg : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target)) :
    IntegrableOn (lChartForce (I := I) S D T a p u)
      (Icc (0 : Real) L) volume := by
  classical
  let tau : Real → Real := fun r ↦ T - (a + r) ^ 2
  let U : Set (Real × E) := D.regular ×ˢ interior (extChartAt I p).target
  have htau : ContinuousOn tau (Icc (0 : Real) L) :=
    continuousOn_const.sub ((continuousOn_const.add continuousOn_id).pow 2)
  have hpair : ContinuousOn (fun r ↦ (tau r, u.toFun r))
      (Icc (0 : Real) L) := htau.prodMk u.continuousOn_toFun
  have hpair_mem : MapsTo (fun r ↦ (tau r, u.toFun r))
      (Icc (0 : Real) L) U := by
    intro r hr
    exact ⟨hreg r hr, hchart hr⟩
  have hGram : ContDiffOn Real ∞
      (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p) U := by
    simpa only [U] using DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_smooth (I := I) hS.smoothMetric p
      (K := interior (extChartAt I p).target) Subset.rfl
  have hGramFd : ContinuousOn
      (fderiv Real (DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (I := I) (S.family D) p)) U :=
    hGram.continuousOn_fderiv_of_isOpen (D.regular_isOpen.prod isOpen_interior) (by simp)
  let A : Fin (Module.finrank Real E) → Real → E →L[Real] E := fun i r ↦
    lGramDir (I := I) S D p i (tau r, u.toFun r)
  let g : Fin (Module.finrank Real E) → Real → Real := fun i r ↦
    2 * (a + r) ^ 2 * lScalarDir (I := I) S p i (tau r, u.toFun r)
  have hAcont : ∀ i, ContinuousOn (A i) (Icc (0 : Real) L) := by
    intro i
    have hdir : ContinuousOn
        (fun q ↦ lGramDir (I := I) S D p i q) U :=
      (hGramFd.clm_apply continuousOn_const).const_smul (1 / 2 : Real)
    exact hdir.comp hpair hpair_mem
  have hgcont : ∀ i, ContinuousOn (g i) (Icc (0 : Real) L) := by
    intro i
    have hsmooth : ContDiffOn Real ∞
        (fun q : Real × E ↦ lScalarDir (I := I) S p i q) U := by
      with_unfolding_all exact chartScalarDeriv (I := I) S hS p i
    have hcomp : ContinuousOn
        (fun r ↦ lScalarDir (I := I) S p i (tau r, u.toFun r))
        (Icc (0 : Real) L) :=
      hsmooth.continuousOn.comp hpair hpair_mem
    exact (continuousOn_const.mul
      ((continuousOn_const.add continuousOn_id).pow 2)).mul hcomp
  have hforce : IntegrableOn
      (fun r ↦ DifferentialGeometry.Analysis.Calculus.Variation.variationalForce
        A g (chartCoordCLM E) r (u.deriv r)) (Icc (0 : Real) L) volume :=
    DifferentialGeometry.Analysis.Calculus.Variation.integrableOn_variationalForce_of_continuousOn
      hL u A g (chartCoordCLM E) hAcont hgcont
  have hpos : IntegrableOn
      (lChartPositionDerivative (I := I) S D T a p u) (Icc (0 : Real) L) volume := by
    with_unfolding_all exact hforce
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
