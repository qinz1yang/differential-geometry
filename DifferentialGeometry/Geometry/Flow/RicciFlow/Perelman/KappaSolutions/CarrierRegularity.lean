module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialJetTimeContinuity
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.LocalSmoothConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalAncientConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ScalarCoordinates
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators
public import DifferentialGeometry.Topology.UniformSpace.Evaluation
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

private def scalarJetTrace (J : Coordinates.MetricJet.MatJet E (Module.finrank ℝ E)) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    (Matrix.of J.1)⁻¹ i j * Coordinates.MetricJet.jetRicci (chartModelBasis E) J i j

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem mapCInfConvergence_scalarJetTrace
    (g : ℕ → SmoothRiemannianMetric I M) (g0 : SmoothRiemannianMetric I M)
    (p : M)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), MapCInfConvergenceOnCompacts
      (extChartAt I p).target (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g n) p i j)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g0 p i j)) :
    MapCInfConvergenceOnCompacts (extChartAt I p).target
      (fun n y => scalarJetTrace (jet2 (chartGramPi (I := I) (g n) p) y))
      (fun y => scalarJetTrace (jet2 (chartGramPi (I := I) g0 p) y)) := by
  exact DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.mapCInfConvergence_chartJetOperator g g0 p
    (isOpen_extChartAt_target (I := I) p) (fun _ h => h) hgram
    scalarJetTrace
      (fun J hJ => ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (Coordinates.MetricJet.contDiffAt_jetInvGram hJ i j).mul
          (Coordinates.MetricJet.contDiffAt_jetRicci (chartModelBasis E) hJ i j))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem scalar_eq_scalarJetTrace
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : ℝ) (p : M) {y : E} (hy : y ∈ (extChartAt I p).target) :
    scalarOnE (I := I) p (S.scalar t) y =
      scalarJetTrace (jet2 (chartGramPi (I := I) (S.metric t) p) y) := by
  have hW := isOpen_extChartAt_target (I := I) p
  have hG : ContDiffOn ℝ ∞ (chartGramPi (I := I) (S.metric t) p)
      (extChartAt I p).target :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S.metric t) p i j
  have hGAt := hG.contDiffAt (hW.mem_nhds hy)
  have hGd := hG.fderiv_of_isOpen hW (m := ∞) (by simp)
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ (extChartAt I p).target := hW.mem_nhds hy
  change S.scalar t ((extChartAt I p).symm y) = _
  rw [S.scalar_chartTrace_eq t p hy]
  unfold scalarJetTrace
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [jet2_chartGram_invGram]
  rw [chartRicci_eq_jet (S.metric t) p (hW.interior_eq.symm ▸ hy)
    (hGAt.differentiableAt (by simp))
    (hnear.mono fun z hz =>
      (hG.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
    ((hGd.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp))]

private theorem scalar_mapCInf_of_carrier_time_sequence
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (ht : t ∈ Iic b) (p : M) (τ : ℕ → ℝ) (hτ : ∀ n, τ n ∈ Iic b)
    (hτt : Tendsto τ atTop (𝓝 t)) :
    MapCInfConvergenceOnCompacts (extChartAt I p).target
      (fun n => scalarOnE (I := I) p (S.scalar (τ n)))
      (scalarOnE (I := I) p (S.scalar t)) := by
  have hgram := solution_chartGram_mapCInf_of_carrier_time_sequence S hS
    hcarrier hregular ht p τ hτ hτt
  have h := mapCInfConvergence_scalarJetTrace (fun n => S.metric (τ n))
    (S.metric t) p hgram
  exact h.congr (isOpen_extChartAt_target (I := I) p)
    (fun n y hy => scalar_eq_scalarJetTrace S (τ n) p hy)
    (fun y hy => scalar_eq_scalarJetTrace S t p hy)

theorem solution_chartScalar_jets_continuousOn_carrier
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) (r : ℕ) :
    ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ r
      (scalarOnE (I := I) p (S.scalar q.1)) q.2)
      (Iic b ×ˢ (extChartAt I p).target) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hW := isOpen_extChartAt_target (I := I) p
  have hs (t : ℝ) : ContDiffOn ℝ ∞
      (scalarOnE (I := I) p (S.scalar t)) (extChartAt I p).target :=
    scalarOnE_contDiffOn (I := I) p (scalarSmoothOfSolution (I := I) S t)
  apply Topology.continuousOn_prod_of_uniform_time_sequence_convergence hW (J := Iic b)
    (f := fun t y => iteratedFDeriv ℝ r (scalarOnE (I := I) p (S.scalar t)) y)
  · intro t _ y hy
    exact ((hs t).contDiffAt (hW.mem_nhds hy)).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top) |>.continuousWithinAt
  · intro t ht τ hτ hτt K hK hKW
    have h := scalar_mapCInf_of_carrier_time_sequence S hS hcarrier hregular ht p τ hτ hτt
    exact h.tendstoUniformlyOn_iteratedFDeriv hW hK hKW (fun n => hs (τ n)) (hs t) r

theorem solution_chartScalar_fderiv_continuousOn_carrier
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) :
    ContinuousOn (fun q : ℝ × E => fderiv ℝ
      (scalarOnE (I := I) p (S.scalar q.1)) q.2)
      (Iic b ×ˢ (extChartAt I p).target) := by
  have h := (continuousMultilinearCurryFin1 ℝ E ℝ).continuous.comp_continuousOn
    (solution_chartScalar_jets_continuousOn_carrier S hS hcarrier hregular p 1)
  refine h.congr fun q _ => ?_
  ext v
  simp only [Function.comp_apply, continuousMultilinearCurryFin1_apply,
    iteratedFDeriv_one_apply]
  rfl

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
