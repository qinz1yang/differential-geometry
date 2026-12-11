module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.UniformSpace.HeineCantor
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Parameter
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedRegularity
public import DifferentialGeometry.Geometry.Metric.TimeJets
public import DifferentialGeometry.Analysis.Calculus.TimeJet.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialJetTimeContinuity

public section

set_option autoImplicit false

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end Calculus

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem solution_chartGram_timeJets_contDiffOn_closed
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) (p : M) :
    ∃ V : Set E, IsOpen V ∧ extChartAt I p p ∈ V ∧ V ⊆ (extChartAt I p).target ∧
      ∀ k : ℕ, ∀ i j : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞ (fun q : ℝ × E => iteratedDerivWithin k
          (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric s) p i j q.2) (Icc c b) q.1)
          (Icc c b ×ˢ V) := by
  obtain ⟨V, hV, hpV, hVt, hgram⟩ :=
    solution_chartGram_contDiffOn_closed S hS hac hcb hslab hreg p
  exact ⟨V, hV, hpV, hVt, fun k i j =>
    DifferentialGeometry.Analysis.Calculus.contDiffOn_iteratedDerivWithin_time (uniqueDiffOn_Icc hcb) hV (hgram i j) k⟩

theorem solution_chartGram_mixedJets_contDiffOn_closed
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) (p : M) :
    ∃ V : Set E, IsOpen V ∧ extChartAt I p p ∈ V ∧ V ⊆ (extChartAt I p).target ∧
      ∀ r k : ℕ, ∀ i j : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞ (fun q : ℝ × E => iteratedFDeriv ℝ r
          (fun y => iteratedDerivWithin k
            (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric s) p i j y) (Icc c b) q.1) q.2)
          (Icc c b ×ˢ V) := by
  obtain ⟨V, hV, hpV, hVt, hjets⟩ :=
    solution_chartGram_timeJets_contDiffOn_closed S hS hac hcb hslab hreg p
  exact ⟨V, hV, hpV, hVt, fun r k i j =>
    KappaSolutions.spatial_iteratedFDeriv_contDiffOn
      (G := fun s y => iteratedDerivWithin k
        (fun u => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric u) p i j y) (Icc c b) s)
      hV (hjets k i j) r⟩

theorem solution_chartGram_timeJets_mapCInf_of_time_sequence
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) (p : M) :
    ∃ V : Set E, IsOpen V ∧ extChartAt I p p ∈ V ∧ V ⊆ (extChartAt I p).target ∧
      ∀ tau : ℕ → ℝ, (∀ n, tau n ∈ Icc c b) → ∀ t ∈ Icc c b,
        Tendsto tau atTop (𝓝 t) → ∀ k : ℕ, ∀ i j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts V
            (fun n y => iteratedDerivWithin k
              (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric s) p i j y) (Icc c b) (tau n))
            (fun y => iteratedDerivWithin k
              (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric s) p i j y) (Icc c b) t) := by
  obtain ⟨V, hV, hpV, hVt, htime⟩ :=
    solution_chartGram_timeJets_contDiffOn_closed S hS hac hcb hslab hreg p
  refine ⟨V, hV, hpV, hVt, ?_⟩
  intro tau htau t ht htend k i j
  exact DifferentialGeometry.Analysis.Calculus.MapConvergence.mapCInfConvergenceOnCompacts_of_tendsto_parameter
    (G := fun s y => iteratedDerivWithin k
      (fun u => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric u) p i j y) (Icc c b) s)
    hV (htime k i j) tau htau ht htend

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
