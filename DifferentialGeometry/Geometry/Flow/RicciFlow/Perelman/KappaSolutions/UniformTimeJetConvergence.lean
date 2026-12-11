module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeJetConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialJetTimeContinuity
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.LocalSmoothConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalAncientConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.UniformParameter
public import DifferentialGeometry.Geometry.Metric.Convergence.TensorNorm
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.UniformJets
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Push
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Sequences

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Analysis.Calculus.MapConvergence DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Coordinates.Frame

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem solution_chartGram_mapCInf_of_closed_time_sequence {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b t : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (ht : t ∈ Icc c b) (p : M) (τ : ℕ → ℝ) (hτ : ∀ n, τ n ∈ Icc c b)
    (hτt : Tendsto τ atTop (𝓝 t)) (i j : Fin (Module.finrank ℝ E)) :
    MapCInfConvergenceOnCompacts (extChartAt I p).target
      (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric (τ n)) p i j)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric t) p i j) := by
  exact mapCInfConvergenceOnCompacts_of_continuous_spatial_jets
    (isOpen_extChartAt_target (I := I) p)
    (fun t _ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S.metric t) p i j)
    (fun r => Evolution.Metric.solution_chartGram_jets_continuousOn_closed
      S hS hac hcb hslab hreg p r i j) τ hτ ht hτt

theorem uniform_ordinary_metric_jets_on_compact_time {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : ∀ n, IsSolutionOn (S n) D)
    (S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS₀ : IsSolutionOn S₀ D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Iic b) (p : M)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), ∀ K : Set E, IsCompact K → K ⊆ U →
      ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((S n).metric t) p i j) y -
          iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric t) p i j) y‖ ≤ ε)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q
            (fun s => metricTensorField ((S n).metric s) ((extChartAt I p).symm z)) (Iic b) t)
            (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y -
        iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q
            (fun s => metricTensorField (S₀.metric s) ((extChartAt I p).symm z)) (Iic b) t)
            (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y‖ ≤ ε := by
  let F (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (y : E) : ℝ :=
    (iteratedDerivWithin q
      (fun s => metricTensorField (T.metric s) ((extChartAt I p).symm y)) (Iic b) t)
      (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y))
  have hmodelGram (τ : ℕ → ℝ) (hτ : ∀ n, τ n ∈ J) (t : ℝ) (ht : t ∈ J)
      (htend : Tendsto τ atTop (𝓝 t)) (i j : Fin (Module.finrank ℝ E)) :
      MapCInfConvergenceOnCompacts U
        (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric (τ n)) p i j)
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric t) p i j) := by
    intro Q hQ hQU m
    exact solution_chartGram_mapCInf_of_carrier_time_sequence S₀ hS₀ hcarrier hregular
      (hJb ht) p τ (fun n => hJb (hτ n)) htend i j Q hQ (hQU.trans hUt) m
  apply uniform_spatial_jets_of_sequential_convergence hU hJ.isSeqCompact
    (fun n => F (S n)) (F S₀)
    (fun n t ht => Compactness.Metric.ordinary_metric_time_jet_components_contDiffOn (S n) (hS n)
      hcarrier hregular (hJb ht) q p hUt slots)
    (fun t ht => Compactness.Metric.ordinary_metric_time_jet_components_contDiffOn S₀ hS₀
      hcarrier hregular (hJb ht) q p hUt slots) (K := K) (r := r)
  · intro θ hθ τ hτ t ht htend
    have hsourceGram (i j : Fin (Module.finrank ℝ E)) : MapCInfConvergenceOnCompacts U
        (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((S (θ n)).metric (τ n)) p i j)
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric t) p i j) :=
      mapCInfConvergenceOnCompacts_of_uniform_spatial_jets hU
        (fun n t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((S n).metric t) p i j)
        (fun t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric t) p i j)
        (fun n t _ => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) ((S n).metric t) p i j).mono hUt)
        (fun t _ => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S₀.metric t) p i j).mono hUt)
        (hgram i j) θ hθ τ hτ ht (hmodelGram τ hτ t ht htend i j)
    exact Compactness.Metric.ordinary_metric_time_jet_components_mapCInf_of_gram
      (fun n => S (θ n)) (fun n => hS (θ n)) S₀ hS₀
      hcarrier hregular hcarrier hregular τ (fun n => hJb (hτ n)) t (hJb ht)
      p hU hUt hsourceGram q slots
  · intro τ hτ t ht htend
    exact Compactness.Metric.ordinary_metric_time_jet_components_mapCInf_of_gram
      (fun _ => S₀) (fun _ => hS₀) S₀ hS₀
      hcarrier hregular hcarrier hregular τ (fun n => hJb (hτ n)) t (hJb ht)
      p hU hUt (hmodelGram τ hτ t ht htend) q slots
  · exact hK
  · exact hKU

theorem uniform_ordinary_metric_jets_on_compact_time_of_closed_interval {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : ∀ n, IsSolutionOn (S n) D)
    (S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS₀ : IsSolutionOn S₀ D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hregular : Ioo a b ⊆ D.regular)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b) (p : M)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), ∀ K : Set E, IsCompact K → K ⊆ U →
      ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((S n).metric t) p i j) y -
          iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric t) p i j) y‖ ≤ ε)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q
            (fun s => metricTensorField ((S n).metric s) ((extChartAt I p).symm z)) (Icc c b) t)
            (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y -
        iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q
            (fun s => metricTensorField (S₀.metric s) ((extChartAt I p).symm z)) (Icc c b) t)
            (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y‖ ≤ ε := by
  let F (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (y : E) : ℝ :=
    (iteratedDerivWithin q
      (fun s => metricTensorField (T.metric s) ((extChartAt I p).symm y)) (Icc c b) t)
      (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y))
  have hmodelGram (τ : ℕ → ℝ) (hτ : ∀ n, τ n ∈ J) (t : ℝ) (ht : t ∈ J)
      (htend : Tendsto τ atTop (𝓝 t)) (i j : Fin (Module.finrank ℝ E)) :
      MapCInfConvergenceOnCompacts U
        (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric (τ n)) p i j)
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric t) p i j) := by
    intro Q hQ hQU m
    exact solution_chartGram_mapCInf_of_closed_time_sequence S₀ hS₀ hac hcb (by rw [hcarrier]) hregular
      (hJb ht) p τ (fun n => hJb (hτ n)) htend i j Q hQ (hQU.trans hUt) m
  apply uniform_spatial_jets_of_sequential_convergence hU hJ.isSeqCompact
    (fun n => F (S n)) (F S₀)
    (fun n t ht => Compactness.Metric.ordinary_metric_time_jet_components_contDiffOn_of_closed_interval (S n) (hS n)
      hac hcb hcarrier hregular (hJb ht) q p hUt slots)
    (fun t ht => Compactness.Metric.ordinary_metric_time_jet_components_contDiffOn_of_closed_interval S₀ hS₀
      hac hcb hcarrier hregular (hJb ht) q p hUt slots) (K := K) (r := r)
  · intro θ hθ τ hτ t ht htend
    have hsourceGram (i j : Fin (Module.finrank ℝ E)) : MapCInfConvergenceOnCompacts U
        (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((S (θ n)).metric (τ n)) p i j)
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric t) p i j) :=
      mapCInfConvergenceOnCompacts_of_uniform_spatial_jets hU
        (fun n t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((S n).metric t) p i j)
        (fun t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric t) p i j)
        (fun n t _ => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) ((S n).metric t) p i j).mono hUt)
        (fun t _ => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S₀.metric t) p i j).mono hUt)
        (hgram i j) θ hθ τ hτ ht (hmodelGram τ hτ t ht htend i j)
    exact Compactness.Metric.ordinary_metric_time_jet_components_mapCInf_of_gram_on_closed_interval
      (fun n => S (θ n)) (fun n => hS (θ n)) S₀ hS₀
      hac hcb hac hcb hcarrier hregular hcarrier hregular τ (fun n => hJb (hτ n)) t (hJb ht)
      p hU hUt hsourceGram q slots
  · intro τ hτ t ht htend
    exact Compactness.Metric.ordinary_metric_time_jet_components_mapCInf_of_gram_on_closed_interval
      (fun _ => S₀) (fun _ => hS₀) S₀ hS₀
      hac hcb hac hcb hcarrier hregular hcarrier hregular τ (fun n => hJb (hτ n)) t (hJb ht)
      p hU hUt (hmodelGram τ hτ t ht htend) q slots
  · exact hK
  · exact hKU

theorem uniform_ordinary_metric_jets_of_metric_convergence_on_closed_interval {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : ∀ n, IsSolutionOn (S n) D)
    (S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS₀ : IsSolutionOn S₀ D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hregular : Ioo a b ⊆ D.regular)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b) (p : M)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r ((S n).metric t) (S₀.metric t) R < epsilon)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q
            (fun s => metricTensorField ((S n).metric s) ((extChartAt I p).symm z)) (Icc c b) t)
            (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y -
        iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q
            (fun s => metricTensorField (S₀.metric s) ((extChartAt I p).symm z)) (Icc c b) t)
            (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y‖ ≤ ε := by
  apply uniform_ordinary_metric_jets_on_compact_time_of_closed_interval S hS S₀ hS₀
    hac hcb hcarrier hregular hJ hJb p hU hUt _ hK hKU r q slots
  intro i j Q hQ hQU r epsilon hepsilon
  exact DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.chartGram_jets_uniform_of_metric_convergence (fun n => (S n).metric) S₀.metric
    R hconv p i j hQ (hQU.trans hUt) r hepsilon

theorem uniform_chartInvGram_jets_of_metric_convergence_on_closed_interval
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (R : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (g n t) (S.metric t) R < epsilon)
    (p : M) (i j : Fin (Module.finrank ℝ E))
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) (r : ℕ) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (chartInvGramOnE (I := I) (g n t) p i j) y -
        iteratedFDeriv ℝ r (chartInvGramOnE (I := I) (S.metric t) p i j) y‖ ≤ epsilon := by
  apply DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.uniform_spatial_jets_chartInvGram_of_gram hJ.isSeqCompact g S.metric p
    (isOpen_extChartAt_target (I := I) p) Subset.rfl _ _ i j hK hKt r
  · intro i j Q hQ hQt r epsilon hepsilon
    exact DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.chartGram_jets_uniform_of_metric_convergence g S.metric R hconv
      p i j hQ hQt r hepsilon
  · intro i j r
    exact (Evolution.Metric.solution_chartGram_jets_continuousOn_closed
      S hS hac hcb hslab hreg p r i j).mono (prod_mono_left hJb)

omit [NeZero (Module.finrank ℝ E)] in
theorem uniform_chartChristoffel_jets_of_metric_convergence_on_closed_interval
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (R : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (g n t) (S.metric t) R < epsilon)
    (p : M) (i j k : Fin (Module.finrank ℝ E))
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) (r : ℕ) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g n t) p i j k) y -
        iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric t) p i j k) y‖ ≤ epsilon := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  apply DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.uniform_spatial_jets_chartChristoffel_of_gram hJ.isSeqCompact g S.metric p
    (isOpen_extChartAt_target (I := I) p) Subset.rfl _ _ i j k hK hKt r
  · intro i j Q hQ hQt r epsilon hepsilon
    exact DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.chartGram_jets_uniform_of_metric_convergence g S.metric R hconv
      p i j hQ hQt r hepsilon
  · intro i j r
    exact (Evolution.Metric.solution_chartGram_jets_continuousOn_closed
      S hS hac hcb hslab hreg p r i j).mono (prod_mono_left hJb)

theorem uniform_metricScalar_jets_of_metric_convergence_on_closed_interval
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (R : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (g n t) (S.metric t) R < epsilon)
    (p : M)
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) (r : ℕ) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z => metricScalarAt (g n t) ((extChartAt I p).symm z)) y -
        iteratedFDeriv ℝ r
          (fun z => metricScalarAt (S.metric t) ((extChartAt I p).symm z)) y‖ ≤ epsilon := by
  apply DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.uniform_spatial_jets_metricScalar_of_gram hJ.isSeqCompact g S.metric p
    (isOpen_extChartAt_target (I := I) p) Subset.rfl _ _ hK hKt r
  · intro i j Q hQ hQt r epsilon hepsilon
    exact DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.chartGram_jets_uniform_of_metric_convergence g S.metric R hconv
      p i j hQ hQt r hepsilon
  · intro i j r
    exact (Evolution.Metric.solution_chartGram_jets_continuousOn_closed
      S hS hac hcb hslab hreg p r i j).mono (prod_mono_left hJb)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartInvGram_locally_uniform_of_metric_convergence
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (R : SmoothRiemannianMetric I M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (g n t) (S.metric t) R < epsilon)
    (p : M) (i j : Fin (Module.finrank ℝ E)) :
    TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E) => chartInvGramOnE (I := I) (g n z.1) p i j z.2)
      (fun z => chartInvGramOnE (I := I) (S.metric z.1) p i j z.2) atTop
      (Ioo c b ×ˢ (extChartAt I p).target) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) p))).mpr
  intro Q hQt hQ
  have hK : IsCompact (Prod.snd '' Q) := hQ.image continuous_snd
  have hKt : Prod.snd '' Q ⊆ (extChartAt I p).target := by
    rintro y ⟨z, hz, rfl⟩
    exact (hQt hz).2
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  obtain ⟨N, hN⟩ := uniform_chartInvGram_jets_of_metric_convergence_on_closed_interval
    S hS hac hcb hslab hreg g R isCompact_Icc Subset.rfl hconv p i j hK hKt 0
      (epsilon / 2) (half_pos hepsilon)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro z hz
  have hh := hN n hn z.1 ⟨(hQt hz).1.1.le, (hQt hz).1.2.le⟩ z.2 ⟨z, hz, rfl⟩
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] at hh
  rw [dist_comm, dist_eq_norm]
  exact hh.trans_lt (half_lt_self hepsilon)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffel_locally_uniform_of_metric_convergence
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (R : SmoothRiemannianMetric I M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (g n t) (S.metric t) R < epsilon)
    (p : M) (i j k : Fin (Module.finrank ℝ E)) :
    TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E) => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g n z.1) p i j k z.2)
      (fun z => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric z.1) p i j k z.2) atTop
      (Ioo c b ×ˢ (extChartAt I p).target) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) p))).mpr
  intro Q hQt hQ
  have hK : IsCompact (Prod.snd '' Q) := hQ.image continuous_snd
  have hKt : Prod.snd '' Q ⊆ (extChartAt I p).target := by
    rintro y ⟨z, hz, rfl⟩
    exact (hQt hz).2
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  obtain ⟨N, hN⟩ := uniform_chartChristoffel_jets_of_metric_convergence_on_closed_interval
    S hS hac hcb hslab hreg g R isCompact_Icc Subset.rfl hconv p i j k hK hKt 0
      (epsilon / 2) (half_pos hepsilon)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro z hz
  have hh := hN n hn z.1 ⟨(hQt hz).1.1.le, (hQt hz).1.2.le⟩ z.2 ⟨z, hz, rfl⟩
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] at hh
  rw [dist_comm, dist_eq_norm]
  exact hh.trans_lt (half_lt_self hepsilon)

end Geometry
end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section UniformTensorNorm
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Analysis.Calculus.MapConvergence DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Coordinates.Frame

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem uniform_tensor02_covariant_norm_of_time_convergence
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsCompact J)
    (hcontinuity : ∀ p : M, ∀ τ : ℕ → ℝ, (∀ n, τ n ∈ J) →
      ∀ t ∈ J, Tendsto τ atTop (𝓝 t) → ∀ i j : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E,
      MapCInfConvergenceOnCompacts (extChartAt I p).target
        (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g (τ n)) p i j)
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g t) p i j))
    (A : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2) (p : M)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (hcoord : ∀ slots : Fin 2 → DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E,
      ∀ K : Set E, IsCompact K → K ⊆ U → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ r (fun z => A n t ((extChartAt I p).symm z)
          (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y‖ ≤ ε)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (a : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a (A n t) (g t) (g t)
        ((extChartAt I p).symm y) ≤ ε := by
  classical
  intro ε hε
  by_contra hbad
  push Not at hbad
  choose k hk τ hτ y hy hbad using hbad
  have hkTop : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨w, hw, σ, hσ, hlim⟩ := (hJ.prod hK).tendsto_subseq
    (x := fun n => (τ n, y n)) (fun n => ⟨hτ n, hy n⟩)
  have htime : Tendsto (fun n => τ (σ n)) atTop (𝓝 w.1) := by
    simpa only [Function.comp_def] using (continuous_fst.tendsto w).comp hlim
  have hspace : Tendsto (fun n => y (σ n)) atTop (𝓝 w.2) := by
    simpa only [Function.comp_def] using (continuous_snd.tendsto w).comp hlim
  have hindex : Tendsto (fun n => k (σ n)) atTop atTop := hkTop.comp hσ.tendsto_atTop
  have hgram (i j : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E) : MapCInfConvergenceOnCompacts U
      (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g (τ (σ n))) p i j)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g w.1) p i j) := by
    intro Q hQ hQU m
    exact hcontinuity p (fun n => τ (σ n)) (fun n => hτ (σ n))
      w.1 hw.1 htime i j Q hQ (hQU.trans hUt) m
  have hA (slots : Fin 2 → DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E) : MapCInfConvergenceOnCompacts U
      (fun n z => A (k (σ n)) (τ (σ n)) ((extChartAt I p).symm z)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z)))
      (fun _ => 0) :=
    Analysis.mapCInfConvergence_zero_of_uniform_sampled_jets hU
      (fun n t z => A n t ((extChartAt I p).symm z)
        (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z)))
      (fun n t _ => Tensor.tensor_field_chart_components_contDiffOn (A n t) p hUt slots)
      (hcoord slots) (fun n => k (σ n)) hindex (fun n => τ (σ n)) (fun n => hτ (σ n))
  have hn := Geometry.Metric.Convergence.tensor02_covariant_norm_tendsto_zero_of_smooth_chart_convergence
    (fun n => g (τ (σ n))) (g w.1)
    (fun n => A (k (σ n)) (τ (σ n))) p hU hUt hgram hA hK hKU
    (fun n => y (σ n)) (fun n => hy (σ n)) hw.2 hspace a
  obtain ⟨n, hsmall⟩ := (hn.eventually (Iio_mem_nhds hε)).exists
  exact (not_lt_of_ge hsmall.le) (hbad (σ n))

theorem uniform_tensor02_covariant_norm_on_compact_time {D : Analysis.TimeInterval.RealTimeInterval}
    (L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hL : IsSolutionOn L D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Iic b)
    (A : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2) (p : M)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (hcoord : ∀ slots : Fin 2 → DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E,
      ∀ K : Set E, IsCompact K → K ⊆ U → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ r (fun z => A n t ((extChartAt I p).symm z)
          (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y‖ ≤ ε)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (a : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a (A n t) (L.metric t) (L.metric t)
        ((extChartAt I p).symm y) ≤ ε := by
  apply uniform_tensor02_covariant_norm_of_time_convergence L.metric hJ _
    A p hU hUt hcoord hK hKU a
  intro z τ hτ t ht hτt i j Q hQ hQt m
  exact solution_chartGram_mapCInf_of_carrier_time_sequence L hL hcarrier hregular
    (hJb ht) z τ (fun n => hJb (hτ n)) hτt i j Q hQ hQt m

omit [BoundarylessManifold I M] in
theorem uniform_tensor02_covariant_norm_on_compact_time_of_closed_interval {D : Analysis.TimeInterval.RealTimeInterval}
    (L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hL : IsSolutionOn L D)
    {d c b : ℝ} (hdc : d < c) (hcb : c < b)
    (hslab : Icc d b ⊆ D.carrier) (hregular : Ioo d b ⊆ D.regular)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b)
    (A : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2) (p : M)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (hcoord : ∀ slots : Fin 2 → DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E,
      ∀ K : Set E, IsCompact K → K ⊆ U → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ r (fun z => A n t ((extChartAt I p).symm z)
          (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y‖ ≤ ε)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (a : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a (A n t) (L.metric t) (L.metric t)
        ((extChartAt I p).symm y) ≤ ε := by
  apply uniform_tensor02_covariant_norm_of_time_convergence L.metric hJ _
    A p hU hUt hcoord hK hKU a
  intro z τ hτ t ht hτt i j
  exact solution_chartGram_mapCInf_of_closed_time_sequence L hL hdc hcb hslab hregular
    (hJb ht) z τ (fun n => hJb (hτ n)) hτt i j

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end UniformTensorNorm
