module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialJetTimeContinuity
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.LocalSmoothConvergence
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.NhdsWithin

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

section Calculus

end Calculus

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

theorem solution_chartGram_mapCInf_of_carrier_time_sequence {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (ht : t ≤ b) (p : M) (τ : ℕ → ℝ) (hτ : ∀ n, τ n ≤ b)
    (hτt : Tendsto τ atTop (𝓝 t)) (i j : Fin (Module.finrank ℝ E)) :
    MapCInfConvergenceOnCompacts (extChartAt I p).target
      (fun n => chartGramOnE (I := I) (S.base.metric (τ n)) p i j)
      (chartGramOnE (I := I) (S.base.metric t) p i j) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  apply DifferentialGeometry.Analysis.mapCInfConvergenceOnCompacts_of_locally
  intro y hy
  obtain ⟨W, hW, hxW, _hWt, hconv⟩ := solution_chartGram_mapCInf_of_time_tendsto
    S hS hcarrier hregular ht p ((extChartAt I p).symm y) ((extChartAt I p).map_target hy)
  refine ⟨W, hW, ?_, hconv τ hτ hτt i j⟩
  simpa only [(extChartAt I p).right_inv hy] using hxW

theorem solution_chartGram_mapCInf_of_closedWindow_time_sequence {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b t : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (ht : t ∈ Icc c b) (p : M) (τ : ℕ → ℝ) (hτ : ∀ n, τ n ∈ Icc c b)
    (hτt : Tendsto τ atTop (𝓝 t)) (i j : Fin (Module.finrank ℝ E)) :
    MapCInfConvergenceOnCompacts (extChartAt I p).target
      (fun n => chartGramOnE (I := I) (S.base.metric (τ n)) p i j)
      (chartGramOnE (I := I) (S.base.metric t) p i j) := by
  rcases ht.2.lt_or_eq with htb | htb
  · intro K hK hKt m
    apply mapCPConvergenceOn_of_tendstoUniformlyOn (isOpen_extChartAt_target p) hKt
      (fun n => (chartGramOnE_contDiffOn (I := I) (S.base.metric (τ n)) p i j).of_le
        (by exact_mod_cast le_top))
      ((chartGramOnE_contDiffOn (I := I) (S.base.metric t) p i j).of_le
        (by exact_mod_cast le_top))
    intro r _hr
    exact (solution_chartGram_jets_tendsto_regular S hS
      (hregular ⟨hac.trans_le ht.1, htb⟩) p hK hKt r i j).seq_tendstoUniformlyOn τ hτt
  · subst t
    let : ProperSpace E := FiniteDimensional.proper ℝ E
    apply DifferentialGeometry.Analysis.mapCInfConvergenceOnCompacts_of_locally
    intro y hy
    obtain ⟨W, hW, hyW, hWt, htime⟩ := solution_chartGram_jets_tendsto_terminal_at_chart_point
      S hS (hac.trans hcb) hslab hregular p ((extChartAt I p).symm y)
      ((extChartAt I p).map_target hy)
    refine ⟨W, hW, ?_, ?_⟩
    · simpa only [(extChartAt I p).right_inv hy] using hyW
    · intro K hK hKW m
      apply mapCPConvergenceOn_of_tendstoUniformlyOn hW hKW
        (fun n => ((chartGramOnE_contDiffOn (I := I) (S.base.metric (τ n)) p i j).mono hWt).of_le
          (by exact_mod_cast le_top))
        (((chartGramOnE_contDiffOn (I := I) (S.base.metric b) p i j).mono hWt).of_le
          (by exact_mod_cast le_top))
      intro r _hr
      have hu : TendstoUniformlyOn (fun s => iteratedFDeriv ℝ r
          (chartGramOnE (I := I) (S.base.metric s) p i j))
          (iteratedFDeriv ℝ r (chartGramOnE (I := I) (S.base.metric b) p i j))
          (𝓝[Iic b] b) K := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        rw [← Iio_insert, nhdsWithin_insert, eventually_sup, eventually_pure]
        constructor
        · exact fun z _hz => by simpa only [dist_self] using hε
        · exact (Metric.tendstoUniformlyOn_iff.mp ((htime r i j).mono hKW)) ε hε
      exact hu.seq_tendstoUniformlyOn τ
        (tendsto_nhdsWithin_iff.mpr ⟨hτt, Filter.Eventually.of_forall (fun n => (hτ n).2)⟩)

end Geometry
end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
