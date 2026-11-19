module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalSmoothConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators
public import DifferentialGeometry.Geometry.Connection.Convergence.CovariantDerivativeLimit
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

section
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood
open _root_.Bundle Filter Set DifferentialGeometry.Analysis DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

private theorem solution_chartChristoffel_jets_continuousWithinAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (ht : t ≤ b) (p : M) {y : E} (hy : y ∈ (extChartAt I p).target)
    (i j k : Fin (Module.finrank ℝ E)) (r : ℕ) :
    ContinuousWithinAt
      (fun s => iteratedFDeriv ℝ r (chartChristoffel (I := I) (S.base.metric s) p i j k) y)
      (Iic b) t := by
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ (s := Iic b) (x := t) ht]
  apply tendsto_iff_seq_tendsto.mpr
  intro τ hτ
  have hτt : Tendsto (fun n => (τ n).val) atTop (𝓝 t) :=
    continuous_subtype_val.continuousAt.tendsto.comp hτ
  have hW := isOpen_extChartAt_target (I := I) p
  have hgram := solution_chartGram_mapCInf_of_carrier_time_sequence S hS
    hcarrier hregular ht p (fun n => (τ n).val) (fun n => (τ n).property) hτt
  have hchr := mapCInfConvergence_chartChristoffel_of_gram
    (fun n => S.base.metric (τ n).val) (S.base.metric t) p hW (fun _ hx => hx) hgram i j k
  have hs (s : ℝ) : ContDiffOn ℝ ∞
      (chartChristoffel (I := I) (S.base.metric s) p i j k) (extChartAt I p).target := by
    simpa only [hW.interior_eq] using
      chartChristoffel_contDiffOn_interior (I := I) (S.base.metric s) p i j k
  exact (MapCInfConvergenceOnCompacts.tendstoUniformlyOn_iteratedFDeriv hW isCompact_singleton
    (singleton_subset_iff.mpr hy) hchr (fun n => hs (τ n).val) (hs t) r).tendsto_at
      (mem_singleton y)

private theorem solution_chartChristoffel_continuousWithinAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (ht : t ≤ b) (p : M) {y : E} (hy : y ∈ (extChartAt I p).target)
    (i j k : Fin (Module.finrank ℝ E)) :
    ContinuousWithinAt (fun s => chartChristoffel (I := I) (S.base.metric s) p i j k y)
      (Iic b) t := by
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ (s := Iic b) (x := t) ht]
  apply tendsto_iff_seq_tendsto.mpr
  intro τ hτ
  have hτt : Tendsto (fun n => (τ n).val) atTop (𝓝 t) :=
    continuous_subtype_val.continuousAt.tendsto.comp hτ
  have hgram := solution_chartGram_mapCInf_of_carrier_time_sequence S hS
    hcarrier hregular ht p (fun n => (τ n).val) (fun n => (τ n).property) hτt
  have hchr := mapCInfConvergence_chartChristoffel_of_gram
    (fun n => S.base.metric (τ n).val) (S.base.metric t) p
    (isOpen_extChartAt_target (I := I) p) (fun _ hx => hx) hgram i j k
  exact (tendstoUniformlyOn_of_cPConvergence
    (hchr {y} isCompact_singleton (singleton_subset_iff.mpr hy) 0)).tendsto_at
      (mem_singleton y)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end

section
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

theorem solution_leviCivita_continuousWithinAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (ht : t ≤ b) (σ : (x : M) → TangentSpace I x) (x : M)
    (hσ : MDifferentiableAt I (I.tangent) (fun y => TotalSpace.mk' E y (σ y)) x)
    (Y : TangentSpace I x) :
    ContinuousWithinAt
      (fun s => leviCivitaConnection (I := I) (S.base.metric s) σ x Y)
      (Iic b) t := by
  have hx := self_mem_chartLeviCivitaGoodSet (I := I) x
  have hcorr : ContinuousWithinAt
      (fun s => christoffelCorrection (I := I) (S.base.metric s) x x
        (chartESectionRepr (I := I) x σ x) Y) (Iic b) t := by
    simp_rw [christoffelCorrection_apply]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      tendsto_finsetSum _ fun k _ => ?_
    exact (continuousWithinAt_const.mul
      (solution_chartChristoffel_continuousWithinAt S hS hcarrier hregular ht x
        (mem_extChartAt_target x) i j k)).smul continuousWithinAt_const
  have heq (s : ℝ) :
      leviCivitaConnection (I := I) (S.base.metric s) σ x Y =
        trivFromE (I := I) x x
          (fderiv ℝ (chartESectionRepr (I := I) x σ ∘ (extChartAt I x).symm)
              (extChartAt I x x) (trivToE (I := I) x x Y) +
            christoffelCorrection (I := I) (S.base.metric s) x x
              (chartESectionRepr (I := I) x σ x) Y) := by
    rw [leviCivitaConnection_chart_apply (S.base.metric s) x hx hσ Y,
      chartLeviCivita_apply (S.base.metric s) x σ hx Y]
  simp_rw [heq]
  exact (trivFromE (I := I) x x).continuous.continuousAt.comp_continuousWithinAt
    (continuousWithinAt_const.add hcorr)

private theorem solution_leviCivita_mem_at_terminal
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (hab : a < b) (K : (x : M) → Submodule ℝ (TangentSpace I x))
    (σ : (x : M) → TangentSpace I x) (x : M)
    (hσ : MDifferentiableAt I (I.tangent) (fun y => TotalSpace.mk' E y (σ y)) x)
    (Y : TangentSpace I x)
    (hmem : ∀ s ∈ Ioo a b,
      leviCivitaConnection (I := I) (S.base.metric s) σ x Y ∈ K x) :
    leviCivitaConnection (I := I) (S.base.metric b) σ x Y ∈ K x := by
  exact covariantDerivative_mem_at_left_endpoint
    (fun s => leviCivitaConnection (I := I) (S.base.metric s)) K hab σ x Y
    ((solution_leviCivita_continuousWithinAt S hS hcarrier hregular le_rfl σ x hσ Y).mono
      Iio_subset_Iic_self) hmem

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end
