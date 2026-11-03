module

public import Mathlib.Topology.UniformSpace.UniformApproximation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalSmoothConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators
public import DifferentialGeometry.Topology.Uniform.Evaluation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood.FiniteHorn
open _root_.Bundle Filter Set
open DifferentialGeometry.Analysis DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

theorem solution_chartChristoffel_jets_continuousOn_carrier
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) (i j k : Fin (Module.finrank ℝ E)) (r : ℕ) :
    ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ r
      (chartChristoffel (I := I) (S.base.metric q.1) p i j k) q.2)
      (Iic b ×ˢ (extChartAt I p).target) := by
  have hW := isOpen_extChartAt_target (I := I) p
  have hs (t : ℝ) : ContDiffOn ℝ ∞
      (chartChristoffel (I := I) (S.base.metric t) p i j k) (extChartAt I p).target := by
    simpa only [hW.interior_eq] using
      chartChristoffel_contDiffOn_interior (I := I) (S.base.metric t) p i j k
  apply Topology.continuousOn_prod_of_uniform_time_sequence_convergence hW (J := Iic b)
    (f := fun t y => iteratedFDeriv ℝ r
      (chartChristoffel (I := I) (S.base.metric t) p i j k) y)
  · intro t _ y hy
    exact ((hs t).contDiffAt (hW.mem_nhds hy)).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top) |>.continuousWithinAt
  · intro t ht τ hτ hτt K hK hKW
    have hgram := solution_chartGram_mapCInf_of_carrier_time_sequence S hS
      hcarrier hregular ht p τ hτ hτt
    have hchr := mapCInfConvergence_chartChristoffel_of_gram
      (fun n => S.base.metric (τ n)) (S.base.metric t) p hW (fun _ hx => hx) hgram i j k
    exact MapCInfConvergenceOnCompacts.tendstoUniformlyOn_iteratedFDeriv hW hK hKW hchr
      (fun n => hs (τ n)) (hs t) r

theorem exists_uniform_chartChristoffel_jet_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) (K : Set E) (hK : IsCompact K) (hKW : K ⊆ (extChartAt I p).target)
    (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ y ∈ K,
      ∀ i j k : Fin (Module.finrank ℝ E),
        ‖iteratedFDeriv ℝ r (chartChristoffel (I := I) (S.base.metric t) p i j k) y‖ ≤ C := by
  let F := fun q : ℝ × E => fun i j k : Fin (Module.finrank ℝ E) =>
    iteratedFDeriv ℝ r (chartChristoffel (I := I) (S.base.metric q.1) p i j k) q.2
  have hF : ContinuousOn F (Icc a b ×ˢ K) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    apply continuousOn_pi.mpr
    intro k
    exact (solution_chartChristoffel_jets_continuousOn_carrier S hS hcarrier hregular
      p i j k r).mono (fun _ hq => ⟨hq.1.2, hKW hq.2⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).bddAbove_image hF.norm
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht y hy i j k
  calc
    _ ≤ ‖F (t, y) i j‖ := norm_le_pi_norm (F (t, y) i j) k
    _ ≤ ‖F (t, y) i‖ := norm_le_pi_norm (F (t, y) i) j
    _ ≤ ‖F (t, y)‖ := norm_le_pi_norm (F (t, y)) i
    _ ≤ C := hC ⟨(t, y), ⟨ht, hy⟩, rfl⟩
    _ ≤ max C 0 := le_max_left _ _

theorem solution_chartInvGram_jets_continuousOn_carrier
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) (i j : Fin (Module.finrank ℝ E)) (r : ℕ) :
    ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ r
      (chartInvGramOnE (I := I) (S.base.metric q.1) p i j) q.2)
      (Iic b ×ˢ (extChartAt I p).target) := by
  have hW := isOpen_extChartAt_target (I := I) p
  have hs (t : ℝ) : ContDiffOn ℝ ∞
      (chartInvGramOnE (I := I) (S.base.metric t) p i j) (extChartAt I p).target :=
    DifferentialGeometry.Geometry.Operator.chartInvGramOnE_contDiffOn
      (I := I) (S.base.metric t) p i j
  apply Topology.continuousOn_prod_of_uniform_time_sequence_convergence hW (J := Iic b)
    (f := fun t y => iteratedFDeriv ℝ r
      (chartInvGramOnE (I := I) (S.base.metric t) p i j) y)
  · intro t _ y hy
    exact ((hs t).contDiffAt (hW.mem_nhds hy)).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top) |>.continuousWithinAt
  · intro t ht τ hτ hτt K hK hKW
    have hgram := solution_chartGram_mapCInf_of_carrier_time_sequence S hS
      hcarrier hregular ht p τ hτ hτt
    have hop := mapCInfConvergence_chartJetOperator
      (fun n => S.base.metric (τ n)) (S.base.metric t) p hW (fun _ hx => hx) hgram
      (fun J => (Matrix.of J.1)⁻¹ i j) (fun _ hJ => contDiffAt_jetInvGram hJ i j)
    have hconv : MapCInfConvergenceOnCompacts (extChartAt I p).target
        (fun n => chartInvGramOnE (I := I) (S.base.metric (τ n)) p i j)
        (chartInvGramOnE (I := I) (S.base.metric t) p i j) := by
      exact hop.congr hW
        (fun n y _ => (jet2_chartGram_invGram (S.base.metric (τ n)) p y i j).symm)
        (fun y _ => (jet2_chartGram_invGram (S.base.metric t) p y i j).symm)
    exact MapCInfConvergenceOnCompacts.tendstoUniformlyOn_iteratedFDeriv hW hK hKW hconv
      (fun n => hs (τ n)) (hs t) r

theorem exists_uniform_chartInvGram_jet_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) (K : Set E) (hK : IsCompact K) (hKW : K ⊆ (extChartAt I p).target)
    (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ y ∈ K,
      ∀ i j : Fin (Module.finrank ℝ E),
        ‖iteratedFDeriv ℝ r (chartInvGramOnE (I := I) (S.base.metric t) p i j) y‖ ≤ C := by
  let F := fun q : ℝ × E => fun i j : Fin (Module.finrank ℝ E) =>
    iteratedFDeriv ℝ r (chartInvGramOnE (I := I) (S.base.metric q.1) p i j) q.2
  have hF : ContinuousOn F (Icc a b ×ˢ K) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (solution_chartInvGram_jets_continuousOn_carrier S hS hcarrier hregular
      p i j r).mono (fun _ hq => ⟨hq.1.2, hKW hq.2⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).bddAbove_image hF.norm
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht y hy i j
  calc
    _ ≤ ‖F (t, y) i‖ := norm_le_pi_norm (F (t, y) i) j
    _ ≤ ‖F (t, y)‖ := norm_le_pi_norm (F (t, y)) i
    _ ≤ C := hC ⟨(t, y), ⟨ht, hy⟩, rfl⟩
    _ ≤ max C 0 := le_max_left _ _

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
