module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.TerminalPositivity
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.LeastEigenvalueNullPlane
public import DifferentialGeometry.Geometry.Curvature.OperatorNaturality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.CurvatureUpperSupport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Continuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialJetTimeContinuity
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.LocalSmoothConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalAncientConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators
public import DifferentialGeometry.Geometry.Operator.Gradient.Radial
public import DifferentialGeometry.Topology.Manifold.SmallDiffeomorph
public import DifferentialGeometry.Topology.UniformSpace.Evaluation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.UniformSpace.UniformApproximation
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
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
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

theorem solution_chartChristoffel_jets_continuousOn_carrier
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) (i j k : Fin (Module.finrank ℝ E)) (r : ℕ) :
    ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ r
      (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric q.1) p i j k) q.2)
      (Iic b ×ˢ (extChartAt I p).target) := by
  have hW := isOpen_extChartAt_target (I := I) p
  have hs (t : ℝ) : ContDiffOn ℝ ∞
      (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric t) p i j k) (extChartAt I p).target := by
    simpa only [hW.interior_eq] using
      chartChristoffel_contDiffOn_interior (I := I) (S.metric t) p i j k
  apply Topology.continuousOn_prod_of_uniform_time_sequence_convergence hW (J := Iic b)
    (f := fun t y => iteratedFDeriv ℝ r
      (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric t) p i j k) y)
  · intro t _ y hy
    exact ((hs t).contDiffAt (hW.mem_nhds hy)).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top) |>.continuousWithinAt
  · intro t ht τ hτ hτt K hK hKW
    have hgram := solution_chartGram_mapCInf_of_carrier_time_sequence S hS
      hcarrier hregular ht p τ hτ hτt
    have hchr := DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.mapCInfConvergence_chartChristoffel_of_gram
      (fun n => S.metric (τ n)) (S.metric t) p hW (fun _ hx => hx) hgram i j k
    exact MapCInfConvergenceOnCompacts.tendstoUniformlyOn_iteratedFDeriv hW hK hKW hchr
      (fun n => hs (τ n)) (hs t) r

theorem exists_uniform_chartChristoffel_jet_bound
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) (K : Set E) (hK : IsCompact K) (hKW : K ⊆ (extChartAt I p).target)
    (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ y ∈ K,
      ∀ i j k : Fin (Module.finrank ℝ E),
        ‖iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric t) p i j k) y‖ ≤ C := by
  let F := fun q : ℝ × E => fun i j k : Fin (Module.finrank ℝ E) =>
    iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric q.1) p i j k) q.2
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
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) (i j : Fin (Module.finrank ℝ E)) (r : ℕ) :
    ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ r
      (chartInvGramOnE (I := I) (S.metric q.1) p i j) q.2)
      (Iic b ×ˢ (extChartAt I p).target) := by
  have hW := isOpen_extChartAt_target (I := I) p
  have hs (t : ℝ) : ContDiffOn ℝ ∞
      (chartInvGramOnE (I := I) (S.metric t) p i j) (extChartAt I p).target :=
    DifferentialGeometry.Geometry.Operator.chartInvGramOnE_contDiffOn
      (I := I) (S.metric t) p i j
  apply Topology.continuousOn_prod_of_uniform_time_sequence_convergence hW (J := Iic b)
    (f := fun t y => iteratedFDeriv ℝ r
      (chartInvGramOnE (I := I) (S.metric t) p i j) y)
  · intro t _ y hy
    exact ((hs t).contDiffAt (hW.mem_nhds hy)).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top) |>.continuousWithinAt
  · intro t ht τ hτ hτt K hK hKW
    have hgram := solution_chartGram_mapCInf_of_carrier_time_sequence S hS
      hcarrier hregular ht p τ hτ hτt
    have hop := DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.mapCInfConvergence_chartJetOperator
      (fun n => S.metric (τ n)) (S.metric t) p hW (fun _ hx => hx) hgram
      (fun J => (Matrix.of J.1)⁻¹ i j) (fun _ hJ => Coordinates.MetricJet.contDiffAt_jetInvGram hJ i j)
    have hconv : MapCInfConvergenceOnCompacts (extChartAt I p).target
        (fun n => chartInvGramOnE (I := I) (S.metric (τ n)) p i j)
        (chartInvGramOnE (I := I) (S.metric t) p i j) := by
      exact hop.congr hW
        (fun n y _ => (jet2_chartGram_invGram (S.metric (τ n)) p y i j).symm)
        (fun y _ => (jet2_chartGram_invGram (S.metric t) p y i j).symm)
    exact MapCInfConvergenceOnCompacts.tendstoUniformlyOn_iteratedFDeriv hW hK hKW hconv
      (fun n => hs (τ n)) (hs t) r

theorem exists_uniform_chartInvGram_jet_bound
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) (K : Set E) (hK : IsCompact K) (hKW : K ⊆ (extChartAt I p).target)
    (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ y ∈ K,
      ∀ i j : Fin (Module.finrank ℝ E),
        ‖iteratedFDeriv ℝ r (chartInvGramOnE (I := I) (S.metric t) p i j) y‖ ≤ C := by
  let F := fun q : ℝ × E => fun i j : Fin (Module.finrank ℝ E) =>
    iteratedFDeriv ℝ r (chartInvGramOnE (I := I) (S.metric q.1) p i j) q.2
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

end

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators _root_.Matrix

private theorem exists_uniform_quadratic_lower_bound
    {Y V : Type*} [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] (K : Set Y) (hK : IsCompact K) (Q : Y → V → ℝ)
    (hcont : ContinuousOn (fun p : Y × V => Q p.1 p.2) (K ×ˢ univ))
    (hpos : ∀ y ∈ K, ∀ v : V, v ≠ 0 → 0 < Q y v)
    (hscale : ∀ y v c, Q y (c • v) = c ^ 2 * Q y v) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ y ∈ K, ∀ v : V, ℓ * ‖v‖ ^ 2 ≤ Q y v := by
  let B := K ×ˢ Metric.sphere (0 : V) 1
  have hB : IsCompact B := hK.prod (isCompact_sphere (0 : V) 1)
  have hnorm {v : V} (hv : v ∈ Metric.sphere (0 : V) 1) : ‖v‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hv
  have hunit {v : V} (hv : v ∈ Metric.sphere (0 : V) 1) : v ≠ 0 := by
    intro hv0
    simpa [hv0] using hnorm hv
  by_cases hne : B.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hB.exists_isMinOn hne
      (hcont.mono (fun q hq => ⟨hq.1, mem_univ _⟩))
    refine ⟨Q p.1 p.2, hpos p.1 hp.1 p.2 (hunit hp.2), ?_⟩
    intro y hy v
    by_cases hv : v = 0
    · have hz : Q y (0 : V) = 0 := by simpa using hscale y (0 : V) 0
      simp [hv, hz]
    · have hnormalize : NormedSpace.normalize v ∈ Metric.sphere (0 : V) 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hv
      have hb := hmin (a := (y, NormedSpace.normalize v)) ⟨hy, hnormalize⟩
      have hscaled := mul_le_mul_of_nonneg_left hb (sq_nonneg ‖v‖)
      have heq := hscale y (NormedSpace.normalize v) ‖v‖
      rw [NormedSpace.norm_smul_normalize] at heq
      calc
        _ = ‖v‖ ^ 2 * Q p.1 p.2 := mul_comm _ _
        _ ≤ ‖v‖ ^ 2 * Q y (NormedSpace.normalize v) := hscaled
        _ = Q y v := heq.symm
  · refine ⟨1, zero_lt_one, ?_⟩
    intro y hy v
    by_cases hv : v = 0
    · have hz : Q y (0 : V) = 0 := by simpa using hscale y (0 : V) 0
      simp [hv, hz]
    · have hnormalize : NormedSpace.normalize v ∈ Metric.sphere (0 : V) 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hv
      exact (hne ⟨(y, NormedSpace.normalize v), hy, hnormalize⟩).elim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

theorem exists_uniform_ancient_chart_ellipticity
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) (K : Set E) (hK : IsCompact K) (hKW : K ⊆ (extChartAt I p).target) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ t ∈ Icc a b, ∀ y ∈ K,
      ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
        ℓ * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j,
          chartInvGramOnE (I := I) (S.metric t) p i j y * ξ i * ξ j := by
  classical
  let N := Fin (Module.finrank ℝ E)
  let Q := fun q : ℝ × E => fun ξ : EuclideanSpace ℝ N =>
    ∑ i : N, ∑ j : N, chartInvGramOnE (I := I) (S.metric q.1) p i j q.2 * ξ i * ξ j
  have hentry (i j : N) : ContinuousOn
      (fun q : ℝ × E => chartInvGramOnE (I := I) (S.metric q.1) p i j q.2)
      (Icc a b ×ˢ K) := by
    have h := (continuous_eval_const (fun z : Fin 0 => Fin.elim0 z)).comp_continuousOn
      (solution_chartInvGram_jets_continuousOn_carrier S hS hcarrier hregular p i j 0)
    have hsubset : Icc a b ×ˢ K ⊆ Iic b ×ˢ (extChartAt I p).target :=
      fun q hq => ⟨hq.1.2, hKW hq.2⟩
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using h.mono hsubset
  have hcont : ContinuousOn (fun q : (ℝ × E) × EuclideanSpace ℝ N => Q q.1 q.2)
      ((Icc a b ×ˢ K) ×ˢ univ) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact (((hentry i j).comp continuous_fst.continuousOn Set.mapsTo_fst_prod).mul
      ((PiLp.continuous_apply (p := 2) (β := fun _ : N => ℝ) i).comp
        continuous_snd).continuousOn).mul
        ((PiLp.continuous_apply (p := 2) (β := fun _ : N => ℝ) j).comp
          continuous_snd).continuousOn
  have hpos : ∀ q ∈ Icc a b ×ˢ K, ∀ ξ : EuclideanSpace ℝ N, ξ ≠ 0 → 0 < Q q ξ := by
    intro q hq ξ hξ
    have hξfun : (fun i : N => ξ i) ≠ 0 := by
      intro heq
      apply hξ
      ext i
      exact congrFun heq i
    have hpd := chartInvGramOnE_posDef (I := I) (S.metric q.1) p (hKW hq.2)
    have hdot := hpd.dotProduct_mulVec_pos hξfun
    have heq : star (fun i : N => ξ i) ⬝ᵥ
        (Matrix.of fun i j : N => chartInvGramOnE (I := I) (S.metric q.1) p i j q.2)
          *ᵥ (fun i : N => ξ i) = Q q ξ := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply, Q]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    exact heq ▸ hdot
  have hscale : ∀ q ξ c, Q q (c • ξ) = c ^ 2 * Q q ξ := by
    intro q ξ c
    dsimp [Q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ * (c * ξ i) * (c * ξ j) = _
    ring
  obtain ⟨ℓ, hℓ, hbound⟩ := exists_uniform_quadratic_lower_bound
    (Icc a b ×ˢ K) (isCompact_Icc.prod hK) Q hcont hpos hscale
  refine ⟨ℓ, hℓ, ?_⟩
  intro t ht y hy ξ
  have hh := hbound (t, y) ⟨ht, hy⟩ (WithLp.toLp 2 ξ)
  simpa only [EuclideanSpace.real_norm_sq_eq, PiLp.toLp_apply, Q] using hh

end

section

open DifferentialGeometry.Analysis.Multilinear.Coordinates
open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private theorem partialDeriv_smoothOn
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (i : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (partialDeriv (E := E) i f) U := by
  exact (hf.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem inverse_coeff_continuous
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × E => chartInvGramOnE (I := I) (S.metric q.1) p i j q.2)
      (Iic b ×ˢ (extChartAt I p).target) := by
  have h := (continuous_eval_const (fun z : Fin 0 => Fin.elim0 z)).comp_continuousOn
    (solution_chartInvGram_jets_continuousOn_carrier S hS hcarrier hregular p i j 0)
  simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using h

private theorem connection_coeff_continuous
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) (i j k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric q.1) p i j k q.2)
      (Iic b ×ˢ (extChartAt I p).target) := by
  have h := (continuous_eval_const (fun z : Fin 0 => Fin.elim0 z)).comp_continuousOn
    (solution_chartChristoffel_jets_continuousOn_carrier S hS hcarrier hregular p i j k 0)
  simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using h

private theorem chart_laplacian_continuous
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContinuousOn (fun q : ℝ × E =>
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (S.metric q.1) p i j q.2 *
          (partialDeriv (E := E) i (partialDeriv (E := E) j (scalarOnE (I := I) p f)) q.2 -
            ∑ k : Fin (Module.finrank ℝ E),
              ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric q.1) p i j k q.2 *
                partialDeriv (E := E) k (scalarOnE (I := I) p f) q.2))
      (Iic b ×ˢ (extChartAt I p).target) := by
  have hW := isOpen_extChartAt_target (I := I) p
  have hfirst (i : Fin (Module.finrank ℝ E)) :=
    partialDeriv_smoothOn hW (scalarOnE_contDiffOn (I := I) p hf) i
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  refine (inverse_coeff_continuous S hS hcarrier hregular p i j).mul ?_
  refine ((partialDeriv_smoothOn hW (hfirst j) i).continuousOn.comp
    continuousOn_snd Set.mapsTo_snd_prod).sub ?_
  refine continuousOn_finsetSum _ fun k _ => ?_
  exact (connection_coeff_continuous S hS hcarrier hregular p i j k).mul
    ((hfirst k).continuousOn.comp continuousOn_snd (fun q hq => hq.2))

theorem solution_laplacian_continuousOn_carrier
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContinuousOn (fun q : ℝ × M => Family.laplacianAt (DifferentialGeometry.Geometry.Metric.Family.flowG S) q.1 f q.2)
      (Iic b ×ˢ (univ : Set M)) := by
  classical
  refine continuousOn_of_locally_continuousOn ?_
  intro q hq
  let p := q.2
  let U : Set (ℝ × M) := univ ×ˢ chartLeviCivitaGoodSet (I := I) p
  refine ⟨U, isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) p),
    ⟨mem_univ _, self_mem_chartLeviCivitaGoodSet (I := I) (α := p)⟩, ?_⟩
  let V : Set (ℝ × M) := Iic b ×ˢ chartLeviCivitaGoodSet (I := I) p
  have hψ : ContinuousOn (fun z : ℝ × M => (z.1, extChartAt I p z.2)) V :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) p).comp continuous_snd.continuousOn
        (fun z hz => chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hz.2))
  have hmap : MapsTo (fun z : ℝ × M => (z.1, extChartAt I p z.2)) V
      (Iic b ×ˢ (extChartAt I p).target) := fun z hz =>
    ⟨hz.1, interior_subset (chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hz.2)⟩
  have hlocal := (chart_laplacian_continuous S hS hcarrier hregular p hf).comp hψ hmap
  refine (hlocal.congr ?_).mono ?_
  · intro z hz
    simp only [Function.comp_apply]
    change laplacian (leviCivitaConnection (I := I) (S.metric z.1)) (S.metric z.1) f z.2 = _
    rw [laplacian_eq_chart_hessian_trace (I := I) (S.metric z.1) p hf
      (chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hz.2)]
    simp only [chartHessianTensor_def, chartIteratedPartialDeriv_def, chartInvGramOnE_def]
    rw [(extChartAt I p).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hz.2)]
  · intro z hz
    exact ⟨hz.1.1, hz.2.2⟩

theorem exists_uniform_solution_laplacian_bound
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (K : Set M) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x ∈ K,
      |Family.laplacianAt (DifferentialGeometry.Geometry.Metric.Family.flowG S) t f x| ≤ C := by
  have hsubset : Icc a b ×ˢ K ⊆ Iic b ×ˢ (univ : Set M) :=
    fun q hq => ⟨hq.1.2, mem_univ _⟩
  have h := (solution_laplacian_continuousOn_carrier S hS hcarrier hregular hf).mono hsubset
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).bddAbove_image h.norm
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht x hx
  exact (hC ⟨(t, x), ⟨ht, hx⟩, rfl⟩).trans (le_max_left _ _)

end

section

open DifferentialGeometry.Analysis.Multilinear.Coordinates
open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

private def chartRadiusSq (c x : M) : ℝ :=
  ‖toEuclidean (E := E) (extChartAt I c x - extChartAt I c c)‖ ^ 2

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem chartRadiusSq_smoothOn (c : M) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (chartRadiusSq (I := I) c) (chartAt H c).source := by
  have hq : ContDiff ℝ ∞ (fun z : E =>
      ‖toEuclidean (E := E) (z - extChartAt I c c)‖ ^ 2) :=
    ((toEuclidean (E := E)).contDiff.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ
  exact hq.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (I := I) (x := c))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem radial_gradient_formula
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c x : M)
    (hx : x ∈ (chartAt H c).source) (ρ : ℝ)
    (hfeq : f =ᶠ[𝓝 x] fun y => ρ ^ 2 - chartRadiusSq (I := I) c y) :
    g.inner x (gradientFun (I := I) g f x) (gradientFun (I := I) g f x) =
      4 * ∑ i, ∑ j,
        chartInvGramOnE (I := I) g c i j (extChartAt I c x) *
          (toEuclidean (E := E) (extChartAt I c x - extChartAt I c c)) i *
          (toEuclidean (E := E) (extChartAt I c x - extChartAt I c c)) j := by
  exact gradient_norm_sq_eq_four_mul_chartInvGram_radial (I := I) g hf c x hx ρ
    (by simpa only [chartRadiusSq] using hfeq)

theorem exists_ancient_local_cubic_cutoff
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (c : M) {U : Set M} (hU : U ∈ 𝓝 c) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ c ∈ K ∧
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ 0 < f c ∧
        (∀ x ∉ K, f x ≤ 0) ∧ ∃ C ℓ ρ : ℝ, 0 ≤ C ∧ 0 < ℓ ∧ 0 < ρ ∧
          ∀ t ∈ Icc a b, ∀ x, 0 < f x →
            -C ≤ Family.heatOperatorWithDrift (DifferentialGeometry.Geometry.Metric.Family.flowG S) t (fun _ => 0) f x ∧
              4 * ℓ * (ρ ^ 2 - f x) ≤ (S.metric t).inner x
                (Family.gradientAt (DifferentialGeometry.Geometry.Metric.Family.flowG S) t f x) (Family.gradientAt (DifferentialGeometry.Geometry.Metric.Family.flowG S) t f x) := by
  classical
  obtain ⟨β, _, hβU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) c).mem_iff.mp hU
  let L : ℝ := ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖
  let ρ : ℝ := β.rIn / (2 * (L + 1))
  have hL : 0 ≤ L := norm_nonneg _
  have hρ : 0 < ρ := div_pos β.rIn_pos (by positivity)
  have hρeq : 2 * (L + 1) * ρ = β.rIn := mul_div_cancel₀ _ (by positivity)
  have hsmall : L * ρ < β.rIn := by nlinarith
  let f : M → ℝ := fun x => β x * (ρ ^ 2 - chartRadiusSq (I := I) c x)
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := by
    simpa only [smul_eq_mul] using
      β.contMDiff_smul (contMDiffOn_const.sub (chartRadiusSq_smoothOn (I := I) c))
  have hK : IsCompact (tsupport β) := β.hasCompactSupport
  have hcK : c ∈ tsupport β := by
    apply subset_closure
    change β c ≠ 0
    rw [β.eq_one]
    exact one_ne_zero
  have hfout : ∀ x ∉ tsupport β, f x ≤ 0 := by
    intro x hx
    have hβx : β x = 0 := by
      by_contra hne
      exact hx (subset_closure (hne : x ∈ Function.support β))
    simp only [f, hβx, zero_mul, le_refl]
  have hpositive (x : M) (hfx : 0 < f x) :
      x ∈ tsupport β ∧ x ∈ (chartAt H c).source ∧
        f =ᶠ[𝓝 x] fun y => ρ ^ 2 - chartRadiusSq (I := I) c y := by
    have hpair : 0 < β x ∧ 0 < ρ ^ 2 - chartRadiusSq (I := I) c x :=
      (mul_pos_iff.mp hfx).resolve_right (fun h => (not_lt_of_ge β.nonneg h.1).elim)
    have hs : x ∈ Function.support β := ne_of_gt hpair.1
    have hxsource := β.support_subset_source hs
    have hnorm : ‖toEuclidean (E := E) (extChartAt I c x - extChartAt I c c)‖ < ρ := by
      have hr : 0 < ρ ^ 2 -
          ‖toEuclidean (E := E) (extChartAt I c x - extChartAt I c c)‖ ^ 2 := hpair.2
      nlinarith [norm_nonneg (toEuclidean (E := E) (extChartAt I c x - extChartAt I c c))]
    have hdist : dist (extChartAt I c x) (extChartAt I c c) < β.rIn := by
      have hh := (toEuclidean (E := E)).symm.toContinuousLinearMap.le_opNorm
        (toEuclidean (E := E) (extChartAt I c x - extChartAt I c c))
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hh
      rw [dist_eq_norm]
      exact hh.trans_lt ((mul_le_mul_of_nonneg_left hnorm.le hL).trans_lt hsmall)
    refine ⟨subset_closure hs, hxsource, ?_⟩
    filter_upwards [β.eventuallyEq_one_of_dist_lt hxsource hdist] with y hy
    simp only [f, hy, Pi.one_apply, one_mul]
  let W : Set E := extChartAt I c '' tsupport β
  have hW : IsCompact W := hK.image_of_continuousOn
    ((continuousOn_extChartAt (I := I) c).mono β.tsupport_subset_extChartAt_source)
  have hWt : W ⊆ (extChartAt I c).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I c).map_source (β.tsupport_subset_extChartAt_source hx)
  obtain ⟨ℓ, hℓ, hell⟩ := exists_uniform_ancient_chart_ellipticity (a := a)
    S hS hcarrier hregular c W hW hWt
  obtain ⟨C, hC, hbound⟩ := exists_uniform_solution_laplacian_bound (a := a)
    S hS hcarrier hregular hf (tsupport β) hK
  refine ⟨tsupport β, hK, hβU, hcK, f, hf, ?_, hfout, C, ℓ, ρ, hC, hℓ, hρ, ?_⟩
  · simpa only [f, β.eq_one, chartRadiusSq, sub_self, map_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul] using sq_pos_of_pos hρ
  · intro t ht x hfx
    obtain ⟨hxK, hxsource, heq⟩ := hpositive x hfx
    constructor
    · simpa only [Family.heatOperatorWithDrift_zero_drift, Family.heatOperator_eq_laplacianAt] using
        (abs_le.mp (hbound t ht x hxK)).1
    · have hgrad := radial_gradient_formula (S.metric t) hf c x hxsource ρ heq
      have he := hell t ht (extChartAt I c x) ⟨x, hxK, rfl⟩
        (fun i => (toEuclidean (E := E) (extChartAt I c x - extChartAt I c c)) i)
      have hsum : ρ ^ 2 - f x =
          ∑ i, (toEuclidean (E := E) (extChartAt I c x - extChartAt I c c)) i ^ 2 := by
        rw [heq.self_of_nhds, sub_sub_cancel]
        exact EuclideanSpace.real_norm_sq_eq _
      change 4 * ℓ * (ρ ^ 2 - f x) ≤ (S.metric t).inner x
        (gradientFun (I := I) (S.metric t) f x) (gradientFun (I := I) (S.metric t) f x)
      rw [hgrad, hsum]
      nlinarith

end

section

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology

section InnerProductModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

private theorem positive_at_terminal_of_upperSupport
    [NeZero (Module.finrank ℝ E)]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T : ℝ} (hT : 0 < T)
    (hcarrier : D.carrier = Iic T) (hregular : D.regular = Iio T)
    {u : ℝ → M → ℝ}
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ (univ : Set M)))
    (hunonneg : ∀ t ∈ Icc 0 T, ∀ y, 0 ≤ u t y)
    (hsupport : ∀ B ∈ Ioo 0 T, ∀ t ∈ Ioc 0 B, ∀ y,
      Nonempty (DifferentialGeometry.Analysis.Parabolic.ParabolicUpperSupportAt
        (DifferentialGeometry.Geometry.Metric.Family.flowG S) B (fun _ _ => 0) u t y))
    (x : M) (hux : 0 < u 0 x) : 0 < u T x := by
  have hcut : ∃ (K : Set M) (f : M → ℝ) (D ℓ ρ : ℝ),
      IsCompact K ∧ x ∈ K ∧ (∀ y, y ∈ K → y ≠ x → 0 < u 0 y) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ 0 < f x ∧
      (∀ y, y ∉ K → f y ≤ 0) ∧ 0 < ℓ ∧ 0 < ρ ∧
      (∀ t ∈ Ioo 0 T, ∀ y, 0 < f y →
        -D ≤ Family.heatOperatorWithDrift (DifferentialGeometry.Geometry.Metric.Family.flowG S) t (fun _ => 0) f y) ∧
      (∀ t ∈ Ioo 0 T, ∀ y, 0 < f y →
        4 * ℓ * (ρ ^ 2 - f y) ≤
          (S.metric t).inner y (Family.gradientAt (DifferentialGeometry.Geometry.Metric.Family.flowG S) t f y)
            (Family.gradientAt (DifferentialGeometry.Geometry.Metric.Family.flowG S) t f y)) := by
    have hu0 : Continuous (u 0) := by
      apply continuousOn_univ.mp
      exact hu.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y _ => ⟨⟨le_rfl, hT.le⟩, mem_univ y⟩)
    obtain ⟨K, hK, hKU, hxK, f, hf, hfx, hfout, C, ℓ, ρ, hC, hℓ, hρ, hbound⟩ :=
      exists_ancient_local_cubic_cutoff (a := 0) S hS hcarrier hregular x
        (hu0.continuousAt.eventually (Ioi_mem_nhds hux))
    refine ⟨K, f, C, ℓ, ρ, hK, hxK, ?_, hf, hfx, hfout, hℓ, hρ, ?_, ?_⟩
    · intro y hy hyx
      exact hKU hy
    · intro t ht y hfy
      exact (hbound t ⟨ht.1.le, ht.2.le⟩ y hfy).1
    · intro t ht y hfy
      exact (hbound t ⟨ht.1.le, ht.2.le⟩ y hfy).2
  exact DifferentialGeometry.Analysis.Parabolic.pos_at_right_of_nonneg_of_parabolicUpperSupport
    (DifferentialGeometry.Geometry.Metric.Family.flowG S) hT hu hunonneg hsupport x hux hcut

private theorem least_eigenvalue_pos_at_terminal_inner
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank ℝ E = 3) {T : ℝ} (hT : 0 < T)
    (hcarrier : D.carrier = Iic T) (hregular : D.regular = Iio T)
    (hR : ∀ t ∈ Icc 0 T, ∀ x,
      (⟨metricRm04At (S.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (x : M)
    (hpos : 0 < leastCurvatureOperatorEigenvalueAt (S.metric 0) x
      ⟨S.rm04 0 x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric 0) x⟩) :
    0 < leastCurvatureOperatorEigenvalueAt (S.metric T) x
      ⟨S.rm04 T x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric T) x⟩ := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let u : ℝ → M → ℝ := fun t y =>
    2 * leastCurvatureOperatorEigenvalueAt (S.metric t) y
      ⟨S.rm04 t y,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) y⟩
  have hslab : Icc 0 T ⊆ D.carrier := by
    rw [hcarrier]
    exact fun _ ht => ht.2
  have hreg : Ioo 0 T ⊆ D.regular := by
    rw [hregular]
    exact fun _ ht => ht.2
  have hclosed : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 T hT.le) :=
    isSolutionOn_timeRestrict hS hslab hreg
  have hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2)
      (Icc 0 T ×ˢ (univ : Set M)) :=
    (continuousOn_leastCurvatureOperatorEigenvalueAt_rm04 hT
      S hclosed
      (fun y => (VectorBundle.finrank_eq ℝ E (TangentSpace I) y).trans hdim)).const_mul 2
  have hunonneg : ∀ t ∈ Icc 0 T, ∀ y, 0 ≤ u t y := by
    intro t ht y
    apply mul_nonneg (by norm_num)
    exact (zero_le_leastCurvatureOperatorEigenvalueAt_iff_mem_curvatureOperatorNonnegativeCone
      (S.metric t) ((VectorBundle.finrank_eq ℝ E (TangentSpace I) y).trans hdim)).mpr
      (hR t ht y)
  have hsupport : ∀ B ∈ Ioo 0 T, ∀ t ∈ Ioc 0 B, ∀ y,
      Nonempty (DifferentialGeometry.Analysis.Parabolic.ParabolicUpperSupportAt
        (DifferentialGeometry.Geometry.Metric.Family.flowG S) B (fun _ _ => 0) u t y) := by
    intro B hB t ht y
    exact nonempty_parabolicUpperSupportAt_twice_leastCurvatureOperatorEigenvalueAt
      S hS hdim hB.1 ⟨ht.1.le, ht.2⟩
      (by rw [hregular]; exact ht.2.trans_lt hB.2) y
      (hR t ⟨ht.1.le, ht.2.trans hB.2.le⟩ y)
  have hterminal := positive_at_terminal_of_upperSupport S hS hT hcarrier hregular
    hu hunonneg hsupport x (mul_pos (by norm_num) hpos)
  exact pos_of_mul_pos_right hterminal (by norm_num : (0 : ℝ) ≤ 2)

end InnerProductModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem leastCurvatureOperatorEigenvalueAt_pos_at_terminal
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank ℝ E = 3) {T : ℝ} (hT : 0 < T)
    (hcarrier : D.carrier = Iic T) (hregular : D.regular = Iio T)
    (hR : ∀ t ∈ Icc 0 T, ∀ x,
      (⟨metricRm04At (S.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (x : M)
    (hpos : 0 < leastCurvatureOperatorEigenvalueAt (S.metric 0) x
      (metricAlgebraicCurvatureTensorAt (S.metric 0) x)) :
    0 < leastCurvatureOperatorEigenvalueAt (S.metric T) x
      (metricAlgebraicCurvatureTensorAt (S.metric T) x) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using hdim)
  obtain ⟨P, _htop, _hcs, _hman, ⟨e⟩⟩ :=
    DifferentialGeometry.Manifold.exists_small_diffeomorph (M := M) (I := I) L
  let _ : T2Space P := e.toHomeomorph.isEmbedding.t2Space
  let _ : SigmaCompactSpace P := e.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let U := S.pullback e
  have hU : IsSolutionOn U D := hS.pullback S e
  have hdimP : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have heigen (t : ℝ) (y : P) :
      leastCurvatureOperatorEigenvalueAt (U.metric t) y
        (metricAlgebraicCurvatureTensorAt (U.metric t) y) =
      leastCurvatureOperatorEigenvalueAt (S.metric t) (e y)
        (metricAlgebraicCurvatureTensorAt (S.metric t) (e y)) :=
    leastCurvatureOperatorEigenvalueAt_pullbackMetricCross (S.metric t) e y
  have hRU : ∀ t ∈ Icc 0 T, ∀ y : P,
      (⟨metricRm04At (U.metric t) y,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (U.metric t) y⟩ :
          algebraicCurvatureTensorSubmodule (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
            (M := P) y) ∈ algebraicCurvatureOperatorNonnegativeCone := by
    intro t ht y
    change metricAlgebraicCurvatureTensorAt (U.metric t) y ∈
      algebraicCurvatureOperatorNonnegativeCone
    apply (zero_le_leastCurvatureOperatorEigenvalueAt_iff_mem_curvatureOperatorNonnegativeCone
      (U.metric t) hdimP).mp
    rw [heigen]
    exact (zero_le_leastCurvatureOperatorEigenvalueAt_iff_mem_curvatureOperatorNonnegativeCone
      (S.metric t) hdim).mpr (hR t ht (e y))
  have hposU : 0 < leastCurvatureOperatorEigenvalueAt (U.metric 0) (e.symm x)
      (metricAlgebraicCurvatureTensorAt (U.metric 0) (e.symm x)) := by
    rw [heigen, e.apply_symm_apply]
    exact hpos
  have hp := least_eigenvalue_pos_at_terminal_inner U hU hdimP hT hcarrier hregular
    hRU (e.symm x) hposU
  change 0 < leastCurvatureOperatorEigenvalueAt (U.metric T) (e.symm x)
    (metricAlgebraicCurvatureTensorAt (U.metric T) (e.symm x)) at hp
  rw [heigen, e.apply_symm_apply] at hp
  exact hp

end

section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem leastCurvatureOperatorEigenvalueAt_eq_zero_of_terminal_eq_zero
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank ℝ E = 3)
    (hcarrier : D.carrier = Iic 0) (hregular : D.regular = Iio 0)
    (hR : ∀ t ≤ 0, ∀ x, metricAlgebraicCurvatureTensorAt (S.metric t) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (x : M)
    (hzero : leastCurvatureOperatorEigenvalueAt (S.metric 0) x
      (metricAlgebraicCurvatureTensorAt (S.metric 0) x) = 0)
    {s : ℝ} (hs : s < 0) :
    leastCurvatureOperatorEigenvalueAt (S.metric s) x
      (metricAlgebraicCurvatureTensorAt (S.metric s) x) = 0 := by
  have hnonneg :=
    (zero_le_leastCurvatureOperatorEigenvalueAt_iff_mem_curvatureOperatorNonnegativeCone
    (S.metric s) hdim).mpr (hR s hs.le x)
  apply le_antisymm _ hnonneg
  by_contra hnot
  have hpos : 0 < leastCurvatureOperatorEigenvalueAt (S.metric s) x
      (metricAlgebraicCurvatureTensorAt (S.metric s) x) := lt_of_not_ge hnot
  let U := S.timeShift s
  have hU : IsSolutionOn U (D.timeShift s) := isSolutionOn_timeShift hS s
  have hTU : 0 < -s := neg_pos.mpr hs
  have hcarrierU : (D.timeShift s).carrier = Iic (-s) := by
    ext t
    simp only [Analysis.TimeInterval.RealTimeInterval.timeShift_carrier, mem_ofPred_eq, hcarrier, mem_Iic]
    constructor <;> intro h <;> linarith
  have hregularU : (D.timeShift s).regular = Iio (-s) := by
    ext t
    simp only [Analysis.TimeInterval.RealTimeInterval.timeShift_regular, mem_ofPred_eq, hregular, mem_Iio]
    constructor <;> intro h <;> linarith
  have hRU : ∀ t ∈ Icc 0 (-s), ∀ y : M,
      (⟨metricRm04At (U.metric t) y,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (U.metric t) y⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) y) ∈
            algebraicCurvatureOperatorNonnegativeCone := by
    intro t ht y
    exact hR (t + s) (by linarith [ht.2]) y
  have hposU : 0 < leastCurvatureOperatorEigenvalueAt (U.metric 0) x
      (metricAlgebraicCurvatureTensorAt (U.metric 0) x) := by
    simpa only [U, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_metric, zero_add] using hpos
  have hp := leastCurvatureOperatorEigenvalueAt_pos_at_terminal
    U hU hdim hTU hcarrierU hregularU hRU x hposU
  simp only [U, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_metric, neg_add_cancel, hzero,
    lt_self_iff_false] at hp

theorem exists_negative_time_null_plane_of_terminal_least_eigenvalue_eq_zero
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank ℝ E = 3)
    (hcarrier : D.carrier = Iic 0) (hregular : D.regular = Iio 0)
    (hR : ∀ t ≤ 0, ∀ x, metricAlgebraicCurvatureTensorAt (S.metric t) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (x : M)
    (hzero : leastCurvatureOperatorEigenvalueAt (S.metric 0) x
      (metricAlgebraicCurvatureTensorAt (S.metric 0) x) = 0)
    {s : ℝ} (hs : s < 0) :
    ∃ v w : TangentSpace I x,
      0 < (S.metric s).inner x v v * (S.metric s).inner x w w -
        ((S.metric s).inner x v w) ^ 2 ∧
      S.rm04 s x (vec4 v w w v) = 0 := by
  exact exists_null_plane_of_leastCurvatureOperatorEigenvalueAt_eq_zero
    (S.metric s) x hdim
    (leastCurvatureOperatorEigenvalueAt_eq_zero_of_terminal_eq_zero
      S hS hdim hcarrier hregular hR x hzero hs)

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
