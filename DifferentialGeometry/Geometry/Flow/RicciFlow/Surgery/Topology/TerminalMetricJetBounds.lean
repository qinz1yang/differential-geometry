module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.MovingShi
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import Mathlib.Tactic.FieldSimp
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalFromJets
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Topology.Compactness.Paracompact
import all Mathlib.Topology.Order.Real
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.VectorBundle.Constructions

public section

section

noncomputable section

open Set Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ}

theorem IncomingSlab.metric_inner_bounds_on_tail
    (G : P.IncomingSlab a s) {c K : ℝ} (hc : c ∈ Ico a s) (hK : 0 ≤ K)
    (U : Set P.Carrier)
    (hcurv : ∀ y ∈ U, ∀ t ∈ Ico c s, G.riemannNorm t y ≤ K) :
    ∀ t ∈ Ico c s, ∀ y ∈ U, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
      Real.exp (-(18 * K * (s - c))) * (G.flow.metric c).inner y v v ≤
          (G.flow.metric t).inner y v v ∧
        (G.flow.metric t).inner y v v ≤
          Real.exp (18 * K * (s - c)) * (G.flow.metric c).inner y v v := by
  intro t ht y hy v
  have hsq : ∀ r ∈ Icc c t,
      normSq0S (G.flow.metric r) y 4 (G.flow.rm04 r y) ≤ K ^ 2 := by
    intro r hr
    have hb := hcurv y hy r ⟨hr.1, hr.2.trans_lt ht.2⟩
    have hn := normSq0S_nonneg (G.flow.metric r) y 4 (G.flow.rm04 r y)
    have he := Real.sq_sqrt hn
    change Real.sqrt (normSq0S (G.flow.metric r) y 4 (G.flow.rm04 r y)) ≤ K at hb
    nlinarith [Real.sqrt_nonneg (normSq0S (G.flow.metric r) y 4 (G.flow.rm04 r y))]
  have hcmp := RicciFlow.metric_inner_exp_bounds_of_curvature_bound G.flow G.equation
    (a := c) (b := t) (C := K ^ 2)
    (fun r hr => ⟨hc.1.trans hr.1, hr.2.trans_lt ht.2⟩)
    (fun r hr => ⟨hc.1.trans_lt hr.1, hr.2.trans ht.2⟩)
    y hsq ⟨ht.1, le_rfl⟩ ⟨le_rfl, ht.1⟩ v
  have heq : 2 * (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt (K ^ 2) * |t - c| =
      18 * K * (t - c) := by
    rw [Real.sqrt_sq hK, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    norm_num [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  rw [heq] at hcmp
  have htime : 18 * K * (t - c) ≤ 18 * K * (s - c) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le c) (by positivity)
  have hnn := metric_inner_self_nonneg (G.flow.metric c) y v
  constructor
  · exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg htime)) hnn).trans hcmp.1
  · exact hcmp.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htime) hnn)

theorem IncomingSlab.exists_terminalRegular_metric_bounds
    (G : P.IncomingSlab a s) {x : P.Carrier} (hx : x ∈ G.terminalRegularRegion) :
    ∃ (U : Set P.Carrier) (c K : ℝ), IsOpen U ∧ x ∈ U ∧ c ∈ Ico a s ∧ 0 ≤ K ∧
      ∀ t ∈ Ico c s, ∀ y ∈ U, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        Real.exp (-(18 * K * (s - c))) * (G.flow.metric c).inner y v v ≤
            (G.flow.metric t).inner y v v ∧
          (G.flow.metric t).inner y v v ≤
            Real.exp (18 * K * (s - c)) * (G.flow.metric c).inner y v v := by
  obtain ⟨U, hU, hxU, c, hc, K, hK, hcurv⟩ := hx
  exact ⟨U, c, K, hU, hxU, hc, hK, G.metric_inner_bounds_on_tail hc hK U hcurv⟩

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.RicciFlow.Estimates.Shi.Derivatives
  (shi_local_curvDerivNorm_terminal_of_solution_jets)
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem exists_riemannianClosedBall_subset_open
    (g : P.Metric) {O : Set P.Carrier} (hO : IsOpen O) {x : P.Carrier} (hx : x ∈ O) :
    ∃ r : ℝ, 0 < r ∧ riemannianClosedBallOf g x r ⊆ O := by
  let _ : RiemannianBundle (fun y : P.Carrier => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
      (fun y : P.Carrier => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let _ : PseudoEMetricSpace P.Carrier :=
    PseudoEMetricSpace.ofRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier
  obtain ⟨ε, hε, hball⟩ := EMetric.mem_nhds_iff.mp (hO.mem_nhds hx)
  obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  refine ⟨r, ENNReal.ofReal_pos.mp hr, ?_⟩
  intro y hy
  apply hball
  change edist y x < ε
  rw [edist_comm]
  exact hy.trans_lt hrε

theorem IncomingSlab.exists_curvature_derivative_bounds_of_mem_terminalRegularRegion
    {a s : ℝ} (G : P.IncomingSlab a s) {x : P.Carrier}
    (hx : x ∈ G.terminalRegularRegion) :
    ∃ (U : Set P.Carrier) (c : ℝ) (C : ℕ → ℝ),
      IsOpen U ∧ x ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ G.terminalRegularRegion ∧
      c ∈ Ico a s ∧ (∀ m, 0 ≤ C m) ∧
      ∀ m : ℕ, ∀ t ∈ Ico c s, ∀ y ∈ U,
        CurvatureOperator.Derivatives.curvDerivNorm m (G.flow.metric t) y ≤ C m := by
  obtain ⟨O, hO, hxO, t₀, ht₀, K, hK, hcurv⟩ := hx
  obtain ⟨t₁, ht₀₁, ht₁s⟩ := exists_between ht₀.2
  obtain ⟨c, ht₁c, hcs⟩ := exists_between ht₁s
  have hat₁ : a < t₁ := ht₀.1.trans_lt ht₀₁
  have htc : 0 < c - t₁ := sub_pos.mpr ht₁c
  obtain ⟨r, hr, hballO⟩ :=
    exists_riemannianClosedBall_subset_open (G.flow.metric t₁) hO hxO
  let K₁ : ℝ := K + 1
  have hK₁ : 0 < K₁ := by dsimp [K₁]; linarith
  let R : ℝ := r * Real.sqrt K₁
  have hR : 0 < R := mul_pos hr (Real.sqrt_pos.mpr hK₁)
  have hrad : R / Real.sqrt K₁ = r :=
    mul_div_cancel_right₀ r (Real.sqrt_pos.mpr hK₁).ne'
  have hhalf : R / (2 * Real.sqrt K₁) = r / 2 := by
    dsimp [R]
    field_simp [(Real.sqrt_pos.mpr hK₁).ne']
  let U : Set P.Carrier := riemannianBallOf (G.flow.metric t₁) x (r / 2)
  have hU : IsOpen U :=
    isOpen_lt (continuous_riemannianEDist (G.flow.metric t₁) x) continuous_const
  have hxU : x ∈ U := by
    change riemannianEDistOf (G.flow.metric t₁) x x < ENNReal.ofReal (r / 2)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (half_pos hr)
  have hclosureball : closure U ⊆
      riemannianClosedBallOf (G.flow.metric t₁) x r := by
    apply closure_minimal
    · intro y hy
      exact hy.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
    · exact isClosed_le (continuous_riemannianEDist (G.flow.metric t₁) x) continuous_const
  have hclosureO : closure U ⊆ O := hclosureball.trans hballO
  let C : ℕ → ℝ := fun m =>
    RicciFlow.shiLocalUniformBound (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) m (K₁ * (s - t₁)) R * K₁ /
      Real.sqrt (c - t₁) ^ m
  refine ⟨U, c, C, hU, hxU, isClosed_closure.isCompact, ?_,
    ⟨hat₁.le.trans ht₁c.le, hcs⟩, ?_, ?_⟩
  · intro y hy
    exact ⟨O, hO, hclosureO hy, t₀, ht₀, K, hK, hcurv⟩
  · intro m
    exact div_nonneg
      (mul_nonneg (RicciFlow.shiLocalUniformBound_nonneg _ _ _ _) hK₁.le)
      (pow_nonneg (Real.sqrt_nonneg _) _)
  · intro m t ht y hy
    have ht₁t : t₁ < t := ht₁c.trans_le ht.1
    have hcarrier : Icc t₁ t ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).carrier := by
      intro u hu
      exact ⟨hat₁.le.trans hu.1, hu.2.trans_lt ht.2⟩
    have hregular : Ico t₁ t ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).regular := by
      intro u hu
      exact ⟨hat₁.trans_le hu.1, hu.2.trans ht.2⟩
    have hball : IsCompact {z : P.Carrier |
        riemannianEDistOf (G.flow.metric t₁) x z ≤
          ENNReal.ofReal (R / Real.sqrt K₁)} :=
      (isClosed_le (continuous_riemannianEDist (G.flow.metric t₁) x)
        continuous_const).isCompact
    have hcurvSq : ∀ u ∈ Icc t₁ t, ∀ z : P.Carrier,
        riemannianEDistOf (G.flow.metric t₁) x z ≤
          ENNReal.ofReal (R / Real.sqrt K₁) →
        CurvatureOperator.Derivatives.curvDerivNormSq 0 (G.flow.metric u) z ≤ K₁ ^ 2 := by
      intro u hu z hz
      rw [hrad] at hz
      have hzO : z ∈ O := hballO hz
      have hu' : u ∈ Ico t₀ s := ⟨ht₀₁.le.trans hu.1, hu.2.trans_lt ht.2⟩
      have hroot : Real.sqrt (CurvatureOperator.Derivatives.curvDerivNormSq 0 (G.flow.metric u) z) ≤ K₁ := by
        change G.riemannNorm u z ≤ K₁
        exact (hcurv z hzO u hu').trans (by dsimp [K₁]; linarith)
      exact (Real.sqrt_le_iff.mp hroot).2
    have hyhalf : riemannianEDistOf (G.flow.metric t₁) x y ≤
        ENNReal.ofReal (R / (2 * Real.sqrt K₁)) := by
      rw [hhalf]
      exact hy.le
    have hshi : CurvatureOperator.Derivatives.curvDerivNorm m (G.flow.metric t) y ≤
        RicciFlow.shiLocalUniformBound (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) m (K₁ * (t - t₁)) R * K₁ /
          Real.sqrt (t - t₁) ^ m :=
      shi_local_curvDerivNorm_terminal_of_solution_jets G.flow G.equation
        (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace] : 2 ≤ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        ht₁t hK₁ hR hcarrier hregular x hball hcurvSq m t ⟨ht₁t, le_rfl⟩ y hyhalf
    apply hshi.trans
    change _ ≤ RicciFlow.shiLocalUniformBound (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) m
      (K₁ * (s - t₁)) R * K₁ / Real.sqrt (c - t₁) ^ m
    have hnum :
        RicciFlow.shiLocalUniformBound (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) m (K₁ * (t - t₁)) R * K₁ ≤
          RicciFlow.shiLocalUniformBound (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) m (K₁ * (s - t₁)) R * K₁ :=
      mul_le_mul_of_nonneg_right
      (RicciFlow.shiLocalUniformBound_mono (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) m hR
        (mul_nonneg hK₁.le (sub_pos.mpr ht₁t).le)
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le t₁) hK₁.le)) hK₁.le
    apply (div_le_div_of_nonneg_right hnum
      (pow_nonneg (Real.sqrt_nonneg _) m)).trans
    apply div_le_div_of_nonneg_left
      (mul_nonneg (RicciFlow.shiLocalUniformBound_nonneg _ _ _ _) hK₁.le)
      (pow_pos (Real.sqrt_pos.mpr htc) m)
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (sub_le_sub_right ht.1 t₁)) m

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
end
end

noncomputable section

open Bundle Set Filter
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ}

theorem IncomingSlab.metric_jet_bounds_of_curvature_derivative_tail
    (G : P.IncomingSlab a s) {c : ℝ} (hac : a < c)
    {K U : Set P.Carrier} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (gRef : P.Metric) {B : ℝ} (hB : 1 ≤ B)
    (hequiv : ∀ t ∈ Ico c s, MetricUniformEquivalentOn U gRef (G.flow.metric t) B)
    (N : ℕ) (A : ℕ → ℝ)
    (hcurv : ∀ m ≤ N, ∀ t ∈ Ico c s, ∀ x ∈ U,
      CurvatureOperator.Derivatives.curvDerivNorm m (G.flow.metric t) x ≤ A m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≤ N, ∀ t ∈ Ico c s, ∀ x ∈ K,
      metricCovDerivNorm r (G.flow.metric t) gRef x ≤ C := by
  classical
  let gSeq : ℕ → ℝ → P.Metric := fun _ t => G.flow.metric t
  obtain ⟨KShi, hKShi, hShiOf⟩ :=
    RicciFlow.exists_movingShiBoundOn_constant_of_curvature_derivative_bounds
      (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) N A
  obtain ⟨initialC, hinitC, hinit⟩ := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.exists_metricCovDerivNorm_bound (G.flow.metric c) gRef
  have heqW : ∀ ψ ∈ Ico c s,
      MetricUniformEquivalentOnWindow U c ψ gRef gSeq (fun _ => B) := by
    intro ψ hψ i t ht
    exact hequiv t ⟨ht.1, ht.2.trans_lt hψ.2⟩
  have hshiW : ∀ ψ ∈ Ico c s, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn U c ψ gSeq N KShi := by
    intro ψ hψ
    exact hShiOf gSeq U c ψ (fun m hm i t ht x hx =>
      hcurv m hm t ⟨ht.1, ht.2.trans_lt hψ.2⟩ x hx)
  have hev : ∀ ψ ∈ Ico c s, ∀ q : ℕ, 1 ≤ q → q ≤ N →
      ∀ i : ℕ, ∀ x ∈ U, ∀ t ∈ Icc c ψ,
        ∀ v : Fin (q + 2) → TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
          HasDerivAt (fun r : ℝ => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (gSeq i r) gRef q x v)
            (((-2 : ℝ) • DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.nablaRicReal gSeq gRef q i t x) v) t := by
    intro ψ hψ q _ _ i x _
    exact (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.hevComp_of_solutions (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (β := c) (ψ := ψ) (N := q)
      (fun _ => Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt) (fun _ => G.flow)
      (fun _ => G.equation) (fun _ _ => rfl)
      (fun _ t ht => ⟨hac.trans_le ht.1, ht.2.trans_lt hψ.2⟩)
      (fun _ p hp V x₀ => DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionTowerSwap_regularity gRef G.flow G.equation q
        (fun {_} ht => (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).regular_isOpen.mem_nhds ht)
        p hp V x₀)) i x
  have hp := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.covOrder_Ico_tail hK hU hKU N B hB KShi hKShi initialC hinitC (s - c)
    (fun _ => B) heqW (fun _ _ => le_rfl) hshiW hev
    (fun q _ _ _ x _ => hinit q x) (fun t ht => by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact sub_le_sub_right ht.2.le c)
  have hlevels : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (r ≤ N → ∀ t ∈ Ico c s, ∀ x ∈ K,
        metricCovDerivNorm r (G.flow.metric t) gRef x ≤ C) := by
    intro r
    by_cases hr : r ≤ N
    · by_cases hr0 : r = 0
      · subst r
        refine ⟨B * Real.sqrt (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), by positivity, ?_⟩
        intro _ t ht x hx
        exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covOrder_zero_le (G.flow.metric t) gRef (hequiv t ht) x (hKU hx)
      · obtain ⟨C, hC⟩ := hp r (Nat.one_le_iff_ne_zero.mpr hr0) hr
        exact ⟨max C 0, le_max_right _ _, fun _ t ht x hx =>
          (hC 0 t ht x hx).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h => (hr h).elim⟩
  choose C hC hbounds using hlevels
  refine ⟨∑ r ∈ Finset.range (N + 1), C r, Finset.sum_nonneg (fun r _ => hC r), ?_⟩
  intro r hr t ht x hx
  exact (hbounds r hr t ht x hx).trans
    (Finset.single_le_sum (fun q _ => hC q) (Finset.mem_range.mpr (by omega)))

theorem IncomingSlab.exists_terminalRegular_fixed_reference_metric_jets
    (G : P.IncomingSlab a s) {x : P.Carrier} (hx : x ∈ G.terminalRegularRegion) :
    ∃ (V : Set P.Carrier) (c B : ℝ) (A C : ℕ → ℝ),
      IsOpen V ∧ x ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ G.terminalRegularRegion ∧
      c ∈ Ioo a s ∧ 1 ≤ B ∧ (∀ q, 0 ≤ A q) ∧ (∀ q, 0 ≤ C q) ∧
      (∀ t ∈ Ico c s,
        MetricUniformEquivalentOn (closure V) (G.flow.metric a) (G.flow.metric t) B) ∧
      (∀ q t, t ∈ Ico c s → ∀ y ∈ closure V,
        CurvatureOperator.Derivatives.curvDerivNorm q (G.flow.metric t) y ≤ A q) ∧
      (∀ N r, r ≤ N → ∀ t ∈ Ico c s, ∀ y ∈ closure V,
        metricCovDerivNorm r (G.flow.metric t) (G.flow.metric a) y ≤ C N) := by
  classical
  obtain ⟨U, c₀, A, hU, hxU, hclU, hUreg, hc₀, hA, hcurv⟩ :=
    G.exists_curvature_derivative_bounds_of_mem_terminalRegularRegion hx
  obtain ⟨c, hc₀c, hcs⟩ := exists_between hc₀.2
  have hac : a < c := hc₀.1.trans_lt hc₀c
  have hcurv' : ∀ q t, t ∈ Ico c s → ∀ y ∈ U,
      CurvatureOperator.Derivatives.curvDerivNorm q (G.flow.metric t) y ≤ A q :=
    fun q t ht y hy => hcurv q t ⟨hc₀c.le.trans ht.1, ht.2⟩ y hy
  have heq := G.metric_inner_bounds_on_tail ⟨hac.le, hcs⟩ (hA 0) U
    (fun y hy t ht => hcurv' 0 t ht y hy)
  let B₁ := Real.exp (18 * A 0 * (s - c))
  have hB₁ : 1 ≤ B₁ := Real.one_le_exp (by
    exact mul_nonneg (mul_nonneg (by norm_num) (hA 0)) (sub_pos.mpr hcs).le)
  have heq₁ : ∀ t ∈ Ico c s,
      MetricUniformEquivalentOn U (G.flow.metric c) (G.flow.metric t) B₁ := by
    intro t ht
    refine ⟨hB₁, fun y hy v => ?_⟩
    have h := heq t ht y hy v
    simpa only [B₁, Real.exp_neg] using h
  obtain ⟨B₀, hB₀, heq₀⟩ := DifferentialGeometry.Geometry.Metric.Convergence.equivOn_compact (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) isCompact_univ
    (G.flow.metric a) (G.flow.metric c)
  have heqAll : ∀ t ∈ Ico c s,
      MetricUniformEquivalentOn U (G.flow.metric a) (G.flow.metric t) (B₀ * B₁) := by
    intro t ht
    exact MetricUniformEquivalentOn.trans ⟨hB₀, fun y _ v => heq₀ y (mem_univ y) v⟩ (heq₁ t ht)
  have hB : 1 ≤ B₀ * B₁ := by nlinarith
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_between isCompact_singleton hU
    (singleton_subset_iff.mpr hxU)
  have hclK : closure (interior K) ⊆ K := closure_minimal interior_subset hK.isClosed
  have hclU' : closure (interior K) ⊆ U := hclK.trans hKU
  have hjets : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≤ N, ∀ t ∈ Ico c s, ∀ y ∈ K,
      metricCovDerivNorm r (G.flow.metric t) (G.flow.metric a) y ≤ C := by
    intro N
    exact G.metric_jet_bounds_of_curvature_derivative_tail hac hK hU hKU
      (G.flow.metric a) hB heqAll N A (fun q _ t ht y hy => hcurv' q t ht y hy)
  choose C hC hCb using hjets
  refine ⟨interior K, c, B₀ * B₁, A, C, isOpen_interior, hxK (mem_singleton x),
    hK.of_isClosed_subset isClosed_closure hclK, hclU'.trans (subset_closure.trans hUreg),
    ⟨hac, hcs⟩, hB, hA, hC, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨hB, fun y hy v => (heqAll t ht).2 y (hclU' hy) v⟩
  · intro q t ht y hy
    exact hcurv' q t ht y (hclU' hy)
  · intro N r hr t ht y hy
    exact hCb N r hr t ht y (hclK hy)

theorem IncomingSlab.eventually_metric_jets_on_compact_regularRegion
    (G : P.IncomingSlab a s) {K : Set P.Carrier} (hK : IsCompact K)
    (hKreg : K ⊆ G.terminalRegularRegion) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] s, ∀ r ≤ N, ∀ y ∈ K,
      metricCovDerivNorm r (G.flow.metric t) (G.flow.metric a) y ≤ C := by
  classical
  have hlocal : ∀ x : K, ∃ (V : Set P.Carrier) (c : ℝ) (C : ℝ),
      IsOpen V ∧ (x : P.Carrier) ∈ V ∧ c < s ∧ 0 ≤ C ∧
      ∀ t ∈ Ico c s, ∀ r ≤ N, ∀ y ∈ V,
        metricCovDerivNorm r (G.flow.metric t) (G.flow.metric a) y ≤ C := by
    intro x
    obtain ⟨V, c, B, A, C, hV, hxV, _, _, hc, _, _, hC, _, _, hjets⟩ :=
      G.exists_terminalRegular_fixed_reference_metric_jets (hKreg x.2)
    exact ⟨V, c, C N, hV, hxV, hc.2, hC N,
      fun t ht r hr y hy => hjets N r hr t ht y (subset_closure hy)⟩
  choose V c C hV hxV hcs hC hjets using hlocal
  have hcover : K ⊆ ⋃ x : K, V x := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover V hV hcover
  refine ⟨∑ x ∈ F, C x, Finset.sum_nonneg (fun x _ => hC x), ?_⟩
  have htimes : ∀ᶠ t in 𝓝[<] s, ∀ x ∈ F, t ∈ Ico (c x) s :=
    (Filter.eventually_all_finset F).mpr (fun x _ => Ico_mem_nhdsLT (hcs x))
  filter_upwards [htimes] with t ht
  intro r hr y hy
  obtain ⟨x, hxF, hyV⟩ := mem_iUnion₂.mp (hF hy)
  exact (hjets x t (ht x hxF) r hr y hyV).trans
    (Finset.single_le_sum (fun x _ => hC x) hxF)

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
