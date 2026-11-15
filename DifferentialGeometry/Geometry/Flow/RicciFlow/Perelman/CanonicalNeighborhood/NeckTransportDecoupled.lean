module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackgroundJetTransfer
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section Threshold

variable (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem _root_.DifferentialGeometry.Geometry.Neck.two_mul_sq_le_three_halves_pow {n : ℕ} (hn : 16 ≤ n) :
    2 * (n : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn0 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hstep : 2 * ((n : ℝ) + 1) ^ 2 ≤ 3 / 2 * (2 * (n : ℝ) ^ 2) := by nlinarith
    have hmul : 3 / 2 * (2 * (n : ℝ) ^ 2) ≤ 3 / 2 * (3 / 2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left ih (by norm_num)
    have hpow : (3 / 2 : ℝ) ^ (n + 1) = 3 / 2 * (3 / 2 : ℝ) ^ n := by ring
    push_cast
    rw [hpow]
    linarith

theorem _root_.DifferentialGeometry.Geometry.Neck.sqrt_add_two_le_backgroundJetBudget (order : ℕ) :
    Real.sqrt ((3 / 2 : ℝ) ^ (2 + order)) + 2 ≤ Geometry.Metric.backgroundJetBudget E' order := by
  have hCc : (0 : ℝ) ≤ metricCovariantDerivativeComparisonConstant (E := E') 2 order :=
    metric_covariant_derivative_comparison_constant_nonneg (E := E') 2 order
  have hord : (0 : ℝ) ≤ (order : ℝ) := Nat.cast_nonneg order
  have hs : (0 : ℝ) ≤ Real.sqrt ((3 / 2 : ℝ) ^ (2 + order)) := Real.sqrt_nonneg _
  have heq : Geometry.Metric.backgroundJetBudget E' order =
      Real.sqrt ((3 / 2 : ℝ) ^ (2 + order)) *
        (1 + metricCovariantDerivativeComparisonConstant (E := E') 2 order * (order : ℝ)) + 2 :=
    rfl
  rw [heq]
  nlinarith [mul_nonneg (mul_nonneg hs hCc) hord]

theorem _root_.DifferentialGeometry.Geometry.Neck.backgroundJetSmallness_le_inv_sqrt (order : ℕ) :
    Geometry.Metric.backgroundJetSmallness E' order ≤ (Real.sqrt ((3 / 2 : ℝ) ^ (2 + order)))⁻¹ := by
  have hpos : (0 : ℝ) < Real.sqrt ((3 / 2 : ℝ) ^ (2 + order)) :=
    Real.sqrt_pos.mpr (by positivity)
  refine le_trans (Geometry.Metric.backgroundJetSmallness_le_inv E' order) (inv_anti₀ hpos ?_)
  have h := sqrt_add_two_le_backgroundJetBudget E' order
  linarith

theorem _root_.DifferentialGeometry.Geometry.Neck.backgroundJetSmallness_lt_of_inv_le {alpha : ℝ} (halpha : 0 < alpha) {n : ℕ}
    (h16 : 16 ≤ n) (hn : (2 * alpha)⁻¹ ≤ (n : ℝ)) :
    Geometry.Metric.backgroundJetSmallness E' n < alpha := by
  have h2 : (0 : ℝ) < 2 * alpha := by linarith
  have hone : (1 : ℝ) ≤ 2 * alpha * (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hn h2.le
    rwa [mul_inv_cancel₀ h2.ne'] at h
  have hpow : 2 * (n : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ n := two_mul_sq_le_three_halves_pow h16
  have hn0 : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
  have hsq : (2 * (n : ℝ)) ^ 2 ≤ (3 / 2 : ℝ) ^ (2 + n) := by
    have hexp : (3 / 2 : ℝ) ^ (2 + n) = 9 / 4 * (3 / 2 : ℝ) ^ n := by
      rw [pow_add]; norm_num
    rw [hexp]
    nlinarith [sq_nonneg ((n : ℝ))]
  have hsqrt : 2 * (n : ℝ) ≤ Real.sqrt ((3 / 2 : ℝ) ^ (2 + n)) := by
    rw [← Real.sqrt_sq hn0]
    exact Real.sqrt_le_sqrt hsq
  have hb : 2 * (n : ℝ) + 2 ≤ Geometry.Metric.backgroundJetBudget E' n := by
    have h := sqrt_add_two_le_backgroundJetBudget E' n
    linarith
  have hbudpos : 0 < Geometry.Metric.backgroundJetBudget E' n := Geometry.Metric.backgroundJetBudget_pos E' n
  have hprod : alpha * (2 * (n : ℝ) + 2) ≤ alpha * Geometry.Metric.backgroundJetBudget E' n :=
    mul_le_mul_of_nonneg_left hb halpha.le
  have hmul : 1 < alpha * Geometry.Metric.backgroundJetBudget E' n := by nlinarith [hone, hprod, halpha]
  have hfin : (Geometry.Metric.backgroundJetBudget E' n)⁻¹ < alpha := by
    have h3 := mul_lt_mul_of_pos_right hmul (inv_pos.mpr hbudpos)
    rw [one_mul, mul_assoc, mul_inv_cancel₀ hbudpos.ne', mul_one] at h3
    exact h3
  exact lt_of_le_of_lt (Geometry.Metric.backgroundJetSmallness_le_inv E' n) hfin

theorem _root_.DifferentialGeometry.Geometry.Neck.backgroundJetSmallness_ceil_lt_self {alpha : ℝ} (halpha : 0 < alpha)
    (hsmall : alpha < 1 / 32) :
    Geometry.Metric.backgroundJetSmallness E' ⌈(2 * alpha)⁻¹⌉₊ < alpha := by
  have h2 : (0 : ℝ) < 2 * alpha := by linarith
  have h16 : (16 : ℝ) ≤ (2 * alpha)⁻¹ := by
    have hle : 2 * alpha ≤ 1 / 16 := by linarith
    have hinv : ((1 : ℝ) / 16)⁻¹ = 16 := by norm_num
    have h := inv_anti₀ h2 hle
    rw [hinv] at h
    exact h
  refine backgroundJetSmallness_lt_of_inv_le E' halpha ?_ (Nat.le_ceil _)
  have hcast : (16 : ℝ) ≤ ((⌈(2 * alpha)⁻¹⌉₊ : ℕ) : ℝ) := le_trans h16 (Nat.le_ceil _)
  exact_mod_cast hcast

theorem _root_.DifferentialGeometry.Geometry.Neck.not_le_backgroundJetSmallness_ceil {alpha : ℝ} (halpha : 0 < alpha)
    (hsmall : alpha < 1 / 32) :
    ¬ alpha ≤ Geometry.Metric.backgroundJetSmallness E' ⌈(2 * alpha)⁻¹⌉₊ :=
  not_le.mpr (backgroundJetSmallness_ceil_lt_self E' halpha hsmall)

end Threshold

section Tolerances

def _root_.DifferentialGeometry.Geometry.Neck.neckModelTolerance (alpha : ℝ) : ℝ :=
  min alpha (Geometry.Metric.backgroundJetSmallness (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊)

def _root_.DifferentialGeometry.Geometry.Neck.neckSourceTolerance (alpha : ℝ) : ℝ :=
  alpha / (Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
    ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1))

theorem _root_.DifferentialGeometry.Geometry.Neck.neckModelTolerance_pos {alpha : ℝ} (ha : 0 < alpha) : 0 < neckModelTolerance alpha :=
  lt_min ha (Geometry.Metric.backgroundJetSmallness_pos _ _)

theorem _root_.DifferentialGeometry.Geometry.Neck.neckModelTolerance_le (alpha : ℝ) : neckModelTolerance alpha ≤ alpha :=
  min_le_left _ _

theorem _root_.DifferentialGeometry.Geometry.Neck.neckModelTolerance_le_smallness (alpha : ℝ) :
    neckModelTolerance alpha ≤
      Geometry.Metric.backgroundJetSmallness (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ :=
  min_le_right _ _

theorem _root_.DifferentialGeometry.Geometry.Neck.neckSourceTolerance_pos {alpha : ℝ} (ha : 0 < alpha) : 0 < neckSourceTolerance alpha := by
  have hK : 0 < Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ :=
    Geometry.Metric.backgroundJetConstant_pos _ _
  have hfac : 0 < Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
      ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) := by positivity
  exact div_pos ha hfac

theorem _root_.DifferentialGeometry.Geometry.Neck.backgroundJetConstant_mul_le_of_le_neckSourceTolerance {alpha eps : ℝ} (ha : 0 < alpha)
    (heps : eps ≤ neckSourceTolerance alpha) :
    Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
      ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) * eps ≤ alpha := by
  have hK : 0 < Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ :=
    Geometry.Metric.backgroundJetConstant_pos _ _
  have hfac : 0 < Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
      ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) := by positivity
  have hmono := mul_le_mul_of_nonneg_left heps hfac.le
  have heq : Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
      ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) * neckSourceTolerance alpha = alpha := by
    rw [neckSourceTolerance, mul_div_cancel₀ _ hfac.ne']
  rw [heq] at hmono
  exact hmono

theorem _root_.DifferentialGeometry.Geometry.Neck.exists_model_tolerance (alpha : ℝ) (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11) :
    ∃ beta : ℝ, 0 < beta ∧ beta ≤ alpha ∧ beta < 1 / 11 ∧
      beta ≤ Geometry.Metric.backgroundJetSmallness (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ :=
  ⟨neckModelTolerance alpha, neckModelTolerance_pos ha, neckModelTolerance_le alpha,
    lt_of_le_of_lt (neckModelTolerance_le alpha) (by linarith),
    neckModelTolerance_le_smallness alpha⟩

theorem _root_.DifferentialGeometry.Geometry.Neck.exists_source_tolerance (alpha : ℝ) (ha : 0 < alpha) :
    ∃ eps₀ : ℝ, 0 < eps₀ ∧ ∀ eps, 0 ≤ eps → eps ≤ eps₀ →
      Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
        ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) * eps ≤ alpha :=
  ⟨neckSourceTolerance alpha, neckSourceTolerance_pos ha,
    fun _ _ heps => backgroundJetConstant_mul_le_of_le_neckSourceTolerance ha heps⟩

end Tolerances

def StrongNeck.mono {D : RealTimeInterval} {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
    {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D} {eps eps' : ℝ} {x : M} {t : ℝ}
    (neck : StrongNeck S eps x t) (heps : eps ≤ eps') (hsmall : eps' < 1 / 11) :
    StrongNeck S eps' x t where
  eps_pos := lt_of_lt_of_le neck.eps_pos heps
  eps_small := hsmall
  Q_pos := neck.Q_pos
  cylinder := neck.cylinder
  map := neck.map
  center := neck.center
  center_eq := neck.center_eq
  domain := by
    have hle : eps'⁻¹ ≤ eps⁻¹ := inv_anti₀ neck.eps_pos heps
    exact fun y hy => neck.domain (Set.prod_mono (subset_refl _)
      (Set.Ioo_subset_Ioo (neg_le_neg hle) hle) hy)
  time_domain := neck.time_domain
  comparison := by
    have hle : eps'⁻¹ ≤ eps⁻¹ := inv_anti₀ neck.eps_pos heps
    exact Geometry.Metric.Comparison.MetricComparisonOn.mono neck.comparison (Set.prod_mono (subset_refl _)
      (Set.Ioo_subset_Ioo (neg_le_neg hle) hle)) (Nat.ceil_mono hle) heps

theorem _root_.DifferentialGeometry.Geometry.Neck.neck_window_subset_of_le {alpha beta : ℝ} (hbeta : 0 < beta) (hle : beta ≤ alpha) :
    (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹ : Set Cylinder) ⊆
      Set.univ ×ˢ Set.Ioo (-beta⁻¹) beta⁻¹ := by
  have hinv : (2 * alpha)⁻¹ ≤ beta⁻¹ := inv_anti₀ hbeta
    (calc beta ≤ alpha := hle
          _ ≤ alpha + alpha := le_add_of_nonneg_right (hbeta.le.trans hle)
          _ = 2 * alpha := (two_mul alpha).symm)
  exact Set.prod_mono (subset_refl _) (Set.Ioo_subset_Ioo (neg_le_neg hinv) hinv)

section NeckTransport

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]

def StrongNeck.transport' {Dm : RealTimeInterval} {Sm : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P) Dm}
    {p : P} {t₀ : ℝ} {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D} {x : M}
    {t : ℝ} {alpha beta eps K : ℝ} {V : Set P} {times' : Set ℝ} {order' : ℕ}
    (nk : StrongNeck Sm beta p t₀) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn (rescaledMetric Sm t₀ (Sm.scalar t₀ p) nk.Q_pos)
      (rescaledMetric S t (S.scalar t x) hQ) Fmap V times' order' eps)
    (T : Geometry.Metric.MetricTransportedErrorTower cmp nk.cylinder.metric nk.map
      (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹) (Set.Icc (-1) 0)
      ⌈(2 * alpha)⁻¹⌉₊ K)
    (hsmall : 2 * alpha < 1 / 11) (hbeta_le : beta ≤ alpha) (hKeps : K * eps ≤ alpha)
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source)
    (htime : Set.Icc (t - (S.scalar t x)⁻¹) t ⊆ D.carrier)
    (hjet : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ (fun a => nk.comparison.jet b a y v)
            (Set.Icc (-1 : ℝ) 0) s) :
    StrongNeck S (2 * alpha) x t where
  eps_pos := by have := nk.eps_pos; linarith
  eps_small := hsmall
  Q_pos := hQ
  cylinder := nk.cylinder
  map := Geometry.Metric.partialDiffeomorphTransMixed nk.map Fmap
  center := nk.center
  center_eq := by
    change Fmap (nk.map (nk.center, 0)) = x
    rw [nk.center_eq, hbase]
  domain := by
    intro y hy
    refine Set.mem_inter (nk.domain (neck_window_subset_of_le nk.eps_pos hbeta_le hy)) ?_
    exact hVsource (hcore y hy)
  time_domain := htime
  comparison := by
    have hb : (0 : ℝ) < beta := nk.eps_pos
    have hsub := neck_window_subset_of_le (alpha := alpha) hb hbeta_le
    have horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ ⌈beta⁻¹⌉₊ :=
      Nat.ceil_mono (inv_anti₀ hb (by linarith))
    have hmapdiff : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        MDifferentiableAt Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel (nk.map : Cylinder → P) y := fun y hy =>
      nk.map.mdifferentiableAt (by simp) (nk.domain (hsub hy))
    exact Geometry.Metric.Comparison.MetricComparisonOn.mono
      (Geometry.Metric.Comparison.MetricComparisonOn.trans
        (Geometry.Metric.Comparison.MetricComparisonOn.mono nk.comparison hsub horder le_rfl) cmp T hcore
        hmapdiff (fun y hy => Fmap.mdifferentiableAt (by simp) (hVsource (hcore y hy))) hjet)
      (subset_refl _) le_rfl (by linarith)

def _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.transport' {gm : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P} {p : P}
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {x : M} {alpha beta eps K : ℝ} {V : Set P}
    {times' : Set ℝ} {order' : ℕ}
    (nk : SpatialNeck gm beta p) (hQ : 0 < metricScalarAt g x)
    (Fmap : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt gm p) nk.Q_pos gm)
      (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt g x) hQ g) Fmap V times' order' eps)
    (T : Geometry.Metric.MetricTransportedErrorTower cmp (fun _ => nk.cylinder.metric 0) nk.map
      (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹) {0} ⌈(2 * alpha)⁻¹⌉₊ K)
    (hsmall : 2 * alpha < 1 / 11) (hbeta_le : beta ≤ alpha) (hKeps : K * eps ≤ alpha)
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source) :
    SpatialNeck g (2 * alpha) x where
  eps_pos := by have := nk.eps_pos; linarith
  eps_small := hsmall
  Q_pos := hQ
  cylinder := nk.cylinder
  map := Geometry.Metric.partialDiffeomorphTransMixed nk.map Fmap
  center := nk.center
  center_eq := by
    change Fmap (nk.map (nk.center, 0)) = x
    rw [nk.center_eq, hbase]
  domain := by
    intro y hy
    refine Set.mem_inter (nk.domain (neck_window_subset_of_le nk.eps_pos hbeta_le hy)) ?_
    exact hVsource (hcore y hy)
  comparison := by
    have hb : (0 : ℝ) < beta := nk.eps_pos
    have hsub := neck_window_subset_of_le (alpha := alpha) hb hbeta_le
    have horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ ⌈beta⁻¹⌉₊ :=
      Nat.ceil_mono (inv_anti₀ hb (by linarith))
    have hmapdiff : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        MDifferentiableAt Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel (nk.map : Cylinder → P) y := fun y hy =>
      nk.map.mdifferentiableAt (by simp) (nk.domain (hsub hy))
    exact Geometry.Metric.Comparison.MetricComparisonOn.mono
      (Geometry.Metric.Comparison.MetricComparisonOn.trans
        (Geometry.Metric.Comparison.MetricComparisonOn.mono nk.comparison hsub horder le_rfl) cmp T hcore
        hmapdiff (fun y hy => Fmap.mdifferentiableAt (by simp) (hVsource (hcore y hy)))
        (fun _ _ _ _ _ _ _ => DifferentiableWithinAt.singleton))
      (subset_refl _) le_rfl (by linarith)

def StrongNeck.transportOfComparisons' {Dm : RealTimeInterval}
    {Sm : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P) Dm} {p : P} {D : RealTimeInterval}
    {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D} {x : M} {t : ℝ} {alpha beta eps : ℝ} {V : Set P}
    {order' : ℕ}
    (nk : StrongNeck Sm beta p 0) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn (rescaledMetric Sm 0 (Sm.scalar 0 p) nk.Q_pos)
      (rescaledMetric S t (S.scalar t x) hQ) Fmap V (Set.Icc (-1) 0) order' eps)
    (Phi : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ P) (hPhi : ∀ y, Phi y = nk.map y)
    (hsmall : 2 * alpha < 1 / 11) (heps : 0 ≤ eps)
    (hbeta_pos : 0 < beta) (hbeta_le : beta ≤ alpha)
    (hbeta_small : beta ≤
      Geometry.Metric.backgroundJetSmallness (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊)
    (hKeps : Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
      ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) * eps ≤ alpha)
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ order')
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source)
    (htime : Set.Icc (t - (S.scalar t x)⁻¹) t ⊆ D.carrier)
    (hdiff : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ
            (fun a => cmp.jet b a (Phi y) (fun q => mfderiv Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel Phi y (v q)))
            (Set.Icc (-1 : ℝ) 0) s)
    (hjet : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ (fun a => nk.comparison.jet b a y v)
            (Set.Icc (-1 : ℝ) 0) s) :
    StrongNeck S (2 * alpha) x t := by
  have hsub := neck_window_subset_of_le (alpha := alpha) hbeta_pos hbeta_le
  have horder2 : ⌈(2 * alpha)⁻¹⌉₊ ≤ ⌈beta⁻¹⌉₊ :=
    Nat.ceil_mono (inv_anti₀ hbeta_pos (by linarith))
  have hUopen : IsOpen (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹ : Set Cylinder) :=
    isOpen_univ.prod isOpen_Ioo
  have hV : ∀ y ∈ (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹ : Set Cylinder),
      Phi y ∈ V := by
    intro y hy
    rw [hPhi y]
    exact hcore y hy
  exact StrongNeck.transport' nk hQ Fmap cmp
    (Geometry.Metric.MetricTransportedErrorTower.ofPullbackCrossOfClose cmp nk.cylinder.metric Phi
      (nk.map : Cylinder → P) (fun y => (hPhi y).symm)
      (Geometry.Metric.Comparison.MetricComparisonOn.mono nk.comparison hsub horder2 le_rfl) hUopen hV
      horder heps hbeta_pos hbeta_small hdiff)
    hsmall hbeta_le hKeps hbase hcore hVsource htime hjet

def _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.transportOfComparisons' {gm : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P} {p : P}
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {x : M} {alpha beta eps : ℝ} {V : Set P} {order' : ℕ}
    (nk : SpatialNeck gm beta p) (hQ : 0 < metricScalarAt g x)
    (Fmap : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt gm p) nk.Q_pos gm)
      (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt g x) hQ g) Fmap V {0} order' eps)
    (Phi : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ P) (hPhi : ∀ y, Phi y = nk.map y)
    (hsmall : 2 * alpha < 1 / 11) (heps : 0 ≤ eps)
    (hbeta_pos : 0 < beta) (hbeta_le : beta ≤ alpha)
    (hbeta_small : beta ≤
      Geometry.Metric.backgroundJetSmallness (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊)
    (hKeps : Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
      ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) * eps ≤ alpha)
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ order')
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source) :
    SpatialNeck g (2 * alpha) x := by
  have hsub := neck_window_subset_of_le (alpha := alpha) hbeta_pos hbeta_le
  have horder2 : ⌈(2 * alpha)⁻¹⌉₊ ≤ ⌈beta⁻¹⌉₊ :=
    Nat.ceil_mono (inv_anti₀ hbeta_pos (by linarith))
  have hUopen : IsOpen (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹ : Set Cylinder) :=
    isOpen_univ.prod isOpen_Ioo
  have hV : ∀ y ∈ (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹ : Set Cylinder),
      Phi y ∈ V := by
    intro y hy
    rw [hPhi y]
    exact hcore y hy
  exact SpatialNeck.transport' nk hQ Fmap cmp
    (Geometry.Metric.MetricTransportedErrorTower.ofPullbackCrossOfClose cmp (fun _ => nk.cylinder.metric 0) Phi
      (nk.map : Cylinder → P) (fun y => (hPhi y).symm)
      (Geometry.Metric.Comparison.MetricComparisonOn.mono nk.comparison hsub horder2 le_rfl) hUopen hV
      horder heps hbeta_pos hbeta_small
      (fun _ _ _ _ _ _ _ => DifferentiableWithinAt.singleton))
    hsmall hbeta_le hKeps hbase hcore hVsource

def StrongNeck.transportOfComparisonsOfTolerances {Dm : RealTimeInterval}
    {Sm : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P) Dm} {p : P} {D : RealTimeInterval}
    {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D} {x : M} {t : ℝ} {alpha eps : ℝ} {V : Set P}
    {order' : ℕ}
    (nk : StrongNeck Sm (neckModelTolerance alpha) p 0) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn (rescaledMetric Sm 0 (Sm.scalar 0 p) nk.Q_pos)
      (rescaledMetric S t (S.scalar t x) hQ) Fmap V (Set.Icc (-1) 0) order' eps)
    (Phi : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ P) (hPhi : ∀ y, Phi y = nk.map y)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : 0 ≤ eps) (heps' : eps ≤ neckSourceTolerance alpha)
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ order')
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source)
    (htime : Set.Icc (t - (S.scalar t x)⁻¹) t ⊆ D.carrier)
    (hdiff : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ
            (fun a => cmp.jet b a (Phi y) (fun q => mfderiv Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel Phi y (v q)))
            (Set.Icc (-1 : ℝ) 0) s)
    (hjet : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ (fun a => nk.comparison.jet b a y v)
            (Set.Icc (-1 : ℝ) 0) s) :
    StrongNeck S (2 * alpha) x t :=
  StrongNeck.transportOfComparisons' nk hQ Fmap cmp Phi hPhi hsmall heps
    (neckModelTolerance_pos ha) (neckModelTolerance_le alpha)
    (neckModelTolerance_le_smallness alpha)
    (backgroundJetConstant_mul_le_of_le_neckSourceTolerance ha heps') horder hbase hcore hVsource
    htime hdiff hjet

def _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.transportOfComparisonsOfTolerances {gm : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P} {p : P}
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {x : M} {alpha eps : ℝ} {V : Set P} {order' : ℕ}
    (nk : SpatialNeck gm (neckModelTolerance alpha) p) (hQ : 0 < metricScalarAt g x)
    (Fmap : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt gm p) nk.Q_pos gm)
      (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt g x) hQ g) Fmap V {0} order' eps)
    (Phi : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ P) (hPhi : ∀ y, Phi y = nk.map y)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : 0 ≤ eps) (heps' : eps ≤ neckSourceTolerance alpha)
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ order')
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source) :
    SpatialNeck g (2 * alpha) x :=
  SpatialNeck.transportOfComparisons' nk hQ Fmap cmp Phi hPhi hsmall heps
    (neckModelTolerance_pos ha) (neckModelTolerance_le alpha)
    (neckModelTolerance_le_smallness alpha)
    (backgroundJetConstant_mul_le_of_le_neckSourceTolerance ha heps') horder hbase hcore hVsource

end NeckTransport

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
