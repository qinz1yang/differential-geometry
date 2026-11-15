module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckTransportDecoupled
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComparisonJetDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackgroundJetTransfer
public import DifferentialGeometry.Geometry.Metric.Convergence.MetricComparisonTowerNonempty
public import DifferentialGeometry.Geometry.Metric.Convergence.PartialPullbackComparison
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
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
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u



variable {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private def StrongNeck.ofComparison
    {Dm : RealTimeInterval} {Sm : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P) Dm}
    {p : P} {t₀ : ℝ} {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D}
    {x : M} {t alpha beta : ℝ} {V : Set P}
    (nk : StrongNeck Sm beta p t₀) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (comp : Geometry.Metric.Comparison.MetricComparisonOn nk.cylinder.metric
      (rescaledMetric S t (S.scalar t x) hQ)
      (fun y => Fmap (nk.map y))
      (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹)
      (Set.Icc (-1) 0) ⌈(2 * alpha)⁻¹⌉₊ (2 * alpha))
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11) (hbeta_le : beta ≤ alpha)
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source)
    (htime : Set.Icc (t - (S.scalar t x)⁻¹) t ⊆ D.carrier) :
    StrongNeck S (2 * alpha) x t where
  eps_pos := by positivity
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
    exact ⟨nk.domain (neck_window_subset_of_le nk.eps_pos hbeta_le hy),
      hVsource (hcore y hy)⟩
  time_domain := htime
  comparison := comp

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.exists_transport_of_local_comparisons
    {Dm : RealTimeInterval} {Sm : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P) Dm}
    {p : P} {t₀ : ℝ} {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D}
    {x : M} {t alpha eps : ℝ} {V : Set P} {order' : ℕ}
    (nk : StrongNeck Sm (neckModelTolerance alpha) p t₀) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn (rescaledMetric Sm t₀ (Sm.scalar t₀ p) nk.Q_pos)
      (rescaledMetric S t (S.scalar t x) hQ) Fmap V (Set.Icc (-1) 0) order' eps)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : 0 ≤ eps) (heps' : eps ≤ neckSourceTolerance alpha)
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ order')
    (hbase : Fmap p = x)
    (houter : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-alpha⁻¹) alpha⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source)
    (htime : Set.Icc (t - (S.scalar t x)⁻¹) t ⊆ D.carrier)
    (hdiff : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 →
      ∀ z ∈ nk.map '' (Set.univ ×ˢ Set.Ioo (-alpha⁻¹) alpha⁻¹),
      ∀ v : Fin 2 → TangentSpace Topology.Manifold.ThreeSpaceModel z,
        DifferentiableWithinAt ℝ (fun a => cmp.jet b a z v) (Set.Icc (-1 : ℝ) 0) s)
    (hjet : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ (fun a => nk.comparison.jet b a y v)
            (Set.Icc (-1 : ℝ) 0) s) :
    ∃ nk' : StrongNeck S (2 * alpha) x t,
      nk'.map = Geometry.Metric.partialDiffeomorphTransMixed nk.map Fmap := by
  let U : TopologicalSpace.Opens Cylinder :=
    ⟨Set.univ ×ˢ Set.Ioo (-alpha⁻¹) alpha⁻¹, isOpen_univ.prod isOpen_Ioo⟩
  let W : TopologicalSpace.Opens Cylinder :=
    ⟨Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, isOpen_univ.prod isOpen_Ioo⟩
  let K : Set Cylinder := Set.univ ×ˢ Set.Icc (-(2 * alpha)⁻¹) (2 * alpha)⁻¹
  have hrad : (2 * alpha)⁻¹ < alpha⁻¹ := inv_strictAnti₀ ha (by linarith)
  have hne : -(2 * alpha)⁻¹ ≠ (2 * alpha)⁻¹ := by
    have hpos2 : (0 : ℝ) < (2 * alpha)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hWK : IsCompact (closure (W : Set Cylinder)) := by
    have hclosure : closure (W : Set Cylinder) = K := by
      change closure (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹) =
        Set.univ ×ˢ Set.Icc (-(2 * alpha)⁻¹) (2 * alpha)⁻¹
      rw [closure_prod_eq, closure_univ, closure_Ioo hne]
    rw [hclosure]
    exact isCompact_univ.prod isCompact_Icc
  have hWKU : closure (W : Set Cylinder) ⊆ U := by
    have hclosure : closure (W : Set Cylinder) = K := by
      change closure (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹) =
        Set.univ ×ˢ Set.Icc (-(2 * alpha)⁻¹) (2 * alpha)⁻¹
      rw [closure_prod_eq, closure_univ, closure_Ioo hne]
    rw [hclosure]
    intro y hy
    exact ⟨hy.1, lt_of_lt_of_le (neg_lt_neg hrad) hy.2.1, lt_of_le_of_lt hy.2.2 hrad⟩
  have hWU : (W : Set Cylinder) ⊆ U := by
    intro y hy
    exact ⟨hy.1, lt_trans (neg_lt_neg hrad) hy.2.1, lt_trans hy.2.2 hrad⟩
  have hU : (U : Set Cylinder) ⊆ nk.map.source := by
    apply Set.Subset.trans ?_ nk.domain
    have hr := inv_anti₀ (neckModelTolerance_pos ha) (neckModelTolerance_le alpha)
    exact Set.prod_mono (subset_refl _) (Set.Ioo_subset_Ioo (neg_le_neg hr) hr)
  have hsub : (W : Set Cylinder) ⊆
      Set.univ ×ˢ Set.Ioo (-(neckModelTolerance alpha)⁻¹) (neckModelTolerance alpha)⁻¹ :=
    neck_window_subset_of_le (neckModelTolerance_pos ha) (neckModelTolerance_le alpha)
  have hord : ⌈(2 * alpha)⁻¹⌉₊ ≤ ⌈(neckModelTolerance alpha)⁻¹⌉₊ :=
    Nat.ceil_mono (inv_anti₀ (neckModelTolerance_pos ha)
      ((neckModelTolerance_le alpha).trans (by linarith)))
  let C : Geometry.Metric.Comparison.MetricComparisonOn nk.cylinder.metric
      (rescaledMetric Sm t₀ (Sm.scalar t₀ p) nk.Q_pos) nk.map
      (W : Set Cylinder) (Set.Icc (-1) 0) ⌈(2 * alpha)⁻¹⌉₊ (neckModelTolerance alpha) :=
    Geometry.Metric.Comparison.MetricComparisonOn.mono nk.comparison hsub hord le_rfl
  have hsmall' : neckModelTolerance alpha ≤
      DifferentialGeometry.Geometry.Metric.backgroundJetSmallness
        (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ := by
    exact neckModelTolerance_le_smallness alpha
  have hC : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ (W : Set Cylinder), ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
        DifferentiableWithinAt ℝ (fun a => C.jet b a y v) (Set.Icc (-1 : ℝ) 0) s := by
    intro b s hs hu y hy v
    dsimp only [C, Geometry.Metric.Comparison.MetricComparisonOn.mono]
    exact hjet b s hs hu y hy v
  have hC' : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 →
      ∀ z ∈ nk.map '' (U : Set Cylinder), ∀ v : Fin 2 → TangentSpace Topology.Manifold.ThreeSpaceModel z,
        DifferentiableWithinAt ℝ (fun a => cmp.jet b a z v) (Set.Icc (-1 : ℝ) 0) s := by
    intro b s hs z hz v
    exact hdiff b s hs z hz v
  obtain ⟨comp⟩ := Geometry.Metric.Comparison.MetricComparisonOn.exists_trans_on_open
    (Phi := nk.map) (F := Fmap) (U := U) (W := W)
    hU hWU (fun y hy => houter y hy) hVsource C cmp horder heps
    (neckModelTolerance_pos ha) hsmall' hC hC' hWK hWKU
  have hdelta : neckModelTolerance alpha +
      DifferentialGeometry.Geometry.Metric.backgroundJetConstant
        (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
        ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) * eps ≤ 2 * alpha := by
    have hbeta : neckModelTolerance alpha ≤ alpha := neckModelTolerance_le alpha
    have hconst : DifferentialGeometry.Geometry.Metric.backgroundJetConstant
        (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
        ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) * eps ≤ alpha := by
      exact backgroundJetConstant_mul_le_of_le_neckSourceTolerance ha heps'
    linarith
  have comp' : Geometry.Metric.Comparison.MetricComparisonOn nk.cylinder.metric
      (rescaledMetric S t (S.scalar t x) hQ) (fun y => Fmap (nk.map y))
      (W : Set Cylinder) (Set.Icc (-1) 0) ⌈(2 * alpha)⁻¹⌉₊ (2 * alpha) :=
    Geometry.Metric.Comparison.MetricComparisonOn.mono comp le_rfl le_rfl hdelta
  exact ⟨StrongNeck.ofComparison nk hQ Fmap comp' ha hsmall
    (neckModelTolerance_le alpha) hbase (fun y hy => houter y (hWU hy)) hVsource htime, rfl⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_transport_of_local_comparisons
    {gm : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P} {p : P}
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {x : M} {alpha eps : ℝ} {V : Set P} {order' : ℕ}
    (nk : SpatialNeck gm (neckModelTolerance alpha) p) (hQ : 0 < metricScalarAt g x)
    (Fmap : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt gm p) nk.Q_pos gm)
      (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt g x) hQ g) Fmap V {0} order' eps)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : 0 ≤ eps) (heps' : eps ≤ neckSourceTolerance alpha)
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ order')
    (hbase : Fmap p = x)
    (houter : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-alpha⁻¹) alpha⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source) :
    ∃ nk' : SpatialNeck g (2 * alpha) x,
      nk'.map = Geometry.Metric.partialDiffeomorphTransMixed nk.map Fmap := by
  let U : TopologicalSpace.Opens Cylinder :=
    ⟨Set.univ ×ˢ Set.Ioo (-alpha⁻¹) alpha⁻¹, isOpen_univ.prod isOpen_Ioo⟩
  let W : TopologicalSpace.Opens Cylinder :=
    ⟨Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, isOpen_univ.prod isOpen_Ioo⟩
  let K : Set Cylinder := Set.univ ×ˢ Set.Icc (-(2 * alpha)⁻¹) (2 * alpha)⁻¹
  have hrad : (2 * alpha)⁻¹ < alpha⁻¹ := inv_strictAnti₀ ha (by linarith)
  have hKU : K ⊆ U := by
    intro y hy
    exact ⟨hy.1, lt_of_lt_of_le (neg_lt_neg hrad) hy.2.1,
      lt_of_le_of_lt hy.2.2 hrad⟩
  have hWK : (W : Set Cylinder) ⊆ K :=
    Set.prod_mono (subset_refl _) Set.Ioo_subset_Icc_self
  have hWU : (W : Set Cylinder) ⊆ U := hWK.trans hKU
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  obtain ⟨chi, hchi, _hcompact, hone, hsupp, _hrange⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := Geometry.Neck.CylinderModel) hK U.isOpen hKU
  have hchiW : EqOn chi (fun _ => 1) W := by
    intro y hy
    exact subset_of_mem_nhdsSet hone (hWK hy)
  have hU : (U : Set Cylinder) ⊆ nk.map.source := by
    apply Set.Subset.trans ?_ nk.domain
    have hr := inv_anti₀ (neckModelTolerance_pos ha) (neckModelTolerance_le alpha)
    exact Set.prod_mono (subset_refl _) (Set.Ioo_subset_Ioo (neg_le_neg hr) hr)
  have hsub : (W : Set Cylinder) ⊆
      Set.univ ×ˢ Set.Ioo (-(neckModelTolerance alpha)⁻¹) (neckModelTolerance alpha)⁻¹ :=
    neck_window_subset_of_le (neckModelTolerance_pos ha) (neckModelTolerance_le alpha)
  have hord : ⌈(2 * alpha)⁻¹⌉₊ ≤ ⌈(neckModelTolerance alpha)⁻¹⌉₊ :=
    Nat.ceil_mono (inv_anti₀ (neckModelTolerance_pos ha)
      ((neckModelTolerance_le alpha).trans (by linarith)))
  obtain ⟨T⟩ := Geometry.Metric.MetricTransportedErrorTower.nonempty_of_partial_pullback cmp
    (fun _ => nk.cylinder.metric 0) nk.map U W hU hWU houter chi hchi hsupp hchiW
    (Geometry.Metric.Comparison.MetricComparisonOn.mono nk.comparison hsub hord le_rfl)
    horder heps (neckModelTolerance_pos ha) (neckModelTolerance_le_smallness alpha) (by
      intro b s hs z hz v
      have hs0 : s = 0 := hs
      subst s
      exact DifferentiableWithinAt.singleton)
  exact ⟨SpatialNeck.transport' nk hQ Fmap cmp T hsmall (neckModelTolerance_le alpha)
    (backgroundJetConstant_mul_le_of_le_neckSourceTolerance ha heps') hbase
    (fun y hy => houter y (hWU hy)) hVsource, rfl⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
