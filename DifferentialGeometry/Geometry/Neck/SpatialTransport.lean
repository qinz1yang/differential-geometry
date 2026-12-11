module

public import DifferentialGeometry.Geometry.Neck.Spatial
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonComposition

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

section Threshold

variable (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem two_mul_sq_le_three_halves_pow {n : ℕ} (hn : 16 ≤ n) :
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

theorem sqrt_add_two_le_backgroundJetBudget (order : ℕ) :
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

theorem backgroundJetSmallness_le_inv_sqrt (order : ℕ) :
    Geometry.Metric.backgroundJetSmallness E' order ≤ (Real.sqrt ((3 / 2 : ℝ) ^ (2 + order)))⁻¹ := by
  have hpos : (0 : ℝ) < Real.sqrt ((3 / 2 : ℝ) ^ (2 + order)) :=
    Real.sqrt_pos.mpr (by positivity)
  refine le_trans (Geometry.Metric.backgroundJetSmallness_le_inv E' order) (inv_anti₀ hpos ?_)
  have h := sqrt_add_two_le_backgroundJetBudget E' order
  linarith

theorem backgroundJetSmallness_lt_of_inv_le {alpha : ℝ} (halpha : 0 < alpha) {n : ℕ}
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

theorem backgroundJetSmallness_ceil_lt_self {alpha : ℝ} (halpha : 0 < alpha)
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

theorem not_le_backgroundJetSmallness_ceil {alpha : ℝ} (halpha : 0 < alpha)
    (hsmall : alpha < 1 / 32) :
    ¬ alpha ≤ Geometry.Metric.backgroundJetSmallness E' ⌈(2 * alpha)⁻¹⌉₊ :=
  not_le.mpr (backgroundJetSmallness_ceil_lt_self E' halpha hsmall)

end Threshold

section Tolerances

def neckModelTolerance (alpha : ℝ) : ℝ :=
  min alpha (Geometry.Metric.backgroundJetSmallness (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊)

def neckSourceTolerance (alpha : ℝ) : ℝ :=
  alpha / (Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
    ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1))

theorem neckModelTolerance_pos {alpha : ℝ} (ha : 0 < alpha) : 0 < neckModelTolerance alpha :=
  lt_min ha (Geometry.Metric.backgroundJetSmallness_pos _ _)

theorem neckModelTolerance_le (alpha : ℝ) : neckModelTolerance alpha ≤ alpha :=
  min_le_left _ _

theorem neckModelTolerance_le_smallness (alpha : ℝ) :
    neckModelTolerance alpha ≤
      Geometry.Metric.backgroundJetSmallness (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ :=
  min_le_right _ _

theorem neckSourceTolerance_pos {alpha : ℝ} (ha : 0 < alpha) : 0 < neckSourceTolerance alpha := by
  have hK : 0 < Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ :=
    Geometry.Metric.backgroundJetConstant_pos _ _
  have hfac : 0 < Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
      ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) := by positivity
  exact div_pos ha hfac

theorem backgroundJetConstant_mul_le_of_le_neckSourceTolerance {alpha eps : ℝ} (ha : 0 < alpha)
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

theorem exists_model_tolerance (alpha : ℝ) (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11) :
    ∃ beta : ℝ, 0 < beta ∧ beta ≤ alpha ∧ beta < 1 / 11 ∧
      beta ≤ Geometry.Metric.backgroundJetSmallness (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ :=
  ⟨neckModelTolerance alpha, neckModelTolerance_pos ha, neckModelTolerance_le alpha,
    lt_of_le_of_lt (neckModelTolerance_le alpha) (by linarith),
    neckModelTolerance_le_smallness alpha⟩

theorem exists_source_tolerance (alpha : ℝ) (ha : 0 < alpha) :
    ∃ eps₀ : ℝ, 0 < eps₀ ∧ ∀ eps, 0 ≤ eps → eps ≤ eps₀ →
      Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
        ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) * eps ≤ alpha :=
  ⟨neckSourceTolerance alpha, neckSourceTolerance_pos ha,
    fun _ _ heps => backgroundJetConstant_mul_le_of_le_neckSourceTolerance ha heps⟩

end Tolerances

theorem neck_window_subset_of_le {alpha beta : ℝ} (hbeta : 0 < beta) (hle : beta ≤ alpha) :
    (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹ : Set Cylinder) ⊆
      Set.univ ×ˢ Set.Ioo (-beta⁻¹) beta⁻¹ := by
  have hinv : (2 * alpha)⁻¹ ≤ beta⁻¹ := inv_anti₀ hbeta
    (calc beta ≤ alpha := hle
          _ ≤ alpha + alpha := le_add_of_nonneg_right (hbeta.le.trans hle)
          _ = 2 * alpha := (two_mul alpha).symm)
  exact Set.prod_mono (subset_refl _) (Set.Ioo_subset_Ioo (neg_le_neg hinv) hinv)

theorem center_mem_neckWindow {eps : ℝ} (heps : 0 < eps) (c : Sphere 2) :
    ((c, 0) : Cylinder) ∈ (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹ : Set Cylinder) :=
  ⟨trivial, neg_neg_of_pos (inv_pos.mpr heps), inv_pos.mpr heps⟩

section NeckTransport

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]

omit [T2Space M] [SigmaCompactSpace M] [T2Space P] [SigmaCompactSpace P] in
def SpatialNeck.transport' {gm : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P} {p : P}
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x : M} {alpha beta eps K : ℝ} {V : Set P}
    {times' : Set ℝ} {order' : ℕ}
    (nk : SpatialNeck gm beta p) (hQ : 0 < metricScalarAt g x)
    (Fmap : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (cmp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt gm p) nk.Q_pos gm)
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
        MDifferentiableAt CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (nk.map : Cylinder → P) y := fun y hy =>
      nk.map.mdifferentiableAt (by simp) (nk.domain (hsub hy))
    exact (((nk.comparison).mono hsub horder le_rfl).trans cmp T hcore
      hmapdiff (fun y hy => Fmap.mdifferentiableAt (by simp) (hVsource (hcore y hy)))
      (fun _ _ _ _ _ _ _ => DifferentiableWithinAt.singleton)).mono
      (subset_refl _) le_rfl (by linarith)

omit [T2Space M] [SigmaCompactSpace M] [SigmaCompactSpace P] in
theorem SpatialNeck.exists_transport_of_local_comparisons
    {gm : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P} {p : P}
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x : M} {alpha eps : ℝ} {V : Set P} {order' : ℕ}
    (nk : SpatialNeck gm (neckModelTolerance alpha) p) (hQ : 0 < metricScalarAt g x)
    (Fmap : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (cmp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt gm p) nk.Q_pos gm)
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
    DifferentialGeometry.Analysis.exists_mfd_bump (I := CylinderModel) hK U.isOpen hKU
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
    ((nk.comparison).mono hsub hord le_rfl)
    horder heps (neckModelTolerance_pos ha) (neckModelTolerance_le_smallness alpha) (by
      intro b s hs z hz v
      have hs0 : s = 0 := hs
      subst s
      exact DifferentiableWithinAt.singleton)
  exact ⟨SpatialNeck.transport' nk hQ Fmap cmp T hsmall (neckModelTolerance_le alpha)
    (backgroundJetConstant_mul_le_of_le_neckSourceTolerance ha heps') hbase
    (fun y hy => houter y (hWU hy)) hVsource, rfl⟩

end NeckTransport

end DifferentialGeometry.Geometry.Neck
