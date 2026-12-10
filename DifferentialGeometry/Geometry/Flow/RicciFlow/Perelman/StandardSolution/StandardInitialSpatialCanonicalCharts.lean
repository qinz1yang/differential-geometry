module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetime
public import DifferentialGeometry.Geometry.Neck.SpatialIsometry
public import DifferentialGeometry.Geometry.Neck.EndNeckPerturbation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialSpatialCanonical
public import DifferentialGeometry.Geometry.Neck.EndNeckDatum
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Neck.NormalizedDatum

public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {x : M}

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Perelman.StandardSolution

open Function DifferentialGeometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Homotopy.LoopModel

theorem nonempty_spatialNeck_of_metric_close_of_far
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 40000) (hηeps : 20000 * η ≤ eps)
    (hclose : ∀ j ≤ ⌈eps⁻¹⌉₊, ∀ y, metricDerivNorm j g DifferentialGeometry.Geometry.Neck.metric DifferentialGeometry.Geometry.Neck.metric y ≤ η / 2)
    {x : ThreeSpace} (hx : transitionEnd + eps⁻¹ + 1 < ‖x‖) :
    Nonempty (SpatialNeck g eps x) := by
  let e := StandardCap.pointedInitialRotation x
  have he : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (e : ThreeSpace → ThreeSpace) :=
    e.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  let g' := pullbackMetricOfInjectiveLocalDiffeomorph g e he e.injective
  have hmet := metric_pullback_linearIsometryEquiv_eq e he
  have hclose' : metricDerivENormSupOn (DifferentialGeometry.Geometry.Neck.endNeckMap ‖x‖ eps '' controlledCylinder eps)
      ⌈eps⁻¹⌉₊ g' DifferentialGeometry.Geometry.Neck.metric DifferentialGeometry.Geometry.Neck.metric < ENNReal.ofReal η := by
    apply lt_of_le_of_lt _ ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη))
    refine iSup_le fun j => iSup_le fun hj => iSup_le fun y => iSup_le fun _ => ?_
    apply ENNReal.ofReal_le_ofReal
    rw [← hmet, metricDerivNorm_pullbackMetricOfInjectiveLocalDiffeomorph]
    exact hclose j hj (e y)
  obtain ⟨nk', _, _⟩ := exists_end_spatialNeck_of_metric_close ‖x‖ eps heps hsmall hx g'
    hη hηsmall hηeps hclose'
  obtain ⟨nk, _, _, _⟩ := nk'.exists_image_of_local_isometry (e : ThreeSpace → ThreeSpace) he
    e.injective (fun y v w => (pullbackMetricOfInjectiveLocalDiffeomorph_inner g _ he
      e.injective y v w))
  have hcenter : e (‖x‖ • (spherePoint : ThreeSpace)) = x := by
    have h := StandardCap.pointedInitialRotation_center x
    rw [StandardCap.initialPolarDiffeomorph_apply, add_zero] at h
    rw [LinearIsometryEquiv.map_smul]
    exact h
  rw [hcenter] at nk
  exact ⟨nk⟩

theorem exists_uniform_spatialCanonicalWitness_of_metric_close
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) (B K G : ℝ) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧
      ∀ g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace,
        (∀ y, 1 ≤ metricScalarAt g y ∧ metricScalarAt g y ≤ B) →
        (∀ y, Real.sqrt (normSq0S g y 4 (metricRm04 g y)) ≤ K) →
        (∀ y (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
          |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) y v)| ≤
            G * Real.sqrt (g.inner y v v)) →
        (∀ j ≤ ⌈eps⁻¹⌉₊, ∀ y, metricDerivNorm j g DifferentialGeometry.Geometry.Neck.metric DifferentialGeometry.Geometry.Neck.metric y ≤ η) →
        ∀ x, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C C x, W.capTubeHasNeckChart eps := by
  obtain ⟨r, C1, C2, hr, hC2, htip⟩ :=
    exists_uniform_tip_spatialCanonicalWitness_of_metric_close heps hsmall B K G
  obtain ⟨Cn, hCn, hneck⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.exists_uniform_spatialNeck_canonicalWitness.{0} B K G
  set η₀ := min (1 / 40000) (eps / 20000) with hη₀def
  have hη₀ : 0 < η₀ := lt_min (by norm_num) (by positivity)
  have hη₀small : η₀ ≤ 1 / 40000 := min_le_left _ _
  have hη₀eps : 20000 * η₀ ≤ eps := by
    have h := min_le_right (1 / 40000 : ℝ) (eps / 20000)
    linarith
  set C := max 9 (max C1 (max C2 Cn)) with hCdef
  have h9 : (9 : ℝ) ≤ C := le_max_left _ _
  have hC1 : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2' : C2 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCn' : Cn ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨η₀ / 2, C, half_pos hη₀, by linarith, ?_⟩
  intro g hR hRm hG hclose x
  by_cases hx : ‖x‖ ≤ (r + 1) / 10
  · obtain ⟨W, hW⟩ := htip g hR hRm hclose x hx (hG x)
    exact ⟨W.enlargeConstants hC1 hC2', hW.enlarge_constants hC1 hC2'⟩
  · have hfar : transitionEnd + eps⁻¹ + 1 < ‖x‖ := by linarith
    obtain ⟨nk⟩ := nonempty_spatialNeck_of_metric_close_of_far heps hsmall g hη₀ hη₀small
      hη₀eps hclose hfar
    obtain ⟨W, hW⟩ := hneck nk hR hRm (hG x)
    exact ⟨W.enlargeConstants h9 hCn', hW.enlarge_constants h9 hCn'⟩

end DifferentialGeometry.RicciFlow.Perelman.StandardSolution

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Topology.Homotopy.LoopModel

theorem StandardSolution.exists_initial_spatialCanonicalWitness_with_cap_neck_charts
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) :
    ∃ τ C : ℝ, 0 < τ ∧ 1 ≤ C ∧ ∀ (S : StandardSolution) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      t ∈ Icc 0 τ →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.val.metric t) eps C C x, W.capTubeHasNeckChart eps := by
  obtain ⟨α, hα, K, hK, hcurv⟩ := standard_uniform_initial_curvature_control
  have hhalf : ENNReal.ofReal (1 / 2) < uniformStandardLifetime := by
    rw [uniformStandardLifetime_eq_one, ← _root_.ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  obtain ⟨Cd, hCd, hder⟩ :=
    uniformStandardLifetime_curvature_derivative_bounds_closed (1 / 2) (by norm_num) hhalf 1
  obtain ⟨η, C, hη, hC, hstatic⟩ :=
    Perelman.StandardSolution.exists_uniform_spatialCanonicalWitness_of_metric_close heps hsmall
      (9 * K) K (9 * Cd)
  obtain ⟨α₂, hα₂, _, _, _, L, _, hL, hstd⟩ := standard_uniform_fixed_cap_metric_bounds
  set k := ⌈eps⁻¹⌉₊ with hkdef
  set Lsum := ∑ j ∈ Finset.range (k + 1), L j with hLsum
  have hLsum0 : 0 ≤ Lsum := Finset.sum_nonneg fun j _ => hL j
  set τ := min α (min α₂ (min (1 / 2) (η / (Lsum + 1)))) with hτdef
  have hτ : 0 < τ := lt_min hα (lt_min hα₂ (lt_min (by norm_num) (by positivity)))
  have hτα : τ ≤ α := min_le_left _ _
  have hτα₂ : τ ≤ α₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hτhalf : τ ≤ 1 / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hτη : τ ≤ η / (Lsum + 1) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨τ, C, hτ, hC, ?_⟩
  intro S x t ht
  have hlife : ENNReal.ofReal τ < S.val.lifetime := by
    rw [S.lifetime_eq_one, ← _root_.ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have hdom : t ∈ S.val.domain := by
    refine (mem_lifetimeInterval_carrier S.val.lifetime S.val.lifetime_pos t).mpr ⟨ht.1, ?_⟩
    exact (ENNReal.ofReal_le_ofReal ht.2).trans_lt hlife
  have hRm : ∀ y, Real.sqrt (normSq0S (S.val.metric t) y 4 (metricRm04 (S.val.metric t) y)) ≤ K :=
    fun y => hcurv S.val τ hτ.le hτα hlife t ht y
  have hR : ∀ y, 1 ≤ metricScalarAt (S.val.metric t) y ∧
      metricScalarAt (S.val.metric t) y ≤ 9 * K := by
    intro y
    refine ⟨S.val.one_le_scalar t hdom y, ?_⟩
    have hrm := hRm y
    rw [metricRm04_apply] at hrm
    have habs := scalar_abs_le_rm (S.val.metric t) y
    have hdim : (Module.finrank ℝ (TangentSpace (𝓡 3) y) : ℝ) = 3 := by
      rw [show Module.finrank ℝ (TangentSpace (𝓡 3) y) = 3 from finrank_euclideanSpace_fin]
      norm_num
    rw [hdim] at habs
    have hle : (3 : ℝ) ^ 2 *
        Real.sqrt (normSq0S (S.val.metric t) y 4 (metricRm04At (S.val.metric t) y)) ≤ 9 * K := by
      nlinarith
    exact (le_abs_self _).trans (habs.trans hle)
  have hG : ∀ y (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
      |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt (S.val.metric t)) y v)| ≤
        9 * Cd * Real.sqrt ((S.val.metric t).inner y v v) := by
    intro y v
    have h := Perelman.CanonicalNeighborhood.abs_scalarDifferential_le S.val.toSolutionOn t y v
    have hd := hder S 1 le_rfl t ⟨ht.1, ht.2.trans hτhalf⟩ y
    have hdim : (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 = 9 := by
      rw [show Module.finrank ℝ ThreeSpace = 3 from finrank_euclideanSpace_fin]
      norm_num
    rw [hdim] at h
    refine h.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)) (by norm_num)
  have hclose : ∀ j ≤ k, ∀ y,
      metricDerivNorm j (S.val.metric t) DifferentialGeometry.Geometry.Neck.metric DifferentialGeometry.Geometry.Neck.metric y ≤ η := by
    intro j hj y
    have hm := (hstd S.val τ hτ.le hτα₂ hlife).2.2 j t ht 0 ⟨le_rfl, hτ.le⟩ y
    rw [S.val.initial, sub_zero, abs_of_nonneg ht.1] at hm
    have hLj : L j ≤ Lsum := Finset.single_le_sum (fun i _ => hL i)
      (Finset.mem_range.mpr (by omega))
    have ht' : t ≤ η / (Lsum + 1) := ht.2.trans hτη
    have h1 : L j * t ≤ Lsum * t := mul_le_mul_of_nonneg_right hLj ht.1
    have h2 : Lsum * t ≤ η := by
      rw [le_div_iff₀ (by linarith)] at ht'
      nlinarith
    linarith
  exact hstatic (S.val.metric t) hR hRm hG hclose x

end DifferentialGeometry.RicciFlow
