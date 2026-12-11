module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessProjection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedBufferedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.HighCurvatureModels
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness

@[expose] public section

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

private theorem nonempty_positiveAge_tangentOrientation :
    Nonempty (DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (EuclideanSpace ℝ (Fin 3))) := by
  let e := (finCongr (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)).symm
  let o := DifferentialGeometry.Topology.Manifold.euclideanSmoothOrientation
    (EuclideanSpace ℝ (Fin 3))
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) e
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation))
  obtain ⟨O, _⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
      (𝓡 3) o
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  let O₃ : DifferentialGeometry.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 :=
    cast (congrArg (fun n =>
      DifferentialGeometry.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) hdim) O
  exact ⟨{ orientation := O₃.orientation, locally_constant := O₃.locally_constant }⟩

theorem PartialStandardSolution.exists_canonicalWitness_with_cap_neck_charts_of_high_scalar
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C Q₀ : ℝ, 1 ≤ C ∧ 0 < Q₀ ∧ ∀ (S : PartialStandardSolution)
      (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), t ∈ S.domain → τ ≤ t → t < 1 →
        Q₀ ≤ S.toSolutionOn.scalar t x →
          ∃ K : CanonicalWitness S.toSolutionOn (lifetimeInterval S.lifetime S.lifetime_pos) eps C C x t, K.capTubeHasNeckChart eps := by
  obtain ⟨C, delta, hC, hd, hd1, htransfer⟩ :=
    exists_uniform_windowed_bufferedCanonical_with_cap_neck_charts.{0} heps hsmall 1
  obtain ⟨Q₀, hQ₀, hmodel⟩ := exists_standard_high_scalar_model_threshold hd hd1 hτ
  obtain ⟨o⟩ := nonempty_positiveAge_tangentOrientation
  refine ⟨C, Q₀, hC, hQ₀, ?_⟩
  intro S x t ht hτt ht1 hQ
  have hw := hmodel S o x t ht hτt ht1 hQ
  have hreg : Ioo (t - (delta * S.toSolutionOn.scalar t x)⁻¹) t ⊆
      (lifetimeInterval S.lifetime S.lifetime_pos).regular := by
    obtain ⟨W, _⟩ := hw
    exact regular_on_Ioo_of_Icc_subset_domain S W.window_mem
  obtain ⟨B, hB⟩ := htransfer _ (EuclideanSpace ℝ (Fin 3)) _ S.toSolutionOn S.isSolutionOn
    delta o x t le_rfl hreg hw
  exact ⟨B.canonicalWitnessMono B.tolerance_lt.le hsmall,
    hB.mono_eps B.tolerance_lt.le hsmall⟩

theorem PartialStandardSolution.exists_canonicalWitness_with_cap_neck_charts_of_age
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) :
    ∃ C τmin : ℝ, 1 ≤ C ∧ 0 < τmin ∧ ∀ (S : PartialStandardSolution)
      (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), t ∈ S.domain → t < 1 →
        τmin ≤ t * S.toSolutionOn.scalar t x →
          ∃ K : CanonicalWitness S.toSolutionOn (lifetimeInterval S.lifetime S.lifetime_pos) eps C C x t, K.capTubeHasNeckChart eps := by
  obtain ⟨α, hα, K, hK, hcurv⟩ := standard_uniform_initial_curvature_control
  obtain ⟨C, Q₀, hC, hQ₀, hlate⟩ :=
    exists_canonicalWitness_with_cap_neck_charts_of_high_scalar heps hsmall hα
  have hmin : 0 < max Q₀ (α * (9 * K)) + 1 := by
    linarith [le_max_left Q₀ (α * (9 * K))]
  refine ⟨C, max Q₀ (α * (9 * K)) + 1, hC, hmin, ?_⟩
  intro S x t ht ht1 hage
  have hmem := (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mp ht
  have ht0 : 0 ≤ t := hmem.1
  have hαt : α ≤ t := by
    by_contra hlt
    have hlt' : t < α := lt_of_not_ge hlt
    have hR : S.toSolutionOn.scalar t x ≤ 9 * K := by
      have hrm := hcurv S t ht0 hlt'.le hmem.2 t ⟨ht0, le_rfl⟩ x
      rw [metricRm04_apply] at hrm
      have habs := scalar_abs_le_rm (S.metric t) x
      have hdim : (Module.finrank ℝ (TangentSpace (𝓡 3) x) : ℝ) = 3 := by
        rw [show Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 from finrank_euclideanSpace_fin]
        norm_num
      rw [hdim] at habs
      change metricScalarAt (S.metric t) x ≤ 9 * K
      have hle : (3 : ℝ) ^ 2 *
          Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x)) ≤ 9 * K := by
        nlinarith
      exact (le_abs_self _).trans (habs.trans hle)
    have h1 := mul_le_mul_of_nonneg_left hR ht0
    have h2 := mul_le_mul_of_nonneg_right hlt'.le (by positivity : (0 : ℝ) ≤ 9 * K)
    linarith [le_max_right Q₀ (α * (9 * K))]
  refine hlate S x t ht hαt ht1 ?_
  rcases le_or_gt 0 (S.toSolutionOn.scalar t x) with hR0 | hR0
  · have h1 := mul_le_mul_of_nonneg_right ht1.le hR0
    linarith [le_max_left Q₀ (α * (9 * K))]
  · have h1 := mul_nonpos_of_nonneg_of_nonpos ht0 hR0.le
    linarith

end DifferentialGeometry.RicciFlow

end

end

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

theorem PartialStandardSolution.exists_spatialCanonicalWitness_with_cap_neck_charts_of_age
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) :
    ∃ C τmin : ℝ, 1 ≤ C ∧ 0 < τmin ∧ ∀ (S : PartialStandardSolution)
      (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), t ∈ S.domain → t < 1 →
        τmin ≤ t * metricScalarAt (S.metric t) x →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.metric t) eps C C x, W.capTubeHasNeckChart eps := by
  obtain ⟨C, τmin, hC, hτ, hK⟩ :=
    exists_canonicalWitness_with_cap_neck_charts_of_age heps hsmall
  refine ⟨C, τmin, hC, hτ, fun S x t ht ht1 hage => ?_⟩
  obtain ⟨K, hK⟩ := hK S x t ht ht1 hage
  exact ⟨K.toSpatial, K.capTubeHasNeckChart_toSpatial hK⟩

def StandardSolution.YoungSpatiallyCanonical (Θ eps C τmin : ℝ) : Prop :=
  ∀ (S : StandardSolution) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), t ∈ Icc 0 Θ →
    t * metricScalarAt (S.val.metric t) x < τmin →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.val.metric t) eps C C x, W.capTubeHasNeckChart eps

theorem StandardSolution.mem_domain_of_mem_Icc (S : StandardSolution) {Θ t : ℝ} (hΘ : Θ < 1)
    (ht : t ∈ Icc 0 Θ) : t ∈ S.val.domain := by
  refine (mem_lifetimeInterval_carrier S.val.lifetime S.val.lifetime_pos t).mpr ⟨ht.1, ?_⟩
  rw [S.lifetime_eq_one, ← _root_.ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (ht.2.trans_lt hΘ)

theorem StandardSolution.exists_spatialCanonicalWitness_with_cap_neck_charts_of_young
    {eps Θ : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) (hΘ : Θ < 1)
    (hyoung : ∀ τmin : ℝ, 0 < τmin →
      ∃ C : ℝ, 1 ≤ C ∧ StandardSolution.YoungSpatiallyCanonical Θ eps C τmin) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : StandardSolution) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      t ∈ Icc 0 Θ →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.val.metric t) eps C C x, W.capTubeHasNeckChart eps := by
  obtain ⟨Cold, τmin, hCold, hτ, hold⟩ :=
    PartialStandardSolution.exists_spatialCanonicalWitness_with_cap_neck_charts_of_age heps hsmall
  obtain ⟨Cyoung, hCyoung, hyoung⟩ := hyoung τmin hτ
  refine ⟨max Cold Cyoung, hCold.trans (le_max_left _ _), fun S x t ht => ?_⟩
  rcases le_or_gt τmin (t * metricScalarAt (S.val.metric t) x) with hage | hage
  · obtain ⟨W, hW⟩ := hold S.val x t (S.mem_domain_of_mem_Icc hΘ ht) (ht.2.trans_lt hΘ) hage
    exact ⟨W.enlargeConstants (le_max_left _ _) (le_max_left _ _),
      hW.enlarge_constants (le_max_left _ _) (le_max_left _ _)⟩
  · obtain ⟨W, hW⟩ := hyoung S x t ht hage
    exact ⟨W.enlargeConstants (le_max_right _ _) (le_max_right _ _),
      hW.enlarge_constants (le_max_right _ _) (le_max_right _ _)⟩

end DifferentialGeometry.RicciFlow
