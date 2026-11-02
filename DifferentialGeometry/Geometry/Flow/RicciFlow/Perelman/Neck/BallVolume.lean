import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.VolumeTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckSpatialBridge
import DifferentialGeometry.Geometry.Measure.RoundCylinderBallVolume
import DifferentialGeometry.Geometry.Neck.BallVolume
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
private local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp [ThreeSpace]⟩

theorem exists_pos_le_normalizedNeck_ball_volume {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M],
        ∀ {g : SmoothRiemannianMetric ThreeSpaceModel M} {δ eps : ℝ} {k : ℕ}
          (N : NormalizedNeck g δ k), δ ≤ eps → eps < 1 / 11 → ⌈eps⁻¹⌉₊ ≤ k →
          ∀ {a : ℝ}, 0 < a → 2*a + ρ < eps⁻¹ →
          ∀ x ∈ riemannianClosedBallOf (scaleMetric N.scale N.scale_pos g) N.center a,
            ENNReal.ofReal v ≤ riemannianVolumeMeasure ThreeSpaceModel M
              (scaleMetric N.scale N.scale_pos g)
              (riemannianBallOf (scaleMetric N.scale N.scale_pos g) x ρ) := by
  obtain ⟨v,hv,hvol⟩ := exists_pos_le_spatialNeck_normalized_ball_volume.{u} hρ
  refine ⟨v,hv,?_⟩
  intro M _ _ _ _ _ g δ eps k N hδ heps hk a ha hfit x hx
  obtain ⟨nk,_,hmap⟩ := N.exists_spatialNeck hδ heps hk
  have hQ := Real.sqrt_pos.mpr N.scale_pos
  have hball := riemannianClosedBallOf_scaleMetric N.scale N.scale_pos g N.center
    (a / Real.sqrt N.scale)
  have hcancel : Real.sqrt N.scale * (a / Real.sqrt N.scale) = a := by field_simp
  rw [hcancel] at hball
  rw [hball] at hx
  have hsqrt : 1 / 2 < Real.sqrt (1-eps) := by
    have hh := Real.sq_sqrt (by linarith : 0 ≤ 1-eps)
    nlinarith [Real.sqrt_nonneg (1-eps)]
  have hsmall : 2*a < eps⁻¹ := by linarith
  have hcapture := nk.ball_subset_image_slab (by positivity : 0 < 2*a) hsmall
  have hin : x ∈ riemannianBallOf g N.center
      ((2*a)*Real.sqrt (1-eps)/Real.sqrt (metricScalarAt g N.center)) := by
    rw [← N.scale_scalar]
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (div_lt_div_of_pos_right (by nlinarith) hQ))
  obtain ⟨z,hz,rfl⟩ := hcapture hin
  have hh := hvol nk z (by
    have hzabs : |z.2| ≤ 2*a := abs_le.mpr hz.2
    linarith)
  simpa only [← N.scale_scalar] using hh

theorem exists_pos_mul_cube_le_normalizedNeck_ball_volume :
    ∃ v : ℝ, 0 < v ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M],
        ∀ {g : SmoothRiemannianMetric ThreeSpaceModel M} {δ eps : ℝ} {k : ℕ}
          (N : NormalizedNeck g δ k), δ ≤ eps → eps < 1 / 11 → ⌈eps⁻¹⌉₊ ≤ k →
          ∀ {a r : ℝ}, 0 < a → 0 < r → r ≤ 1 → 2*a + r < eps⁻¹ →
          ∀ x ∈ riemannianClosedBallOf (scaleMetric N.scale N.scale_pos g) N.center a,
            ENNReal.ofReal (v * r ^ 3) ≤ riemannianVolumeMeasure ThreeSpaceModel M
              (scaleMetric N.scale N.scale_pos g)
              (riemannianBallOf (scaleMetric N.scale N.scale_pos g) x r) := by
  obtain ⟨v,hv,hvol⟩ := exists_pos_mul_cube_le_spatialNeck_normalized_ball_volume.{u}
  refine ⟨v,hv,?_⟩
  intro M _ _ _ _ _ g δ eps k N hδ heps hk a r ha hr hrone hfit x hx
  obtain ⟨nk,_,_⟩ := N.exists_spatialNeck hδ heps hk
  have hQ := Real.sqrt_pos.mpr N.scale_pos
  have hball := riemannianClosedBallOf_scaleMetric N.scale N.scale_pos g N.center
    (a / Real.sqrt N.scale)
  have hcancel : Real.sqrt N.scale * (a / Real.sqrt N.scale) = a := by field_simp
  rw [hcancel] at hball
  rw [hball] at hx
  have hsqrt : 1 / 2 < Real.sqrt (1-eps) := by
    have hh := Real.sq_sqrt (by linarith : 0 ≤ 1-eps)
    nlinarith [Real.sqrt_nonneg (1-eps)]
  have hsmall : 2*a < eps⁻¹ := by linarith
  have hcapture := nk.ball_subset_image_slab (by positivity : 0 < 2*a) hsmall
  have hin : x ∈ riemannianBallOf g N.center
      ((2*a)*Real.sqrt (1-eps)/Real.sqrt (metricScalarAt g N.center)) := by
    rw [← N.scale_scalar]
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (div_lt_div_of_pos_right (by nlinarith) hQ))
  obtain ⟨z,hz,rfl⟩ := hcapture hin
  have hh := hvol nk z r hr hrone (by
    have hzabs : |z.2| ≤ 2*a := abs_le.mpr hz.2
    linarith)
  simpa only [← N.scale_scalar] using hh

open DifferentialGeometry.Tensor0SBundle

private theorem sqrt_mul_radius_le_three_of_curvature_bound
    {R A r : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hscalar : R ≤ 9 * Real.sqrt A) (hcurv : r ^ 4 * A ≤ 1) :
    Real.sqrt R * r ≤ 3 := by
  have hsA : (r ^ 2 * Real.sqrt A) ^ 2 ≤ 1 := by
    rw [mul_pow, ← pow_mul, Real.sq_sqrt hA]
    exact hcurv
  have hsmall : r ^ 2 * Real.sqrt A ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg r) (Real.sqrt_nonneg A)]
  have hscaled := mul_le_mul_of_nonneg_right hscalar (sq_nonneg r)
  have hsR : (Real.sqrt R * r) ^ 2 ≤ 9 := by
    rw [mul_pow, Real.sq_sqrt hR]
    nlinarith
  nlinarith

theorem exists_pos_mul_cube_le_spatialNeck_ball_volume_of_curvature_bound :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M],
        ∀ {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps : ℝ} {p : M},
          SpatialNeck g eps p → ∀ r : ℝ, 0 < r →
          r ^ 4 * normSq0S g p 4 (metricRm04At g p) ≤ 1 →
          ENNReal.ofReal (κ * r ^ 3) ≤ riemannianVolumeMeasure ThreeSpaceModel M g (riemannianBallOf g p r) := by
  obtain ⟨ν, hν, hvol⟩ := exists_pos_mul_cube_le_spatialNeck_normalized_ball_volume.{u}
  refine ⟨ν / 27, by positivity, ?_⟩
  intro M _ _ _ _ _ g eps p nk r hr htest
  let Q := metricScalarAt g p
  let ρ := Real.sqrt Q * r
  let gn := scaleMetric Q nk.Q_pos g
  have hρ : 0 < ρ := mul_pos (Real.sqrt_pos.mpr nk.Q_pos) hr
  have hscalar : Q ≤ 9 * Real.sqrt (normSq0S g p 4 (metricRm04At g p)) := by
    have hh := (le_abs_self (metricScalarAt g p)).trans (scalar_abs_le_rm g p)
    change Q ≤ (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * _ at hh
    norm_num [ThreeSpace] at hh
    exact hh
  have hρ3 : ρ ≤ 3 := sqrt_mul_radius_le_three_of_curvature_bound nk.Q_pos.le
    (normSq0S_nonneg _ _ _ _) hscalar htest
  have hmargin : (3 : ℝ) < eps⁻¹ := by
    apply (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr
    linarith [nk.eps_small]
  have hnormalized : ENNReal.ofReal ((ν / 27) * ρ ^ 3) ≤
      riemannianVolumeMeasure ThreeSpaceModel M gn (riemannianBallOf gn p ρ) := by
    by_cases hρ1 : ρ ≤ 1
    · have h0 := hvol nk (nk.center, 0) ρ hρ hρ1 (by simp only [abs_zero, zero_add]; exact hρ3.trans_lt hmargin)
      rw [nk.center_eq] at h0
      exact (ENNReal.ofReal_le_ofReal (by nlinarith [pow_pos hρ 3])).trans h0
    · have h0 := hvol nk (nk.center, 0) 1 (by norm_num) le_rfl (by
        simp only [abs_zero, zero_add]
        linarith)
      rw [nk.center_eq] at h0
      have hpow : ρ ^ 3 ≤ 27 := by
        have hh := pow_le_pow_left₀ hρ.le hρ3 3
        norm_num at hh
        exact hh
      calc
        ENNReal.ofReal ((ν / 27) * ρ ^ 3) ≤ ENNReal.ofReal ν :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
        _ ≤ riemannianVolumeMeasure ThreeSpaceModel M gn (riemannianBallOf gn p 1) := by simpa only [one_pow, mul_one] using h0
        _ ≤ _ := measure_mono (riemannianBallOf_mono gn p (lt_of_not_ge hρ1).le)
  have hball : riemannianBallOf gn p ρ = riemannianBallOf g p r :=
    riemannianBallOf_scaleMetric Q nk.Q_pos g p r
  rw [hball, volume_scale_apply] at hnormalized
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  rw [hdim] at hnormalized
  have hcoef : ENNReal.ofReal ((ν / 27) * ρ ^ 3) =
      ENNReal.ofReal (Real.sqrt Q) ^ 3 * ENNReal.ofReal ((ν / 27) * r ^ 3) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg Q),
      ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg Q) _)]
    congr 1
    dsimp only [ρ]
    ring
  rw [hcoef] at hnormalized
  exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero 3 (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr nk.Q_pos)).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp hnormalized

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
