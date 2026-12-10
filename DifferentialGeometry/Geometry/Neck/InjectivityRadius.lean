module

public import DifferentialGeometry.Geometry.Neck.BallVolume
public import DifferentialGeometry.Geometry.Comparison.InjectivityRadiusExtension

public section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

theorem exists_complete_metric_extension_with_injectivity_of_normalizedNeck
    {K ρ : ℝ} (hρ : 0 < ρ) (hρpow : ρ ^ 4 * K ≤ 1) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M],
        ∀ {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {δ eps : ℝ} {k : ℕ}
          (N : StaticCap.NormalizedNeck g δ k), δ ≤ eps → eps < 1 / 11 → ⌈eps⁻¹⌉₊ ≤ k →
          ∀ {a R : ℝ}, 0 < a → 2*a + ρ < eps⁻¹ → a + ρ ≤ R →
          IsCompact (riemannianClosedBallOf (scaleMetric N.scale N.scale_pos g) N.center R) →
          (∀ x ∈ riemannianClosedBallOf (scaleMetric N.scale N.scale_pos g) N.center R,
            curvDerivNormSq 0 (scaleMetric N.scale N.scale_pos g) x ≤ K) →
          ∃ (g' : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (U : Set M),
            RiemannianMetricComplete g' ∧ IsOpen U ∧
            riemannianClosedBallOf (scaleMetric N.scale N.scale_pos g) N.center R ⊆ U ∧
            (∀ z ∈ U, g'.inner z = (scaleMetric N.scale N.scale_pos g).inner z) ∧
            (∀ z (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
              (scaleMetric N.scale N.scale_pos g).inner z v v ≤ g'.inner z v v) ∧
            (∀ m : ℕ, ∀ z ∈ U, curvDerivNorm m g' z =
              curvDerivNorm m (scaleMetric N.scale N.scale_pos g) z) ∧
            (∀ r : ℝ, 0 ≤ r → r < R →
              riemannianClosedBallOf g' N.center r =
                riemannianClosedBallOf (scaleMetric N.scale N.scale_pos g) N.center r) ∧
            ∀ x ∈ riemannianClosedBallOf g' N.center a,
              Set.InjOn (fun v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x => DifferentialGeometry.Geometry.Exponential.expMap g' x v)
                {v | Real.sqrt (g'.inner x v v) < η} := by
  obtain ⟨v, hv, hvolume⟩ := Geometry.Neck.exists_pos_le_normalizedNeck_ball_volume.{u} hρ
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let κ := v / ρ ^ 3
  have hκ : 0 < κ := by positivity
  obtain ⟨ι, hι, hgen⟩ :=
    DifferentialGeometry.Geometry.Comparison.exists_complete_metric_extension_with_injectivity
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hκ
  refine ⟨ι * ρ, mul_pos hι hρ, ?_⟩
  intro M _ _ _ _ _ g δ eps k N hδ heps hk a R ha hfit hR hcompact hcurvN
  let gn := scaleMetric N.scale N.scale_pos g
  have hcurv : ∀ y ∈ riemannianClosedBallOf gn N.center R,
      ρ ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S gn y 4 (metricRm04At gn y) ≤ 1 := by
    intro y hy
    have hKy : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S gn y 4 (metricRm04At gn y) ≤ K := by
      change curvDerivNormSq 0 gn y ≤ K
      exact hcurvN y hy
    exact (mul_le_mul_of_nonneg_left hKy (by positivity : 0 ≤ ρ ^ 4)).trans hρpow
  have hvol : ∀ y ∈ riemannianClosedBallOf gn N.center a,
      ENNReal.ofReal (κ * ρ ^ Module.finrank ℝ ThreeSpace) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M gn (riemannianBallOf gn y ρ) := by
    intro y hy
    have hvY := hvolume N hδ heps hk ha (by linarith) y hy
    have he : κ * ρ ^ Module.finrank ℝ ThreeSpace = v := by
      simp only [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace], κ]
      field_simp
    rwa [he]
  obtain ⟨g', U, hcomplete, hU, hballU, heq, hle, hcurvEq, hclosed, hinj⟩ :=
    hgen gn N.center ha hρ hR hcompact hcurv hvol
  exact ⟨g', U, hcomplete, hU, hballU, heq, hle, hcurvEq, hclosed, hinj⟩

end DifferentialGeometry.Geometry.Neck
