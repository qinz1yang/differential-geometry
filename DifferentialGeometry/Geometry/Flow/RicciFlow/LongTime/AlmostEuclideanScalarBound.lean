module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalNeighborhoodVolumeDeficit
public import DifferentialGeometry.Geometry.Comparison.AlmostEuclideanRegularity

public section


set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem scalar_le_of_almost_euclidean (C1 C2 : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
        [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M),
        RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g → ∀ {eps : ℝ}, eps < 1 / 100 → ∀ Λ : ℝ,
        (∀ y : M, Λ < metricScalarAt g y →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 y, W.capTubeHasNeckChart eps) →
        ∀ {ε : ℝ}, ε ≤ 3 / 4 → ∀ (x0 : M) {r0 : ℝ}, 0 < r0 →
        (∀ z ∈ riemannianBallOf g x0 r0, ∀ b : ℝ, 0 < b → b ≤ r0 →
          ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * b ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g z b) →
        ∀ y ∈ riemannianBallOf g x0 (3 * r0 / 4), metricScalarAt g y ≤ max Λ (A / r0 ^ 2) := by
  obtain ⟨L, hL, hdef⟩ := canonical_volume_deficit.{u} C1 C2
  refine ⟨256 * L ^ 2 + 1, by nlinarith, ?_⟩
  intro M _ _ _ _ _ g hg eps heps Λ hcan ε hε x0 r0 hr0 hEuc y hy
  exact DifferentialGeometry.Geometry.metricScalarAt_le_of_almost_euclidean_balls
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) L hL g hg Λ
    (fun x hx => by
      obtain ⟨W, hW⟩ := hcan x hx
      exact hdef g hg heps W hW)
    hε (x0 := x0) (r0 := r0) hr0 hEuc y hy

theorem slice_scalar_le_of_almost_euclidean {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ (x0 : (DifferentialGeometry.RicciFlow.LongTime.postStage F.observation t).Carrier) {r0 : ℝ}, 0 < r0 →
        r0 ≤ Hp.parameters.neckRadius t → ∀ {ε : ℝ}, ε ≤ 3 / 4 →
        (∀ z ∈ riemannianBallOf (DifferentialGeometry.RicciFlow.LongTime.postMetric F.observation t) x0 r0, ∀ b : ℝ,
          0 < b → b ≤ r0 →
          ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * b ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume (DifferentialGeometry.RicciFlow.LongTime.postMetric F.observation t) z b) →
        ∀ y ∈ riemannianBallOf (DifferentialGeometry.RicciFlow.LongTime.postMetric F.observation t) x0 (3 * r0 / 4),
          metricScalarAt (DifferentialGeometry.RicciFlow.LongTime.postMetric F.observation t) y ≤ A / r0 ^ 2 := by
  obtain ⟨L, hL, hdef⟩ := canonical_volume_deficit.{u} Hp.C1 Hp.C2
  refine ⟨256 * L ^ 2 + 1, by nlinarith, ?_⟩
  intro t ht x0 r0 hr0 hrad ε hε hEuc y hy
  have hg : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.RicciFlow.LongTime.postMetric F.observation t) :=
    RiemannianMetricComplete.of_compact _
  have h := DifferentialGeometry.Geometry.metricScalarAt_le_of_almost_euclidean_balls
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (DifferentialGeometry.RicciFlow.LongTime.postStage F.observation t).Carrier)
    L hL
    (DifferentialGeometry.RicciFlow.LongTime.postMetric F.observation t) hg
    ((Hp.parameters.neckRadius t ^ 2)⁻¹)
    (fun x hx => by
      obtain ⟨W, hW⟩ := Hp.canonical t ht x hx
      exact hdef (DifferentialGeometry.RicciFlow.LongTime.postMetric F.observation t) hg
        Hp.epsilon_small W hW)
    hε x0 hr0 hEuc y hy
  refine h.trans (max_le ?_ le_rfl)
  have hsq : r0 ^ 2 ≤ Hp.parameters.neckRadius t ^ 2 := pow_le_pow_left₀ hr0.le hrad 2
  calc (Hp.parameters.neckRadius t ^ 2)⁻¹ ≤ (r0 ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
    _ = 1 / r0 ^ 2 := by rw [one_div]
    _ ≤ (256 * L ^ 2 + 1) / r0 ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (by positivity)

end DifferentialGeometry.RicciFlow.LongTime
