module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Neck.CylinderBallCapture
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDefs
public import DifferentialGeometry.Geometry.Metric.Collar.AmbientCollarShortening

@[expose] public section

set_option autoImplicit false
noncomputable section
open Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W]

theorem FiniteHorn.finiteHorn_tail_ball_capture (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : FiniteHorn g) :
    ∃ i, ∀ x ∈ H.subend i,
      ∃ (F : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder W ∞) (p : Sphere 2),
        F (p, 0) = x ∧ univ ×ˢ Icc (-H.collarDepth) H.collarDepth ⊆ F.source ∧
        ∃ hQ : 0 < metricScalarAt g x,
          riemannianBallOf (scaleMetric (metricScalarAt g x) hQ g) x (H.collarDepth / 2) ⊆
            F '' (univ ×ˢ Icc (-H.collarDepth) H.collarDepth) ∧
          ∀ r : ℝ, r < H.collarDepth / 2 →
            IsCompact (riemannianClosedBallOf (scaleMetric (metricScalarAt g x) hQ g) x r) := by
  obtain ⟨i, htail⟩ := H.cylindrical_tail
  refine ⟨i, ?_⟩
  intro x hx
  obtain ⟨C, F, p, hcenter, _hsection, hsource, hQ, ⟨cmp⟩⟩ := htail x hx
  refine ⟨F, p, hcenter, hsource, hQ, ?_, ?_⟩
  · have hc := collar_ball_subset_image C (fun _ => scaleMetric (metricScalarAt g x) hQ g) F
      cmp rfl (by linarith [H.neck_precision_small]) (by simp) H.collar_depth_pos
      hsource (fun _ hy => hy) p
    simpa only [hcenter] using hc
  · intro r hr
    have hc := collar_isCompact_closedBall C (fun _ => scaleMetric (metricScalarAt g x) hQ g) F
      cmp rfl (by linarith [H.neck_precision_small]) (by simp) H.collar_depth_pos hr
      hsource (fun _ hy => hy) p
    simpa only [hcenter] using hc

theorem exists_finiteHorn_ambient_collar_trapping_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∃ i, ∀ x ∈ H.subend i,
      ∃ (F : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder W ∞) (p : Sphere 2),
        F (p, 0) = x ∧ univ ×ˢ Icc (-H₀) H₀ ⊆ F.source ∧
        IsCompact (F '' (univ ×ˢ Icc (-H₀) H₀)) ∧
        ∃ hQ : 0 < metricScalarAt g x, ∀ (q r : Sphere 2) (gamma : ℝ → W),
          ContMDiffOn 𝓘(ℝ, ℝ) Topology.Manifold.ThreeSpaceModel 1 gamma (Icc (0 : ℝ) 1) →
          gamma 0 = F (q, 0) → gamma 1 = F (r, 0) →
          metricPathELength (scaleMetric (metricScalarAt g x) hQ g) gamma 0 1 ≤
            riemannianEDistOf (scaleMetric (metricScalarAt g x) hQ g) (gamma 0) (gamma 1) +
              ENNReal.ofReal (1 / 2 : ℝ) →
          ∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ F '' (univ ×ˢ Icc (-H₀) H₀) := by
  obtain ⟨H₀, hH₀, htrap⟩ := DifferentialGeometry.Geometry.Metric.Collar.exists_uniform_ambient_collar_trapping (M := W)
  refine ⟨H₀, hH₀, ?_⟩
  intro g H hdepth
  obtain ⟨i, htail⟩ := H.cylindrical_tail
  refine ⟨i, ?_⟩
  intro x hx
  obtain ⟨C, F, p, hcenter, _hsection, hsource, hQ, ⟨cmp⟩⟩ := htail x hx
  have hsubset : (univ ×ˢ Icc (-H₀) H₀ : Set Cylinder) ⊆
      univ ×ˢ Icc (-H.collarDepth) H.collarDepth := by
    intro z hz
    exact ⟨hz.1, ⟨(neg_le_neg hdepth).trans hz.2.1, hz.2.2.trans hdepth⟩⟩
  have hcpt : IsCompact (F '' (univ ×ˢ Icc (-H₀) H₀)) :=
    ((isCompact_univ : IsCompact (univ : Set (Sphere 2))).prod isCompact_Icc).image_of_continuousOn
      (F.contMDiffOn_toFun.continuousOn.mono (hsubset.trans hsource))
  refine ⟨F, p, hcenter, hsubset.trans hsource, hcpt, hQ, ?_⟩
  exact htrap C (fun _ => C.metric 0)
    (fun _ => scaleMetric (metricScalarAt g x) hQ g) F
    (univ ×ˢ Icc (-H.collarDepth) H.collarDepth) {0}
    (⌈H.neckPrecision⁻¹⌉₊) H.neckPrecision cmp rfl H.neck_precision_pos.le
    (by linarith [H.neck_precision_small]) (by simp) hsource hsubset

end DifferentialGeometry.Geometry.Neck
