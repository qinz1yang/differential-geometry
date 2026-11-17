module

public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Comparison.Ends.Rays
public import DifferentialGeometry.Geometry.Metric.Collar.AmbientCollarShortening
public import DifferentialGeometry.Geometry.Metric.Collar.TransverseShortcuts
public import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer
public import DifferentialGeometry.Geometry.Metric.PathLength
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.BasisPoints
public import DifferentialGeometry.Geometry.Neck.CylinderBallCapture
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Neck.CollarMetricControl

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Collar
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [T2Space (TangentBundle Topology.Manifold.ThreeSpaceModel M)] [SigmaCompactSpace M]

theorem exists_fixed_collar_minimizer_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (C : CylinderReference) (h : ℝ → SmoothRiemannianMetric CylinderModel Cylinder)
      (g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M)
      (F : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder M ∞)
      (U : Set Cylinder) (times : Set ℝ) (order : ℕ) (eps : ℝ),
      Metric.Comparison.MetricComparisonOn h g F U times order eps → h 0 = C.metric 0 →
      0 ≤ eps → eps ≤ 1 / 2 → 0 ∈ times → U ⊆ F.source →
      univ ×ˢ Icc (-H₀) H₀ ⊆ U → ∀ p q : Sphere 2,
      ∃ gamma : ℝ → M, gamma 0 = F (p, 0) ∧ gamma 1 = F (q, 0) ∧
        ContMDiff 𝓘(ℝ, ℝ) Topology.Manifold.ThreeSpaceModel ∞ gamma ∧
        (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ F '' (univ ×ˢ Icc (-H₀) H₀)) ∧
        metricPathELength (g 0) gamma 0 1 = riemannianEDistOf (g 0) (F (p, 0)) (F (q, 0)) := by
  obtain ⟨H₀, hH₀, htrap⟩ := exists_uniform_ambient_collar_trapping (M := M)
  refine ⟨H₀, hH₀, ?_⟩
  intro C h g F U times order eps cmp hmetric heps hepsHalf hzero hsource hslab p q
  have hcpt : IsCompact (F '' (univ ×ˢ Icc (-H₀) H₀)) :=
    ((isCompact_univ : IsCompact (univ : Set (Sphere 2))).prod isCompact_Icc).image_of_continuousOn
      (F.contMDiffOn_toFun.continuousOn.mono (hslab.trans hsource))
  obtain ⟨D, _hD, hshortcuts⟩ := exists_uniform_transverse_shortcuts (M := M)
  have hlevel : ∀ y : Sphere 2, (y, (0 : ℝ)) ∈ U := by
    intro y
    apply hslab
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  obtain ⟨beta, hbeta0, hbeta1, hbeta, _hbetaS, hlength⟩ :=
    hshortcuts C h g F U times order eps 0 cmp hmetric heps (by linarith)
      hzero hsource hlevel p q
  have hdist := edistOf_le_metricPathELength (g 0) (by norm_num : (0 : ℝ) ≤ 1) hbeta
  rw [hbeta0, hbeta1] at hdist
  have hfinite : riemannianEDistOf (g 0) (F (p, 0)) (F (q, 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdist.trans hlength)
  apply Geometry.exists_smooth_minimizer_of_compact_trapping (g 0) hcpt
    (delta := 1 / 2) (by norm_num) hfinite
  intro gamma hsmooth hstart hend hnear
  apply htrap C h g F U times order eps cmp hmetric heps hepsHalf hzero hsource hslab
    p q gamma hsmooth hstart hend
  simpa only [hstart, hend] using hnear

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [T2Space (TangentBundle Topology.Manifold.ThreeSpaceModel W)] [SigmaCompactSpace W]

theorem exists_finiteHorn_collar_minimizer_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∃ i, ∀ x ∈ H.subend i,
      ∃ (F : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder W ∞) (p : Sphere 2),
        F (p, 0) = x ∧ IsCompact (F '' (univ ×ˢ Icc (-H₀) H₀)) ∧
        ∀ q r : Sphere 2, ∃ gamma : ℝ → W,
          gamma 0 = F (q, 0) ∧ gamma 1 = F (r, 0) ∧
          ContMDiff 𝓘(ℝ, ℝ) Topology.Manifold.ThreeSpaceModel ∞ gamma ∧
          (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ F '' (univ ×ˢ Icc (-H₀) H₀)) ∧
          metricPathELength g gamma 0 1 = riemannianEDistOf g (F (q, 0)) (F (r, 0)) := by
  obtain ⟨H₀, hH₀, hminimize⟩ := exists_fixed_collar_minimizer_depth (M := W)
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
  refine ⟨F, p, hcenter, hcpt, ?_⟩
  intro q r
  obtain ⟨gamma, hstart, hend, hsmooth, hmem, hlength⟩ :=
    hminimize C (fun _ => C.metric 0)
      (fun _ => scaleMetric (metricScalarAt g x) hQ g) F
      (univ ×ˢ Icc (-H.collarDepth) H.collarDepth) {0}
      (⌈H.neckPrecision⁻¹⌉₊) H.neckPrecision cmp rfl H.neck_precision_pos.le
      (by linarith [H.neck_precision_small]) (by simp) hsource hsubset q r
  refine ⟨gamma, hstart, hend, hsmooth, hmem, ?_⟩
  rw [DifferentialGeometry.Geometry.Metric.metricPathELength_scaleMetric, edistOf_scale] at hlength
  exact (ENNReal.mul_right_inj
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr hQ)) ENNReal.ofReal_ne_top).mp hlength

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

theorem exists_finiteHorn_collar_shortening_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∃ i, ∀ x ∈ H.subend i,
      ∃ (F : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder W ∞) (p : Sphere 2),
        F (p, 0) = x ∧ univ ×ˢ Icc (-H₀) H₀ ⊆ F.source ∧
        ∃ hQ : 0 < metricScalarAt g x, ∀ gamma : ℝ → Cylinder,
          ContMDiffOn 𝓘(ℝ, ℝ) CylinderModel 1 gamma (Icc (0 : ℝ) 1) →
          (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ univ ×ˢ Icc (-H₀) H₀) →
          (gamma 0).2 = 0 → (gamma 1).2 = 0 →
          (∃ s ∈ Icc (0 : ℝ) 1, H₀ ≤ |(gamma s).2|) →
          ∃ shortcut : ℝ → W,
            shortcut 0 = F (gamma 0) ∧ shortcut 1 = F (gamma 1) ∧
            ContMDiffOn 𝓘(ℝ, ℝ) Topology.Manifold.ThreeSpaceModel 1 shortcut (Icc (0 : ℝ) 1) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, shortcut s ∈ F '' (univ ×ˢ ({0} : Set ℝ))) ∧
            metricPathELength (scaleMetric (metricScalarAt g x) hQ g) shortcut 0 1 +
                ENNReal.ofReal (1 / 2 : ℝ) <
              metricPathELength (scaleMetric (metricScalarAt g x) hQ g)
                ((F : Cylinder → W) ∘ gamma) 0 1 := by
  obtain ⟨H₀, hH₀, hshortening⟩ := exists_fixed_collar_shortening_constants (M := W)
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
  refine ⟨F, p, hcenter, hsubset.trans hsource, hQ, ?_⟩
  intro gamma hgamma hU hstart hend hvisit
  exact hshortening C (fun _ => C.metric 0)
    (fun _ => scaleMetric (metricScalarAt g x) hQ g) F
    (univ ×ˢ Icc (-H.collarDepth) H.collarDepth) {0}
    (⌈H.neckPrecision⁻¹⌉₊) H.neckPrecision cmp rfl H.neck_precision_pos.le
    (by linarith [H.neck_precision_small]) (by simp) hsource
    (fun y => ⟨mem_univ y, by constructor <;> linarith [H.collar_depth_pos]⟩)
    gamma hgamma (fun s hs => hsubset (hU s hs)) hstart hend hvisit

namespace FiniteHorn

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W]

theorem finiteHorn_scalar_radius_lower_bound
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : FiniteHorn g) :
    ∃ i, ∀ x ∈ H.subend i,
      H.collarDepth ^ 2 / 16 ≤
        metricScalarAt g x * dist (x : UniformSpace.Completion W) H.endpoint ^ 2 := by
  obtain ⟨i, htail⟩ := H.cylindrical_tail
  refine ⟨i, ?_⟩
  intro x hx
  obtain ⟨C, F, p, hcenter, _hsection, hsource, hQ, ⟨cmp⟩⟩ := htail x hx
  have hbound := collar_endpoint_distance_lower_bound g H hQ C F cmp
    (by linarith [H.neck_precision_small]) (by simp) H.collar_depth_pos
    hsource (fun _ hy => hy) p
  rw [hcenter] at hbound
  have hnonneg : 0 ≤ Real.sqrt (metricScalarAt g x) *
      dist (x : UniformSpace.Completion W) H.endpoint + H.collarDepth / 4 := by
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
      (div_nonneg H.collar_depth_pos.le (by norm_num))
  have hsq : (H.collarDepth / 4) ^ 2 ≤
      (Real.sqrt (metricScalarAt g x) * dist (x : UniformSpace.Completion W) H.endpoint) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbound) hnonneg]
  rw [mul_pow, Real.sq_sqrt hQ.le] at hsq
  nlinarith

end FiniteHorn

end DifferentialGeometry.Geometry.Neck
