module

public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornDeepMinimizers
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornIntrinsicRays
public import DifferentialGeometry.Geometry.Comparison.Ends.Shortcut
public import DifferentialGeometry.Geometry.Comparison.Ends.Rays
public import DifferentialGeometry.Geometry.Metric.Collar.AmbientCollarShortening
public import DifferentialGeometry.Geometry.Metric.Collar.TransverseShortcuts
public import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer
public import DifferentialGeometry.Geometry.Metric.PathLength
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.BasisPoints
public import DifferentialGeometry.Geometry.Neck.CylinderBallCapture
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Neck.CollarMetricControl

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Ends

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Collar
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] [SigmaCompactSpace M]

theorem exists_fixed_collar_minimizer_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (C : Neck.CylinderReference) (h : ℝ → SmoothRiemannianMetric Neck.CylinderModel Neck.Cylinder)
      (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
      (F : PartialDiffeomorph Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder M ∞)
      (U : Set Neck.Cylinder) (times : Set ℝ) (order : ℕ) (eps : ℝ),
      DifferentialGeometry.Geometry.Neck.MetricComparisonOn h g F U times order eps → h 0 = C.metric 0 →
      0 ≤ eps → eps ≤ 1 / 2 → 0 ∈ times → U ⊆ F.source →
      univ ×ˢ Icc (-H₀) H₀ ⊆ U → ∀ p q : Sphere 2,
      ∃ gamma : ℝ → M, gamma 0 = F (p, 0) ∧ gamma 1 = F (q, 0) ∧
        ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ gamma ∧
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
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)] [SigmaCompactSpace W]

theorem exists_finiteHorn_collar_minimizer_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∃ i, ∀ x ∈ H.subend i,
      ∃ (F : PartialDiffeomorph Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder W ∞) (p : Sphere 2),
        F (p, 0) = x ∧ IsCompact (F '' (univ ×ˢ Icc (-H₀) H₀)) ∧
        ∀ q r : Sphere 2, ∃ gamma : ℝ → W,
          gamma 0 = F (q, 0) ∧ gamma 1 = F (r, 0) ∧
          ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ gamma ∧
          (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ F '' (univ ×ˢ Icc (-H₀) H₀)) ∧
          metricPathELength g gamma 0 1 = riemannianEDistOf g (F (q, 0)) (F (r, 0)) := by
  obtain ⟨H₀, hH₀, hminimize⟩ := exists_fixed_collar_minimizer_depth (M := W)
  refine ⟨H₀, hH₀, ?_⟩
  intro g H hdepth
  obtain ⟨i, htail⟩ := H.cylindrical_tail
  refine ⟨i, ?_⟩
  intro x hx
  obtain ⟨C, F, p, hcenter, _hsection, hsource, hQ, ⟨cmp⟩⟩ := htail x hx
  have hsubset : (univ ×ˢ Icc (-H₀) H₀ : Set Neck.Cylinder) ⊆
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
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]

theorem FiniteHorn.finiteHorn_tail_ball_capture (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : FiniteHorn g) :
    ∃ i, ∀ x ∈ H.subend i,
      ∃ (F : PartialDiffeomorph Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder W ∞) (p : Sphere 2),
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
  · have hc := Neck.collar_ball_subset_image C (fun _ => scaleMetric (metricScalarAt g x) hQ g) F
      cmp rfl (by linarith [H.neck_precision_small]) (by simp) H.collar_depth_pos
      hsource (fun _ hy => hy) p
    simpa only [hcenter] using hc
  · intro r hr
    have hc := Neck.collar_isCompact_closedBall C (fun _ => scaleMetric (metricScalarAt g x) hQ g) F
      cmp rfl (by linarith [H.neck_precision_small]) (by simp) H.collar_depth_pos hr
      hsource (fun _ hy => hy) p
    simpa only [hcenter] using hc

theorem exists_finiteHorn_ambient_collar_trapping_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∃ i, ∀ x ∈ H.subend i,
      ∃ (F : PartialDiffeomorph Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder W ∞) (p : Sphere 2),
        F (p, 0) = x ∧ univ ×ˢ Icc (-H₀) H₀ ⊆ F.source ∧
        IsCompact (F '' (univ ×ˢ Icc (-H₀) H₀)) ∧
        ∃ hQ : 0 < metricScalarAt g x, ∀ (q r : Sphere 2) (gamma : ℝ → W),
          ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 gamma (Icc (0 : ℝ) 1) →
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
  have hsubset : (univ ×ˢ Icc (-H₀) H₀ : Set Neck.Cylinder) ⊆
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
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∃ i, ∀ x ∈ H.subend i,
      ∃ (F : PartialDiffeomorph Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder W ∞) (p : Sphere 2),
        F (p, 0) = x ∧ univ ×ˢ Icc (-H₀) H₀ ⊆ F.source ∧
        ∃ hQ : 0 < metricScalarAt g x, ∀ gamma : ℝ → Neck.Cylinder,
          ContMDiffOn 𝓘(ℝ, ℝ) Neck.CylinderModel 1 gamma (Icc (0 : ℝ) 1) →
          (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ univ ×ˢ Icc (-H₀) H₀) →
          (gamma 0).2 = 0 → (gamma 1).2 = 0 →
          (∃ s ∈ Icc (0 : ℝ) 1, H₀ ≤ |(gamma s).2|) →
          ∃ shortcut : ℝ → W,
            shortcut 0 = F (gamma 0) ∧ shortcut 1 = F (gamma 1) ∧
            ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 shortcut (Icc (0 : ℝ) 1) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, shortcut s ∈ F '' (univ ×ˢ ({0} : Set ℝ))) ∧
            metricPathELength (scaleMetric (metricScalarAt g x) hQ g) shortcut 0 1 +
                ENNReal.ofReal (1 / 2 : ℝ) <
              metricPathELength (scaleMetric (metricScalarAt g x) hQ g)
                ((F : Neck.Cylinder → W) ∘ gamma) 0 1 := by
  obtain ⟨H₀, hH₀, hshortening⟩ := Neck.exists_fixed_collar_shortening_constants (M := W)
  refine ⟨H₀, hH₀, ?_⟩
  intro g H hdepth
  obtain ⟨i, htail⟩ := H.cylindrical_tail
  refine ⟨i, ?_⟩
  intro x hx
  obtain ⟨C, F, p, hcenter, _hsection, hsource, hQ, ⟨cmp⟩⟩ := htail x hx
  have hsubset : (univ ×ˢ Icc (-H₀) H₀ : Set Neck.Cylinder) ⊆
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
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]

theorem finiteHorn_scalar_radius_lower_bound
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : FiniteHorn g) :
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


variable [SigmaCompactSpace W]

theorem exists_finiteHorn_compact_connectors_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ outer : ℕ, ∃ inner : ℕ,
        closure (H.subend inner) ⊆ H.subend outer ∧
        ∀ A B : Set W, IsCompact A → IsCompact B →
          A ⊆ H.subend inner → B ⊆ H.subend inner →
          ∃ K : Set W, IsCompact K ∧ ∀ x ∈ A, ∀ y ∈ B,
            ∃ gamma : ℝ → W, gamma 0 = x ∧ gamma 1 = y ∧
              ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ gamma ∧
              (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ H.subend outer ∩ K) ∧
              ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
                dist (gamma s) (gamma t) = |s - t| * dist x y := by
  obtain ⟨Hsave, hHsave, hsave⟩ := DifferentialGeometry.Geometry.Comparison.exists_no_endpoint_shortcut_depth (W := W)
  obtain ⟨Hmin, hHmin, hmin⟩ := _root_.DifferentialGeometry.Geometry.Comparison.Ends.exists_finiteHorn_deep_minimizer_depth (W := W)
  refine ⟨max Hsave Hmin, hHsave.trans_le (le_max_left _ _), ?_⟩
  intro g H hdepth outer
  obtain ⟨j, hj, hconnect⟩ := hmin g H ((le_max_right _ _).trans hdepth) outer
  obtain ⟨d, hd, hrays⟩ := _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.exists_intrinsic_endRay_near_endpoint g H
  obtain ⟨k, hk⟩ := _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.finiteHorn_subend_radial_small g H hd
  have hmono : Antitone H.subend := antitone_nat_of_succ_le H.nested
  refine ⟨max j k, (closure_mono (hmono (le_max_left j k))).trans hj, ?_⟩
  intro A B hA hB hAin hBin
  have hgap : ∀ x ∈ A, ∀ y ∈ B,
      dist x y < dist (x : UniformSpace.Completion W) H.endpoint +
        dist (y : UniformSpace.Completion W) H.endpoint := by
    intro x hx y hy
    obtain ⟨a, ha⟩ := hrays x (hk x (hmono (le_max_right j k) (hAin hx)))
    obtain ⟨b, hb⟩ := hrays y (hk y (hmono (le_max_right j k) (hBin hy)))
    have haRad := a.radial a.length ⟨a.length_pos, le_rfl⟩
    have hbRad := b.radial b.length ⟨b.length_pos, le_rfl⟩
    rw [ha] at haRad
    rw [hb] at hbRad
    have h := hsave g H ((le_max_left _ _).trans hdepth) a b
    rwa [ha, hb, ← haRad, ← hbRad] at h
  obtain ⟨eps, heps, K, hK, htrap⟩ :=
    _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.exists_compact_near_minimizing_hull g H outer hA hB hgap
  refine ⟨K, hK, ?_⟩
  intro x hx y hy
  obtain ⟨gamma, hstart, hend, hsmooth, hmem, hdist⟩ :=
    hconnect x (hmono (le_max_left j k) (hAin hx))
      y (hmono (le_max_left j k) (hBin hy))
  refine ⟨gamma, hstart, hend, hsmooth, ?_, hdist⟩
  intro s hs
  refine ⟨hmem s hs, htrap x hx y hy (gamma s) (hmem s hs) ?_⟩
  have hleft := hdist 0 ⟨le_rfl, by norm_num⟩ s hs
  have hright := hdist s hs 1 ⟨by norm_num, le_rfl⟩
  rw [hstart, abs_of_nonpos (by linarith [hs.1] : (0 : ℝ) - s ≤ 0)] at hleft
  rw [hend, abs_of_nonpos (by linarith [hs.2] : s - 1 ≤ 0)] at hright
  nlinarith


end DifferentialGeometry.Geometry.Comparison.Ends
