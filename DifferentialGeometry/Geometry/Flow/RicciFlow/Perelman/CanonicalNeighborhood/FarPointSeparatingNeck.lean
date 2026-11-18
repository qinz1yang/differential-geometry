module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FarSpatialNeck
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalLowerBounds
public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.RemoteLevel
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulRetraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckWitnessConversion
public import DifferentialGeometry.Geometry.Neck.UnboundedComponent
public import DifferentialGeometry.Geometry.Neck.SeparatingSphere
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Neck.SpatialDiameter

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness

universe u
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_far_point_separating_neck
    (kappa : ℝ) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ {eps sigma : ℝ} {Phi : ℝ → ℝ}, eps ≤ epsStar →
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : RealTimeInterval) (B : BackwardExtension L J),
          ¬ CompactSpace L.space.M → ∀ D : ℝ, 0 ≤ D →
          (∀ s ∈ J.carrier, ∀ y z : L.space.M,
            |Metric.metricDistance (B.solution.base.metric s) y z -
              Metric.metricDistance L.space.metric y z| ≤ D) →
          ∀ p : L.space.M, ∃ alpha D0 C0 : ℝ, 0 < alpha ∧ alpha < 1 / 11 ∧
            0 < D0 ∧ 0 < C0 ∧ ∀ s ∈ J.carrier, ∀ y : L.space.M,
              D0 < Metric.metricDistance L.space.metric p y →
              C0 < B.solution.scalar s y →
              ∃ (neck : Neck.SpatialNeck (B.solution.base.metric s) alpha y) (z : L.space.M),
                Metric.metricDistance L.space.metric p y < Metric.metricDistance L.space.metric p z ∧
                p ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ)) ∧
                z ∉ connectedComponentIn (neck.map '' (univ ×ˢ ({0} : Set ℝ)))ᶜ p ∧
                ∀ v ∈ neck.map '' (univ ×ˢ Icc (-10 : ℝ) 10),
                  ∀ w ∈ neck.map '' (univ ×ˢ Icc (-10 : ℝ) 10),
                    Metric.metricDistance (B.solution.base.metric s) v w ≤
                      C0 / Real.sqrt (B.solution.scalar s y) := by
  obtain ⟨eta0, heta0, hseparate⟩ :=
    Neck.exists_far_spatialNeck_unbounded_separated_component_of_nonnegative.{u}
  let alpha := min (eta0 / 4) (1 / 128)
  have ha : 0 < alpha := lt_min (by positivity) (by norm_num)
  have hsmall : alpha < 1 / 32 := (min_le_right _ _).trans_lt (by norm_num)
  have hatol : 2 * alpha ≤ eta0 := by
    have hh : alpha ≤ eta0 / 4 := min_le_left _ _
    linarith
  obtain ⟨epsStar, hepsStar, hneck⟩ := exists_far_spatialNeck_of_backwardExtension.{u}
    kappa ha hsmall
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps sigma pinching heps X L J B hnoncompact D hD hdist p
  let _ : ConnectedSpace L.space.M := L.connected
  let _ : NoncompactSpace L.space.M := ⟨fun h => hnoncompact (isCompact_univ_iff.mp h)⟩
  have hcomplete0 : RiemannianMetricComplete L.space.metric := ⟨L.complete.complete⟩
  have hsec0 := DifferentialGeometry.Geometry.Curvature.DimensionThree.sectionalCurvature_nonneg_of_secLower_zero L.space.metric L.nonnegative
  obtain ⟨Rn, hRn, hcenter⟩ := hneck heps X L hnoncompact D hD p
  obtain ⟨Rs, Cs, hRs, hCs, hsep⟩ := hseparate L.space.M L.space.metric hcomplete0 hsec0 p D hD
  obtain ⟨Cd, hCd, hdiam⟩ := Neck.exists_uniform_spatial_neck_core_diameter (M := L.space.M)
  let D0 := max Rn (max Rs (Cd + D)) + 1
  let C0 := max 4 (max Cs Cd) + 1
  have hD0 : 0 < D0 := by
    have hh := le_max_left Rn (max Rs (Cd + D))
    dsimp [D0]
    linarith
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  refine ⟨2 * alpha, D0, C0, by positivity, by linarith, hD0, hC0, ?_⟩
  intro s hs y hy hq
  have hyn : Rn < Metric.metricDistance L.space.metric p y := by
    have hh := le_max_left Rn (max Rs (Cd + D))
    dsimp only [D0] at hy
    linarith
  have hys : Rs < Metric.metricDistance L.space.metric p y := by
    have hh := (le_max_left Rs (Cd + D)).trans (le_max_right Rn (max Rs (Cd + D)))
    dsimp only [D0] at hy
    linarith
  have hyd : Cd + D < Metric.metricDistance L.space.metric p y := by
    have hh := (le_max_right Rs (Cd + D)).trans (le_max_right Rn (max Rs (Cd + D)))
    dsimp only [D0] at hy
    linarith
  have hq4 : 4 < B.solution.scalar s y := by
    have hh := le_max_left (4 : ℝ) (max Cs Cd)
    dsimp only [C0] at hq
    linarith
  have hqs : Cs < metricScalarAt (B.solution.base.metric s) y := by
    have hh := (le_max_left Cs Cd).trans (le_max_right (4 : ℝ) (max Cs Cd))
    dsimp only [C0] at hq
    change Cs < B.solution.scalar s y
    linarith
  obtain ⟨neck⟩ := hcenter J B s hs (hdist s hs) y hyn hq4
  have hcomplete : RiemannianMetricComplete (B.solution.base.metric s) :=
    ⟨(B.complete s hs).complete⟩
  have hsec := DifferentialGeometry.Geometry.Curvature.DimensionThree.sectionalCurvature_nonneg_of_secLower_zero
    (B.solution.base.metric s) (B.nonnegative s hs)
  obtain ⟨z, hzfar, hzcomp⟩ := hsep (B.solution.base.metric s) hcomplete hsec
    (2 * alpha) y neck hatol (hdist s hs) hys hqs (Metric.metricDistance L.space.metric p y)
  have hycore : y ∈ neck.map '' (univ ×ˢ Icc (-10 : ℝ) 10) :=
    ⟨(neck.center, 0), ⟨mem_univ _, by norm_num⟩, neck.center_eq⟩
  have hp : p ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ)) := by
    intro hpin
    have hpcore : p ∈ neck.map '' (univ ×ˢ Icc (-10 : ℝ) 10) := by
      apply image_mono (prod_mono (Subset.refl _) ?_) hpin
      intro t ht
      have ht0 : t = 0 := ht
      rw [ht0]
      norm_num
    have hbound := hdiam (B.solution.base.metric s) (2 * alpha) y neck p hpcore y hycore
    have hroot : 1 ≤ Real.sqrt (metricScalarAt (B.solution.base.metric s) y) :=
      Real.le_sqrt_of_sq_le (by change 1 ^ 2 ≤ B.solution.scalar s y; linarith)
    have hbound' := hbound.trans (div_le_self hCd.le hroot)
    have herr := (abs_le.mp (hdist s hs p y)).1
    linarith
  refine ⟨neck, z, hzfar, hp, hzcomp, ?_⟩
  intro v hv w hw
  have hCdC0 : Cd ≤ C0 := by
    have hh := (le_max_right Cs Cd).trans (le_max_right (4 : ℝ) (max Cs Cd))
    dsimp only [C0]
    linarith
  exact (hdiam (B.solution.base.metric s) (2 * alpha) y neck v hv w hw).trans
    (div_le_div_of_nonneg_right hCdC0 (Real.sqrt_nonneg _))

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
