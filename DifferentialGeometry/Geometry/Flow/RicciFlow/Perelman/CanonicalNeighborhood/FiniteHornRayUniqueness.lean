module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornRayRegularity
public import DifferentialGeometry.Geometry.Geodesic.Completion

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W]

private def EndRay.toGeneral {E : UniformSpace.Completion W}
    (a : EndRay E) : DifferentialGeometry.Geometry.EndRay E where
  length := a.length
  length_pos := a.length_pos
  point := a.point
  radial := a.radial
  minimizing := a.minimizing

private def EndRay.ofGeneral {E : UniformSpace.Completion W}
    (a : DifferentialGeometry.Geometry.EndRay E) : EndRay E where
  length := a.length
  length_pos := a.length_pos
  point := a.point
  radial := a.radial
  minimizing := a.minimizing

private theorem endRay_cross_distance {E : UniformSpace.Completion W}
    (a b : EndRay E) {t s r : ℝ}
    (ht : t ∈ Ioc 0 a.length) (htb : t ≤ b.length)
    (hcontact : a.point t = b.point t)
    (hs : s ∈ Ioc 0 a.length) (hr : r ∈ Ioc 0 b.length)
    (hrt : r ≤ t) (hts : t ≤ s) : dist (a.point s) (b.point r) = s - r :=
  DifferentialGeometry.Geometry.EndRay.dist_eq_sub_of_meet
    a.toGeneral b.toGeneral ht htb hcontact hs hr hrt hts

private def spliceEndRay {E : UniformSpace.Completion W}
    (a b : EndRay E) {t : ℝ} (ht : t ∈ Ioc 0 a.length)
    (htb : t ≤ b.length) (hcontact : a.point t = b.point t) : EndRay E where
  length := a.length
  length_pos := a.length_pos
  point s := if s ≤ t then b.point s else a.point s
  radial := by
    intro s hs
    split_ifs with hst
    · exact b.radial s ⟨hs.1, hst.trans htb⟩
    · exact a.radial s hs
  minimizing := by
    intro s hs r hr
    by_cases hst : s ≤ t
    · by_cases hrt : r ≤ t
      · simp only [ite_eq_left hst, ite_eq_left hrt]
        exact b.minimizing s ⟨hs.1, hst.trans htb⟩ r ⟨hr.1, hrt.trans htb⟩
      · simp only [ite_eq_left hst, ite_eq_right hrt]
        rw [dist_comm, endRay_cross_distance a b ht htb hcontact hr
          ⟨hs.1, hst.trans htb⟩ hst (not_le.mp hrt).le,
          abs_of_nonpos (by linarith : s - r ≤ 0)]
        ring
    · by_cases hrt : r ≤ t
      · simp only [ite_eq_right hst, ite_eq_left hrt]
        rw [endRay_cross_distance a b ht htb hcontact hs
          ⟨hr.1, hrt.trans htb⟩ hrt (not_le.mp hst).le,
          abs_of_nonneg (by linarith : 0 ≤ s - r)]
      · simp only [ite_eq_right hst, ite_eq_right hrt]
        exact a.minimizing s hs r hr

variable [ChartedSpace ThreeSpace W] [IsManifold ThreeSpaceModel ∞ W]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem geodesics_eqOn_of_common_germ
    (g : SmoothRiemannianMetric ThreeSpaceModel W) {f h : ℝ → W} {L q : ℝ}
    (hq : q ∈ Ioo 0 L)
    (hf : Geodesic.IsGeodesicOn g f (Ioo 0 L))
    (hh : Geodesic.IsGeodesicOn g h (Ioo 0 L))
    (hfc : ContinuousOn f (Ioo 0 L)) (hhc : ContinuousOn h (Ioo 0 L))
    (hgerm : f =ᶠ[𝓝 q] h) : EqOn f h (Ioo 0 L) :=
  Geodesic.IsGeodesicOn.eqOn_of_eventuallyEq g isOpen_Ioo isPreconnected_Ioo
    hf hh hfc hhc hq hgerm

variable [SigmaCompactSpace W]

theorem FiniteHorn.finiteHorn_endRay_unique_inward
    (g : SmoothRiemannianMetric ThreeSpaceModel W) (H : FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ a b : EndRay H.endpoint, ∀ t : ℝ,
      0 < t → t < min a.length d → t ≤ b.length → a.point t = b.point t →
      ∀ s ∈ Ioc 0 t, a.point s = b.point s := by
  obtain ⟨d, hd, hregular⟩ := finiteHorn_endRay_smooth_geodesic g H
  refine ⟨d, hd, ?_⟩
  intro a b t ht htd htb hcontact
  have hta : t < a.length := htd.trans_le (min_le_left _ _)
  let c : EndRay H.endpoint := EndRay.ofGeneral
    (DifferentialGeometry.Geometry.EndRay.splice a.toGeneral b.toGeneral
      ⟨ht, hta.le⟩ htb hcontact)
  obtain ⟨haSmooth, haGeo⟩ := hregular a
  obtain ⟨hcSmooth, hcGeo⟩ := hregular c
  let L : ℝ := min a.length d
  let q : ℝ := (t + L) / 2
  have htq : t < q := by dsimp only [q]; linarith
  have hqL : q < L := by dsimp only [q]; linarith
  have hq : q ∈ Ioo 0 L := ⟨ht.trans htq, hqL⟩
  have hgerm : c.point =ᶠ[𝓝 q] a.point := by
    filter_upwards [isOpen_Ioi.mem_nhds htq] with s hs
    change (if s ≤ t then b.point s else a.point s) = a.point s
    exact ite_eq_right (not_le_of_gt hs)
  have heq : EqOn c.point a.point (Ioo 0 L) :=
    geodesics_eqOn_of_common_germ g hq hcGeo haGeo hcSmooth.continuousOn haSmooth.continuousOn hgerm
  intro s hs
  have hsL : s ∈ Ioo 0 L := ⟨hs.1, hs.2.trans_lt htd⟩
  have h := heq hsL
  change (if s ≤ t then b.point s else a.point s) = a.point s at h
  simpa only [ite_eq_left hs.2] using h.symm

end DifferentialGeometry.Geometry.Neck
