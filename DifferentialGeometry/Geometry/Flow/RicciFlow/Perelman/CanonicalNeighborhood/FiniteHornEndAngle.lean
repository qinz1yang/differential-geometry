module

public import DifferentialGeometry.Geometry.Comparison.Toponogov.LimitingRadialAngleKernel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDefs

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Toponogov
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {W : Type u} [MetricSpace W]

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily (E : UniformSpace.Completion W) :
    Geometry.EndRay E → ℝ → UniformSpace.Completion W :=
  fun a s => (a.point s : UniformSpace.Completion W)

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength (E : UniformSpace.Completion W) (d : ℝ) (a : Geometry.EndRay E) : ℝ :=
  min a.length d

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily_isRadialFamily (E : UniformSpace.Completion W) (d : ℝ) :
    IsRadialFamily E (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength E d) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily E) :=
  fun a s hs => by
    rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily, dist_comm]
    exact a.radial s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.radialComparisonAngle_endRay {E : UniformSpace.Completion W}
    (a b : Geometry.EndRay E) (s t : ℝ) :
    radialComparisonAngle (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily E) a b s t = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle a b s t := by
  simp only [radialComparisonAngle, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle, comparisonAngle,
    comparisonCosine, UniformSpace.Completion.dist_eq]

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle_eq_zero_of_dist_eq_abs {E : UniformSpace.Completion W}
    (a b : Geometry.EndRay E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : dist (a.point s) (b.point t) = |s - t|) : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle a b s t = 0 := by
  have hcos : (s ^ 2 + t ^ 2 - dist (a.point s) (b.point t) ^ 2) / (2 * s * t) = 1 := by
    rw [h, sq_abs]
    field_simp
    ring
  simp only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle, hcos, Real.arccos_one]

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.radialComparisonAngle_eq_zero_of_dist_eq_abs {E : UniformSpace.Completion W}
    (a b : Geometry.EndRay E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : dist (a.point s) (b.point t) = |s - t|) :
    radialComparisonAngle (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily E) a b s t = 0 := by
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.radialComparisonAngle_endRay]
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle_eq_zero_of_dist_eq_abs a b hs ht h

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle (E : UniformSpace.Completion W) (d : ℝ) (a b : Geometry.EndRay E) : ℝ :=
  limitingRadialAngle (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength E d) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily E) a b

variable [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
variable {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.endRayAngle_mem_Icc (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) {d : ℝ} (hd : 0 < d)
    (a b : Geometry.EndRay H.endpoint) : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d a b ∈ Icc 0 Real.pi :=
  limitingRadialAngle_mem_Icc (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily H.endpoint)
    (by simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength] using lt_min a.length_pos hd)
    (by simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength] using lt_min b.length_pos hd)

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.tendsto_endRayAngle (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) {d : ℝ} (hd : 0 < d)
    (hmono : ∀ a b : Geometry.EndRay H.endpoint,
      CoordinatewiseNonincreasingOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d a) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d b)
        (radialComparisonAngle (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily H.endpoint) a b))
    (a b : Geometry.EndRay H.endpoint) :
    Tendsto (fun p : ℝ × ℝ => DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle a b p.1 p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d a b)) := by
  have h := tendsto_limitingRadialAngle (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily H.endpoint)
    (by simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength] using lt_min a.length_pos hd)
    (by simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength] using lt_min b.length_pos hd) (hmono a b)
  simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.radialComparisonAngle_endRay, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle] using h

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.endRayAngle_self (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) {d : ℝ} (hd : 0 < d) (a : Geometry.EndRay H.endpoint) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d a a = 0 := by
  apply limitingRadialAngle_self (by simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength] using lt_min a.length_pos hd)
  intro s hs t ht
  simp only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily, UniformSpace.Completion.dist_eq]
  exact a.minimizing s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ t
    ⟨ht.1, ht.2.trans (min_le_left _ _)⟩

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.endRayAngle_comm (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (d : ℝ) (a b : Geometry.EndRay H.endpoint) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d a b = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d b a :=
  limitingRadialAngle_comm (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily H.endpoint) a b

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.endRayAngle_triangle (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) {d : ℝ} (hd : 0 < d)
    (hmono : ∀ a b : Geometry.EndRay H.endpoint,
      CoordinatewiseNonincreasingOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d a) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d b)
        (radialComparisonAngle (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily H.endpoint) a b))
    (a b c : Geometry.EndRay H.endpoint) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d a c ≤ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d a b +
      DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d b c := by
  apply limitingRadialAngle_triangle_of_minimizing H.endpoint
    (fun a => by simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength] using lt_min a.length_pos hd)
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily_isRadialFamily H.endpoint d) ?_ (fun i j _ => hmono i j)
  intro a s hs t ht
  simp only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily, UniformSpace.Completion.dist_eq]
  exact a.minimizing s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ t
    ⟨ht.1, ht.2.trans (min_le_left _ _)⟩

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.endRayAngle_limit (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) {d : ℝ} (hd : 0 < d)
    (hmono : ∀ a b : Geometry.EndRay H.endpoint,
      CoordinatewiseNonincreasingOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d a) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d b)
        (radialComparisonAngle (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily H.endpoint) a b))
    (a b : Geometry.EndRay H.endpoint) {eta : ℝ} (heta : 0 < eta) :
    ∃ d' : ℝ, 0 < d' ∧ d' ≤ min a.length b.length ∧
      ∀ s ∈ Ioc (0 : ℝ) d', ∀ t ∈ Ioc (0 : ℝ) d',
        |DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle a b s t - DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d a b| < eta := by
  have h := tendsto_endRayAngle H hd hmono a b
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      |DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle a b p.1 p.2 - DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d a b| < eta := by
    refine (h.eventually (Metric.ball_mem_nhds (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d a b) heta)).mono ?_
    intro y hy
    simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hy
  obtain ⟨pa, hpa, pb, hpb, hmain⟩ := Filter.eventually_prod_iff.mp hev
  obtain ⟨u, hu, hU'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hpa
  obtain ⟨v, hv, hV'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hpb
  refine ⟨min (min u v) (min a.length b.length), ?_,
    min_le_right _ _, ?_⟩
  · exact lt_min (lt_min hu hv) (lt_min a.length_pos b.length_pos)
  · intro s hs t ht
    exact hmain (hU' ⟨hs.1, hs.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩)
      (hV' ⟨ht.1, ht.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩)

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.endRayAngle_eq_zero_of_eventuallyEqual (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) {d : ℝ} (hd : 0 < d)
    (hmono : ∀ a b : Geometry.EndRay H.endpoint,
      CoordinatewiseNonincreasingOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d a) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d b)
        (radialComparisonAngle (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily H.endpoint) a b))
    {a b : Geometry.EndRay H.endpoint} (heq : a.EventuallyEqual b) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d a b = 0 := by
  have h := tendsto_endRayAngle H hd hmono a b
  have hzero : (fun p : ℝ × ℝ => DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle a b p.1 p.2) =ᶠ[
      𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] (fun _ => (0 : ℝ)) := by
    obtain ⟨e, he, hemin, hee⟩ := heq
    have hU : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ Ioc (0 : ℝ) e := Ioc_mem_nhdsGT he
    filter_upwards [hU.prod_mk hU] with p hp
    refine DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle_eq_zero_of_dist_eq_abs a b hp.1.1 hp.2.1 ?_
    rw [hee p.1 ⟨hp.1.1, hp.1.2⟩,
      b.minimizing p.1 ⟨hp.1.1, (hp.1.2.trans hemin).trans (min_le_right _ _)⟩ p.2
        ⟨hp.2.1, (hp.2.2.trans hemin).trans (min_le_right _ _)⟩]
  have h0 : Tendsto (fun p : ℝ × ℝ => DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle a b p.1 p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Filter.Tendsto.congr' hzero.symm tendsto_const_nhds
  exact tendsto_nhds_unique h h0

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.finite_horn_end_angle_of_monotone (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (d : ℝ) (hd : 0 < d)
    (hmono : ∀ a b : Geometry.EndRay H.endpoint,
      CoordinatewiseNonincreasingOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d a) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d b)
        (radialComparisonAngle (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayFamily H.endpoint) a b)) :
    Nonempty (DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles H) := by
  have hself : ∀ a : Geometry.EndRay H.endpoint, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d a a = 0 :=
    endRayAngle_self H hd
  have hsymm : ∀ a b : Geometry.EndRay H.endpoint, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d a b =
      DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d b a := endRayAngle_comm H d
  have htri : ∀ a b c : Geometry.EndRay H.endpoint, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d a c ≤
      DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d a b + DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d b c :=
    endRayAngle_triangle H hd hmono
  let K : DifferentialGeometry.Topology.MetricSpace.AngleKernel (Geometry.EndRay H.endpoint) :=
    { angle := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayAngle H.endpoint d
      nonneg := fun a b => (endRayAngle_mem_Icc H hd a b).1
      self := hself
      symm := hsymm
      triangle := htri }
  have hmonoField : ∀ a b : Geometry.EndRay H.endpoint, ∃ d' : ℝ, 0 < d' ∧
      d' ≤ min a.length b.length ∧ ∀ s s' t t', 0 < s → s ≤ s' → s' ≤ d' →
        0 < t → t ≤ t' → t' ≤ d' → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle a b s' t' ≤ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle a b s t := by
    intro a b
    refine ⟨min (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d a) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d b),
      lt_min (by simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength] using lt_min a.length_pos hd)
        (by simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength] using lt_min b.length_pos hd),
      le_min ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    intro s s' t t' hs hss' hs'd ht htt' ht'd
    have hsI : s ∈ Ioc (0 : ℝ) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d a) :=
      ⟨hs, hss'.trans (hs'd.trans (min_le_left _ _))⟩
    have hs'I : s' ∈ Ioc (0 : ℝ) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d a) :=
      ⟨lt_of_lt_of_le hs hss', hs'd.trans (min_le_left _ _)⟩
    have htI : t ∈ Ioc (0 : ℝ) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d b) :=
      ⟨ht, htt'.trans (ht'd.trans (min_le_right _ _))⟩
    have ht'I : t' ∈ Ioc (0 : ℝ) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endRayLength H.endpoint d b) :=
      ⟨lt_of_lt_of_le ht htt', ht'd.trans (min_le_right _ _)⟩
    have h₁ := (hmono a b).1 hsI hs'I htI hss'
    have h₂ := (hmono a b).2 hs'I htI ht'I htt'
    simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.radialComparisonAngle_endRay] using h₂.trans h₁
  have hevField : ∀ a b : Geometry.EndRay H.endpoint, a.EventuallyEqual b →
      K.classOf a = K.classOf b := by
    intro a b hab
    exact Quotient.sound (endRayAngle_eq_zero_of_eventuallyEqual H hd hmono hab)
  let F : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles H :=
    { angle := K.angle
      range := fun a b => endRayAngle_mem_Icc H hd a b
      limit := fun a b eta heta => endRayAngle_limit H hd hmono a b heta
      monotone := hmonoField
      self := hself
      symm := hsymm
      triangle := htri
      quotient := Quotient K.setoid
      metric := K.metricSpace
      classOf := K.classOf
      onto := K.classOf_surjective
      distance := fun a b => K.dist_mk a b
      eventual_eq := hevField }
  exact ⟨F⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
