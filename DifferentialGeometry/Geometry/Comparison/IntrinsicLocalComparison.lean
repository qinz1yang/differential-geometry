module

public import DifferentialGeometry.Geometry.Comparison.LocalGeodesicDirections
public import DifferentialGeometry.Geometry.Comparison.LocalRoughDimension
public import DifferentialGeometry.Geometry.Comparison.MetricTransfer
public import DifferentialGeometry.Topology.MetricSpace.CompactNeighborhoods
public import DifferentialGeometry.Topology.MetricSpace.IntrinsicBallGeometry
public import DifferentialGeometry.Topology.MetricSpace.RoughDimensionCompactness

@[expose] public section

set_option autoImplicit false

open Set Metric Topology Real
open Filter
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_local_fourPointComparison_preimage
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] {κ : ℝ}
    {f : Y → X} (hf : Continuous f) {p : Y}
    (hlocal : ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ f p ∈ Ω)
    (hmetric : ∃ r : ℝ, 0 < r ∧ ∀ a ∈ ball p r, ∀ b ∈ ball p r,
      dist (f a) (f b) = dist a b) :
    ∃ Ω : Set Y, IsOpen Ω ∧ fourPointComparison κ Ω ∧ p ∈ Ω := by
  obtain ⟨Ω, hΩ, hcomp, hp⟩ := hlocal
  obtain ⟨r, hr, hdist⟩ := hmetric
  refine ⟨f ⁻¹' Ω ∩ ball p r, (hΩ.preimage hf).inter isOpen_ball, ?_,
    ⟨hp, by simpa only [mem_ball, dist_self] using hr⟩⟩
  apply (fourPointComparison_image_iff_of_dist_eq
    (fun a ha b hb => hdist a ha.2 b hb.2)).mp
  apply hcomp.mono
  rintro _ ⟨a, ha, rfl⟩
  exact ha.1

theorem exists_local_fourPointComparison_iff_of_isOpenEmbedding
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] {κ : ℝ}
    {f : Y → X} (hf : IsOpenEmbedding f) {p : Y}
    (hmetric : ∃ r : ℝ, 0 < r ∧ ∀ a ∈ ball p r, ∀ b ∈ ball p r,
      dist (f a) (f b) = dist a b) :
    (∃ Ω : Set Y, IsOpen Ω ∧ fourPointComparison κ Ω ∧ p ∈ Ω) ↔
      ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ f p ∈ Ω :=
  ⟨fun h => exists_local_fourPointComparison_image hf h hmetric,
    fun h => exists_local_fourPointComparison_preimage hf.continuous h hmetric⟩

theorem exists_local_fourPointComparison_intrinsicBall_iff
    {X : Type*} [MetricSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (o : X) {L κ : ℝ} (hL : 0 < L) (p : ball o L) :
    (∃ Ω : Set (ball o L),
      @IsOpen (ball o L) (intrinsicBallMetricSpace hcurves o hL).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball o L) (intrinsicBallMetricSpace hcurves o hL) κ Ω ∧ p ∈ Ω) ↔
    ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ (p : X) ∈ Ω := by
  let m := intrinsicBallMetricSpace hcurves o hL
  apply @exists_local_fourPointComparison_iff_of_isOpenEmbedding X (ball o L) _ m κ
    (fun y => (y : X)) (intrinsicBallMetricSpace_isOpenEmbedding hcurves o hL) p
  let r := (L - dist (p : X) o) / 8
  have hp : dist (p : X) o < L := p.property
  have hr : 0 < r := by dsimp only [r]; linarith
  refine ⟨r, hr, ?_⟩
  have hLip := intrinsicBallMetricSpace_lipschitzWith_coe hcurves o hL
  have hmem (a : ball o L) (ha : a ∈ @ball (ball o L) m.toPseudoMetricSpace p r) :
      (a : X) ∈ closedBall (p : X) r := by
    have hd := @LipschitzWith.dist_le_mul (ball o L) X m.toPseudoMetricSpace _ 1 _ hLip a p
    simp only [NNReal.coe_one, one_mul] at hd
    exact (hd.trans_lt ha).le
  intro a ha b hb
  exact (intrinsicBall_dist_eq_on_inner_closedBall hcurves o hL hr
    (by dsimp only [r]; linarith : dist (p : X) o + 4 * r < L)
    (hmem a ha) (hmem b hb)).symm

section

variable {X : Type*} [MetricSpace X]

theorem exists_compact_closedBall_of_local_rough_dimension
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    {Ω : Set X} (hΩ : IsOpen Ω) (hcomp : fourPointComparison 1 Ω)
    (hcomplete : ∀ z ∈ Ω, ∃ R : ℝ, 0 < R ∧ IsComplete (Metric.closedBall z R))
    {n : ℕ} (hdim : dimH Ω ≤ n) {p : X} (hp : p ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall p r ⊆ Ω ∧ IsCompact (Metric.closedBall p r) := by
  obtain ⟨h, hh, hB, m, _, hd, _⟩ :=
    exists_local_roughDim_le_of_fourPointComparison hcurves hΩ hcomp hcomplete hdim hp
  have hfinite : Metric.roughDim (Metric.ball p h) < ⊤ := hd.trans_lt (by simp)
  obtain ⟨r, hr, hsub, hcompact⟩ := Metric.exists_compact_closedBall_of_roughDim_lt_top
    (Metric.ball_mem_nhds p hh) hfinite (hcomplete p hp)
  exact ⟨r, hr, hsub.trans hB, hcompact⟩

end

section

variable {X : Type*} [MetricSpace X]

theorem exists_compact_closedBall_at_of_fourPointComparison
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    {Ω : Set X} (hΩ : IsOpen Ω) (hcomp : fourPointComparison 1 Ω)
    (hcomplete : ∀ z ∈ Ω, ∃ R : ℝ, 0 < R ∧ IsComplete (closedBall z R))
    {n : ℕ} (hn : 1 ≤ n) (hdim : dimH Ω ≤ n) {p : X} (hp : p ∈ Ω) :
    ∃ s : ℝ, 0 < s ∧ closedBall p s ⊆ Ω ∧ IsCompact (closedBall p s) := by
  have _ : 1 ≤ n := hn
  exact exists_compact_closedBall_of_local_rough_dimension
    hcurves hΩ hcomp hcomplete hdim hp

end

theorem locallyCompactSpace_of_local_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    {U : Set X} (hU : IsOpen U) {n : ℕ} (hdim : dimH U ≤ n)
    (hlocal : ∀ p ∈ U, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ p ∈ Ω) :
    LocallyCompactSpace U := by
  apply locallyCompactSpace_subtype_of_compact_closedBalls
  intro p hp
  obtain ⟨Ω, hΩ, hcomp, hpΩ⟩ := hlocal p hp
  obtain ⟨r, hr, hsub, hcompact⟩ := exists_compact_closedBall_of_local_rough_dimension
    hcurves (hΩ.inter hU) (hcomp.mono inter_subset_left)
    (fun z _ => ⟨1, zero_lt_one, isClosed_closedBall.isComplete⟩)
    ((dimH_mono inter_subset_right).trans hdim) ⟨hpΩ, hp⟩
  exact ⟨r, hr, hsub.trans inter_subset_right, hcompact⟩

theorem locallyCompactSpace_ball_of_intrinsic_local_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (o : X) {L : ℝ} (hL : 0 < L) {n : ℕ} (hdim : dimH (ball o L) ≤ n)
    (hlocal : ∀ p : ball o L, ∃ Ω : Set (ball o L),
      @IsOpen (ball o L) (intrinsicBallMetricSpace hcurves o hL).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball o L) (intrinsicBallMetricSpace hcurves o hL) 1 Ω ∧ p ∈ Ω) :
    LocallyCompactSpace (ball o L) := by
  apply locallyCompactSpace_of_local_comparison_and_dimH hcurves isOpen_ball hdim
  intro p hp
  exact (exists_local_fourPointComparison_intrinsicBall_iff hcurves o hL ⟨p, hp⟩).mp
    (hlocal ⟨p, hp⟩)

end DifferentialGeometry.Geometry.Comparison.Toponogov

namespace Metric

open DifferentialGeometry.Geometry.Comparison.Toponogov

theorem hasAnglesAt_of_intrinsic_ball_local_comparison
    {X : Type*} [MetricSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (p : X) {L κ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ)
    (hlocal : ∀ z : ball p L, ∃ Ω : Set (ball p L),
      @IsOpen (ball p L)
        (intrinsicBallMetricSpace hcurves p hL).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p L)
        (intrinsicBallMetricSpace hcurves p hL) κ Ω ∧ z ∈ Ω)
    {z : X} (hz : z ∈ ball p L) : HasAnglesAt z := by
  obtain ⟨Ω, hΩ, hc, hzΩ⟩ :=
    (exists_local_fourPointComparison_intrinsicBall_iff hcurves p hL ⟨z, hz⟩).mp
      (hlocal ⟨z, hz⟩)
  exact hasAnglesAt_of_local_fourPointComparison hκ hΩ hc hzΩ

end Metric
