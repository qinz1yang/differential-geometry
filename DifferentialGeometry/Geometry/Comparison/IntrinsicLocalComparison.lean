module

public import DifferentialGeometry.Geometry.Comparison.CenteredPairedChart
public import DifferentialGeometry.Geometry.Comparison.LocalGeodesicDirections
public import DifferentialGeometry.Geometry.Comparison.MetricTransfer
public import DifferentialGeometry.Geometry.Comparison.RadialEuclideanPacking
public import DifferentialGeometry.Topology.MetricSpace.BilipschitzBallPacking
public import DifferentialGeometry.Topology.MetricSpace.CompactNeighborhoods
public import DifferentialGeometry.Topology.MetricSpace.IntrinsicBallGeometry
public import DifferentialGeometry.Topology.MetricSpace.LocalCurveDimension
public import DifferentialGeometry.Topology.MetricSpace.RoughDimension
public import DifferentialGeometry.Topology.MetricSpace.RoughDimensionCompactness

@[expose] public section

section

set_option autoImplicit false

open Set Metric Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X] [Nontrivial X]

theorem exists_local_polynomial_packing_of_fourPointComparison
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    {Ω : Set X} (hΩ : IsOpen Ω) (hcomp : fourPointComparison 1 Ω)
    (hcomplete : ∀ z ∈ Ω, ∃ R : ℝ, 0 < R ∧ IsComplete (closedBall z R))
    {n : ℕ} (hn : 1 ≤ n) (hdim : dimH Ω ≤ n) {p : X} (hp : p ∈ Ω) :
    ∃ h : ℝ, 0 < h ∧ ball p h ⊆ Ω ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
        finitePackingNumber ε (ball p h) ≤ (⌊(1 + C / ε) ^ m⌋₊ : ℕ∞) := by
  obtain ⟨m, hm, hmn, q, hq, _, _, ρ, hρ, hBΩ, U, _, e, _, he0, hlo, hhi⟩ :=
    exists_centered_distance_chart_in_open_set hcurves hcomp (Subset.refl Ω) hΩ
      ⟨p, hp⟩ hcomplete hn hdim
  let L := pairedChartDistortion n
  have hL : 0 < L := pairedChartDistortion_pos n
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let f : ball q ρ → PiLp 2 (fun _ : Fin m => ℝ) := fun z => e z
  have hnorm (x : ball q ρ) : ‖f x‖ ≤ L * ρ := by
    calc
      ‖f x‖ = dist (f x) (f ⟨q, mem_ball_self hρ⟩) := by rw [show f ⟨q, mem_ball_self hρ⟩ = 0 from he0, dist_zero_right]
      _ ≤ L * dist (x : X) q := hhi x ⟨q, mem_ball_self hρ⟩
      _ ≤ L * ρ := mul_le_mul_of_nonneg_left (mem_ball.mp x.property).le hL.le
  by_cases hpq : p = q
  · subst p
    refine ⟨ρ, hρ, hBΩ, m, hm, hmn, 4 * L ^ 2 * ρ * sqrt m, by positivity, ?_⟩
    intro ε hε
    exact finitePackingNumber_le_floor_of_centered_dist_bounds hρ (by omega) hL hε he0 hlo hhi
  have hd : 0 < dist q p := dist_pos.mpr (Ne.symm hpq)
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ p hp
  let h := min (R / 2) (dist q p / 4)
  have hh : 0 < h := lt_min (half_pos hR) (by positivity)
  have hhR : h < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hhd : h ≤ dist q p / 4 := min_le_right _ _
  let a := dist q p - h
  let D := dist q p + h
  have ha : 0 < a := by dsimp [a]; linarith
  have haD : a ≤ D := by dsimp [a, D]; linarith
  have hD : 0 < D := ha.trans_le haD
  let t := min (1 / 2) (ρ / (2 * D))
  have ht : t ∈ Ioo 0 1 := ⟨lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num)⟩
  have htD : t * D < ρ := by
    have hb := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ρ / (2 * D))) hD.le
    have he : ρ / (2 * D) * D = ρ / 2 := by field_simp
    rw [he] at hb
    exact hb.trans_lt (half_lt_self hρ)
  have hWΩ : ball p h ⊆ Ω := (ball_subset_ball hhR.le).trans hRΩ
  have hrad (x : X) (hx : x ∈ ball p h) : dist q x ∈ Icc a D := by
    have hpx : dist p x < h := by simpa only [mem_ball, dist_comm] using hx
    have htri := dist_triangle q p x
    have hrev := dist_triangle q x p
    rw [dist_comm x p] at hrev
    constructor <;> dsimp [a, D] <;> linarith
  have hLambda : 0 < t * D / sinh D :=
    div_pos (mul_pos ht.1 hD) (sinh_pos_iff.mpr hD)
  let C := 8 * (L * ρ) * sqrt m / (L⁻¹ * (t * D / sinh D))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨h, hh, hWΩ, m, hm, hmn, C, hC, ?_⟩
  intro ε hε
  have hb := finitePackingNumber_le_of_radial_bounded_map hcurves hcomp hq ha haD
    ht htD hε hBΩ hWΩ hrad (by omega : 0 < m) (mul_pos hL hρ).le
    (inv_pos.mpr hL) hnorm hlo
  have he : 8 * (L * ρ) * sqrt m / (L⁻¹ * (t * D / sinh D) * ε) = C / ε := by
    dsimp [C]
    rw [div_div]
  simpa only [he] using hb

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

section

set_option autoImplicit false

open Set Filter Real
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

theorem exists_local_roughDim_le_of_fourPointComparison
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    {Ω : Set X} (hΩ : IsOpen Ω) (hcomp : fourPointComparison 1 Ω)
    (hcomplete : ∀ z ∈ Ω, ∃ R : ℝ, 0 < R ∧ IsComplete (Metric.closedBall z R))
    {n : ℕ} (hdim : dimH Ω ≤ n) {p : X} (hp : p ∈ Ω) :
    ∃ h : ℝ, 0 < h ∧ Metric.ball p h ⊆ Ω ∧ ∃ m : ℕ, m ≤ n ∧
      Metric.roughDim (Metric.ball p h) ≤ m ∧
      ∀ b : ℝ, (m : ℝ) < b → Metric.roughVolume b (Metric.ball p h) = 0 := by
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · obtain ⟨h, hh, hB⟩ := Metric.isOpen_iff.mp hΩ p hp
    have hS : (Metric.ball p h).Subsingleton := fun _ _ _ _ => Subsingleton.elim _ _
    refine ⟨h, hh, hB, 0, Nat.zero_le n, ?_, ?_⟩
    · simp only [Nat.cast_zero, Metric.roughDim_eq_zero_of_subsingleton hS, le_refl]
    · intro b hb
      apply Metric.roughVolume_eq_zero_of_polynomial_bound (m := 0) (C := 0) le_rfl hb
      intro ε _
      simpa using Metric.finitePackingNumber_le_one_of_subsingleton hS ε
  · have hn : 1 ≤ n := by
      obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ p hp
      obtain ⟨u, hup⟩ := exists_ne p
      obtain ⟨c, hc, hc0, hc1, _⟩ := hcurves p u 1 zero_lt_one
      have hl := Metric.one_le_dimH_ball_of_continuous_curve hR c hc hc0
        (by simpa only [hc1] using hup)
      have hbound := hl.trans ((dimH_mono hRΩ).trans hdim)
      exact_mod_cast hbound
    obtain ⟨h, hh, hB, m, _, hmn, C, hC, hpack⟩ :=
      exists_local_polynomial_packing_of_fourPointComparison hcurves hΩ hcomp hcomplete hn hdim hp
    exact ⟨h, hh, hB, m, hmn, Metric.roughDim_le_of_polynomial_bound hC.le hpack,
      fun _ hb => Metric.roughVolume_eq_zero_of_polynomial_bound hC.le hb hpack⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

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
