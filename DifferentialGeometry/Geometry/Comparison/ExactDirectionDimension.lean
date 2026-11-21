module

public import DifferentialGeometry.Geometry.Metric.ConeHausdorffDimension
public import DifferentialGeometry.Geometry.Comparison.CommonTangentDimension
public import DifferentialGeometry.Geometry.Comparison.ConeAntipodalGeodesic
public import DifferentialGeometry.Geometry.Comparison.FiniteDimensionalPiDirections
public import DifferentialGeometry.Geometry.Comparison.FiniteDimensionalTangentGeometry
public import DifferentialGeometry.Geometry.Comparison.TangentDimension
public import DifferentialGeometry.Geometry.Metric.ConeAngularCovering
public import DifferentialGeometry.Geometry.Metric.ConeAntipodalLine
public import Mathlib.Analysis.SpecificLimits.Basic
import all DifferentialGeometry.Geometry.Comparison.IntrinsicLogDimension

@[expose] public section

set_option autoImplicit false

open Set Metric

section
set_option autoImplicit false

noncomputable section

open Set Metric
open scoped NNReal

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open Metric.EuclideanCone

variable {Y : Type*} [MetricSpace Y]

theorem exists_pointed_line_isometry_of_two_directions {a b : Y}
    (hab : Real.pi ≤ dist a b) (hcover : ∀ c : Y, c = a ∨ c = b) :
    ∃ e : EuclideanCone Y ≃ᵢ ℝ, e tip = 0 ∧
      ∀ t : ℝ, e (twoRayPath a b t) = t := by
  have hi := isometry_twoRayPath_iff.mpr hab
  have hsurj : Function.Surjective (twoRayPath a b) := by
    intro x
    rcases eq_tip_or_eq_mk x with hx | ⟨r, u, _, hx⟩
    · exact ⟨0, (twoRayPath_zero a b).trans hx.symm⟩
    · rcases hcover u with hu | hu
      · exact ⟨r, (twoRayPath_coe a b r).trans (by simpa only [hu] using hx.symm)⟩
      · exact ⟨-(r : ℝ), (twoRayPath_neg_coe a b r).trans (by simpa only [hu] using hx.symm)⟩
  let e : ℝ ≃ᵢ EuclideanCone Y :=
    { toEquiv := Equiv.ofBijective (twoRayPath a b) ⟨hi.injective, hsurj⟩
      isometry_toFun := hi }
  refine ⟨e.symm, ?_, fun t => e.symm_apply_apply t⟩
  have hz : e 0 = tip := twoRayPath_zero a b
  rw [← hz, e.symm_apply_apply]

theorem geodesic_or_pointed_line_of_cone_comparison
    (hdiam : ∀ a b : Y, dist a b ≤ Real.pi)
    (hcomp : fourPointComparison 0 (univ : Set (EuclideanCone Y)))
    (hstrict : ∀ a b : Y, dist a b < Real.pi →
      ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
        f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
        ∀ s t, dist (f s) (f t) = dist a b * dist s t) :
    (∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∨
    ∃ a b : Y, dist a b = Real.pi ∧ (∀ c : Y, c = a ∨ c = b) ∧
      ∃ e : EuclideanCone Y ≃ᵢ ℝ, e tip = 0 ∧
        ∀ t : ℝ, e (twoRayPath a b t) = t := by
  classical
  by_cases hgeo : ∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t
  · exact Or.inl hgeo
  · apply Or.inr
    obtain ⟨a, ha⟩ := not_forall.mp hgeo
    obtain ⟨b, habseg⟩ := not_forall.mp ha
    have hab : dist a b = Real.pi :=
      le_antisymm (hdiam a b) (le_of_not_gt (fun h => habseg (hstrict a b h)))
    have hcover : ∀ c : Y, c = a ∨ c = b := by
      intro c
      by_cases hca : c = a
      · exact Or.inl hca
      · by_cases hcb : c = b
        · exact Or.inr hcb
        · obtain ⟨f, hf, hf0, hf1, hfd, _⟩ :=
            exists_antipodal_segment_through_of_cone_comparison hdiam hcomp hstrict hab hca hcb
          exact (habseg ⟨f, hf, hf0, hf1, by simpa only [hab] using hfd⟩).elim
    exact ⟨a, b, hab, hcover, exists_pointed_line_isometry_of_two_directions hab.ge hcover⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
end
section
set_option autoImplicit false

open Set Metric Filter Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem directions_geodesic_or_tangent_line_of_local_comparison_and_dimH
    {X : Type*} [m : MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    {U : Set X} (hU : IsOpen U) {n : ℕ} (hn : 1 ≤ n) (hdim : dimH U ≤ n)
    (hlocal : ∀ z ∈ U, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ z ∈ Ω)
    {q : X} (hq : q ∈ U) :
    letI : HasAnglesAt q := by
      obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q hq
      exact hasAnglesAt_of_local_fourPointComparison (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
    (∀ a b : SpaceOfDirections q, ∃ f : Icc (0 : ℝ) 1 → SpaceOfDirections q,
      Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∨
    ∃ a b : SpaceOfDirections q, dist a b = Real.pi ∧
      (∀ c : SpaceOfDirections q, c = a ∨ c = b) ∧
      ∃ e : TangentCone q ≃ᵢ ℝ, e EuclideanCone.tip = 0 ∧
        ∀ t : ℝ, e (EuclideanCone.twoRayPath a b t) = t := by
  let : HasAnglesAt q := by
    obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q hq
    exact hasAnglesAt_of_local_fourPointComparison (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
  obtain ⟨_, hstrict⟩ := compact_pi_geodesic_directions_of_local_comparison_and_dimH
    hcurves hU hn hdim hlocal hq
  have hg := tangent_geometry_and_blowup_of_local_comparison_and_dimH
    hcurves hU hn hdim hlocal hq
  exact geodesic_or_pointed_line_of_cone_comparison SpaceOfDirections.dist_le_pi hg.2.2.1 hstrict

theorem directions_geodesic_or_tangent_line_of_intrinsic_eight_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (p : X) {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n)
    (hdim : dimH (ball p (8 * R)) ≤ n)
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω)
    {q : X} (hq : q ∈ ball p (8 * R)) :
    letI : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
      (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal hq
    (∀ a b : SpaceOfDirections q, ∃ f : Icc (0 : ℝ) 1 → SpaceOfDirections q,
      Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∨
    ∃ a b : SpaceOfDirections q, dist a b = Real.pi ∧
      (∀ c : SpaceOfDirections q, c = a ∨ c = b) ∧
      ∃ e : TangentCone q ≃ᵢ ℝ, e EuclideanCone.tip = 0 ∧
        ∀ t : ℝ, e (EuclideanCone.twoRayPath a b t) = t := by
  let : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
    (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal hq
  apply directions_geodesic_or_tangent_line_of_local_comparison_and_dimH
    hcurves isOpen_ball hn hdim _ hq
  intro z hz
  exact (exists_local_fourPointComparison_intrinsicBall_iff hcurves p
    (by positivity : 0 < 8 * R) ⟨z, hz⟩).mp (hlocal ⟨z, hz⟩)

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
section
set_option autoImplicit false

open Set Metric Filter Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X] [CompleteSpace X]
variable (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
  ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
    eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
variable (p : X) {R : ℝ} (hR : 0 < R) {n : ℕ}
variable (hdim : dimH (ball p (8 * R)) ≤ n)
variable (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
  @IsOpen (ball p (8 * R))
    (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
  @fourPointComparison (ball p (8 * R))
    (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω)

include hcurves hR hdim hlocal

theorem directions_geodesic_of_intrinsic_eight_comparison_and_dimH_gt_one
    (hn : 1 ≤ n) (hlower : 1 < dimH (closedBall p R))
    {q : X} (hq : q ∈ ball p (R / 2)) :
    letI : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
      (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
      (by change dist q p < 8 * R; have hh : dist q p < R / 2 := hq; linarith)
    ∀ a b : SpaceOfDirections q, ∃ f : Icc (0 : ℝ) 1 → SpaceOfDirections q,
      Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t := by
  have hq8 : q ∈ ball p (8 * R) := by
    change dist q p < 8 * R
    have hh : dist q p < R / 2 := hq
    linarith
  let : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
    (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal hq8
  let : LocallyCompactSpace (ball p (8 * R)) :=
    locallyCompactSpace_ball_of_intrinsic_local_comparison_and_dimH hcurves p
      (by positivity : 0 < 8 * R) hdim hlocal
  have hlowerT := dimH_closedBall_le_tangent_of_intrinsic_8_buffer hcurves p hR hlocal hq
  rcases directions_geodesic_or_tangent_line_of_intrinsic_eight_comparison_and_dimH
    hcurves p hR hn hdim hlocal hq8 with hsegment | ⟨a, b, _, _, e, _, _⟩
  · exact hsegment
  · have hline : dimH (univ : Set (TangentCone q)) = 1 :=
      e.dimH_univ.trans Real.dimH_univ
    exact False.elim (not_lt_of_ge (hlowerT.trans_eq hline) hlower)

theorem tangent_dimH_eq_of_intrinsic_eight_comparison_and_local_dimH_lower
    (hlower : (n : ENNReal) ≤ dimH (closedBall p R))
    {q : X} (hq : q ∈ ball p (R / 2)) :
    letI : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
      (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
      (by change dist q p < 8 * R; have hh : dist q p < R / 2 := hq; linarith)
    dimH (univ : Set (TangentCone q)) = n := by
  have hq8 : q ∈ ball p (8 * R) := by
    change dist q p < 8 * R
    have hh : dist q p < R / 2 := hq
    linarith
  let : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
    (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal hq8
  let : LocallyCompactSpace (ball p (8 * R)) :=
    locallyCompactSpace_ball_of_intrinsic_local_comparison_and_dimH hcurves p
      (by positivity : 0 < 8 * R) hdim hlocal
  exact le_antisymm (tangent_dimH_le_of_intrinsic_eight_comparison_and_dimH
    hcurves p hR hdim hlocal hq8)
    (hlower.trans (dimH_closedBall_le_tangent_of_intrinsic_8_buffer hcurves p hR hlocal hq))

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
section
set_option autoImplicit false

open Set Metric Filter Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open DifferentialGeometry.MetricGeometry

theorem exists_tangent_polynomial_net_of_local_comparison_and_dimH
    {X : Type*} [m : MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    {U : Set X} (hU : IsOpen U) {n : ℕ} (hdim : dimH U ≤ n)
    (hlocal : ∀ z ∈ U, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ z ∈ Ω)
    {q : X} (hq : q ∈ U) :
    letI : HasAnglesAt q := by
      obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q hq
      exact hasAnglesAt_of_local_fourPointComparison (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
    ∀ B : ℝ, 0 < B → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ F : Finset (TangentCone q),
        (F.card : ℝ) ≤ (2 + 4 * ((4 * (pairedChartDistortion n) ^ 2 *
          Real.sqrt n * Real.sinh 2) * (B + 1))) ^ n * δ ^ (-(n : ℝ)) ∧
        (∀ x ∈ F, dist x EuclideanCone.tip ≤ B) ∧
        ∀ x : TangentCone q, dist x EuclideanCone.tip ≤ B →
          ∃ y ∈ F, dist x y < δ := by
  let : HasAnglesAt q := by
    obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q hq
    exact hasAnglesAt_of_local_fourPointComparison (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
  intro B hB δ hδ hδone
  classical
  by_cases hn : n = 0
  · subst n
    obtain ⟨L, hL, hLU⟩ := Metric.isOpen_iff.mp hU q hq
    have hball : dimH (ball q L) < 1 := by
      have hbound := (dimH_mono hLU).trans hdim
      exact hbound.trans_lt (by norm_num)
    let : Subsingleton X := Metric.subsingleton_of_dimH_ball_lt_one
      (fun a b => by
        obtain ⟨c, hc, hc0, hc1, _⟩ := hcurves a b 1 zero_lt_one
        exact ⟨c, hc, hc0, hc1⟩) hL hball
    let : Subsingleton (TangentCone q) := by
      change Subsingleton (Option ({r : ℝ // 0 < r} × SpaceOfDirections q))
      infer_instance
    refine ⟨{EuclideanCone.tip}, ?_, ?_, ?_⟩
    · simp
    · intro x hx
      have hx0 : x = EuclideanCone.tip := Subsingleton.elim _ _
      simpa only [hx0, dist_self] using hB.le
    · intro x _
      exact ⟨EuclideanCone.tip, Finset.mem_singleton_self _, by
        simpa only [Subsingleton.elim x EuclideanCone.tip, dist_self] using hδ⟩
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hgeometry := tangent_geometry_and_blowup_of_local_comparison_and_dimH
      hcurves hU hn hdim hlocal hq
    let t : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
    have ht : ∀ i, 0 < t i := by intro i; dsimp [t]; positivity
    have hzero : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hconv := hgeometry.2.2.2.2 t ht hzero
    obtain ⟨S, hS, hnet⟩ := exists_uniform_small_scale_nets_of_local_comparison_and_dimH
      hcurves hU hn hdim hlocal hq
    let K : ℝ := 4 * (pairedChartDistortion n) ^ 2 * Real.sqrt n * Real.sinh 2
    have hK : 0 ≤ K := by dsimp [K]; positivity
    apply @PointedGHConverges.exists_internal_finset_net_of_ceil_covering
      (fun _ : ℕ => X) (TangentCone q)
      (fun i => m.rescale (t i)⁻¹ (inv_pos.mpr (ht i))) inferInstance
      (fun _ => q) EuclideanCone.tip hconv B δ (K * (B + 1)) n hB hδ hδone
      (mul_nonneg hK (by linarith))
    have hsmall : ∀ᶠ i in atTop, t i * (B + 1) < S := by
      have hz : Tendsto (fun i => t i * (B + 1)) atTop (𝓝 0) := by
        simpa only [zero_mul] using hzero.mul_const (B + 1)
      exact hz.eventually (gt_mem_nhds hS)
    filter_upwards [hsmall] with i hi
    obtain ⟨F, hcard, hF, hcover⟩ := hnet (t i * (B + 1))
      (mul_pos (ht i) (by linarith)) hi ((δ / 4) / (B + 1)) (by positivity)
    have hquot : K / ((δ / 4) / (B + 1)) = K * (B + 1) / (δ / 4) := by field_simp
    refine ⟨F, ?_, ?_, ?_⟩
    · change F.card ≤ (1 + Nat.ceil (K / ((δ / 4) / (B + 1)))) ^ n at hcard
      simpa only [hquot] using hcard
    · intro x hx
      change (t i)⁻¹ * dist x q ≤ B + 1
      have hdist : dist x q ≤ t i * (B + 1) := hF hx
      have := mul_le_mul_of_nonneg_left hdist (inv_pos.mpr (ht i)).le
      simpa only [← mul_assoc, inv_mul_cancel₀ (ht i).ne', one_mul] using this
    · intro x hx
      change (t i)⁻¹ * dist x q ≤ B + 1 at hx
      have hdist : dist x q ≤ t i * (B + 1) := by
        have := mul_le_mul_of_nonneg_left hx (ht i).le
        simpa only [← mul_assoc, mul_inv_cancel₀ (ht i).ne', one_mul] using this
      obtain ⟨y, hy, hxy⟩ := hcover x hdist
      refine ⟨y, hy, ?_⟩
      change (t i)⁻¹ * dist x y ≤ δ / 4
      have hbound : (t i)⁻¹ * (((δ / 4) / (B + 1)) * (t i * (B + 1))) = δ / 4 := by
        field_simp [(ht i).ne', show B + 1 ≠ 0 by linarith]
      exact (mul_lt_mul_of_pos_left hxy (inv_pos.mpr (ht i))).le.trans_eq hbound

theorem exists_tangent_polynomial_net_of_intrinsic_eight_comparison_and_dimH
    {X : Type*} [m : MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (p : X) {R : ℝ} (hR : 0 < R) {n : ℕ}
    (hdim : dimH (ball p (8 * R)) ≤ n)
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω)
    {q : X} (hq : q ∈ ball p (8 * R)) :
    letI : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
      (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal hq
    ∀ B : ℝ, 0 < B → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ F : Finset (TangentCone q),
        (F.card : ℝ) ≤ (2 + 4 * ((4 * (pairedChartDistortion n) ^ 2 *
          Real.sqrt n * Real.sinh 2) * (B + 1))) ^ n * δ ^ (-(n : ℝ)) ∧
        (∀ x ∈ F, dist x EuclideanCone.tip ≤ B) ∧
        ∀ x : TangentCone q, dist x EuclideanCone.tip ≤ B →
          ∃ y ∈ F, dist x y < δ := by
  let : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
    (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal hq
  apply exists_tangent_polynomial_net_of_local_comparison_and_dimH hcurves isOpen_ball hdim _ hq
  intro z hz
  exact (exists_local_fourPointComparison_intrinsicBall_iff hcurves p
    (by positivity : 0 < 8 * R) ⟨z, hz⟩).mp (hlocal ⟨z, hz⟩)

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
section
set_option autoImplicit false

open Set Metric Filter Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open DifferentialGeometry.MetricGeometry

theorem direction_covering_and_dimH_of_local_comparison_and_dimH
    {X : Type*} [m : MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    {U : Set X} (hU : IsOpen U) {n : ℕ} (hdim : dimH U ≤ n)
    (hlocal : ∀ z ∈ U, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ z ∈ Ω)
    {q : X} (hq : q ∈ U) :
    letI : HasAnglesAt q := by
      obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q hq
      exact hasAnglesAt_of_local_fourPointComparison (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ F : Finset (SpaceOfDirections q),
      (F.card : ℝ) ≤ 3 ^ n * (2 + 4 * ((4 * (pairedChartDistortion n) ^ 2 *
        Real.sqrt n * Real.sinh 2) * (5 + 1))) ^ n * δ ^ (-((n - 1 : ℕ) : ℝ)) ∧
      ∀ u : SpaceOfDirections q, ∃ v ∈ F, dist u v < δ) ∧
      dimH (univ : Set (SpaceOfDirections q)) ≤ (n - 1 : ℕ) := by
  let : HasAnglesAt q := by
    obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q hq
    exact hasAnglesAt_of_local_fourPointComparison (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
  classical
  by_cases hn : n = 0
  · subst n
    obtain ⟨L, hL, hLU⟩ := Metric.isOpen_iff.mp hU q hq
    have hball : dimH (ball q L) < 1 := by
      have hbound := (dimH_mono hLU).trans hdim
      exact hbound.trans_lt (by norm_num)
    let : Subsingleton X := Metric.subsingleton_of_dimH_ball_lt_one
      (fun a b => by
        obtain ⟨c, hc, hc0, hc1, _⟩ := hcurves a b 1 zero_lt_one
        exact ⟨c, hc, hc0, hc1⟩) hL hball
    constructor
    · intro δ hδ _
      exact ⟨∅, by simp, fun u => isEmptyElim u⟩
    · have he : (univ : Set (SpaceOfDirections q)) = ∅ := by
        exact Set.eq_empty_of_isEmpty _
      simp [he]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    let C : ℝ := (2 + 4 * ((4 * (pairedChartDistortion n) ^ 2 *
      Real.sqrt n * Real.sinh 2) * (5 + 1))) ^ n
    have hC : 0 < C := by dsimp [C]; positivity
    have hnets : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ S : Finset (TangentCone q),
        (S.card : ℝ) ≤ C * ε ^ (-(n : ℝ)) ∧
        ∀ x : TangentCone q, dist x EuclideanCone.tip ≤ 5 → ∃ y ∈ S, dist x y ≤ ε := by
      intro ε hε hεone
      obtain ⟨S, hcard, _, hcover⟩ := exists_tangent_polynomial_net_of_local_comparison_and_dimH
        hcurves hU hdim hlocal hq 5 (by norm_num) ε hε hεone
      exact ⟨S, hcard, fun x hx => by
        obtain ⟨y, hy, hxy⟩ := hcover x hx
        exact ⟨y, hy, hxy.le⟩⟩
    constructor
    · intro δ hδ hδone
      exact EuclideanCone.exists_finset_net_base_of_polynomial_covering
        SpaceOfDirections.dist_le_pi hn hC hδ hδone hnets
    · simpa only [ENNReal.ofReal_natCast] using
        EuclideanCone.dimH_base_le_of_polynomial_covering SpaceOfDirections.dist_le_pi hn hC hnets

theorem direction_covering_and_dimH_of_intrinsic_eight_comparison_and_dimH
    {X : Type*} [m : MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (p : X) {R : ℝ} (hR : 0 < R) {n : ℕ}
    (hdim : dimH (ball p (8 * R)) ≤ n)
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω)
    {q : X} (hq : q ∈ ball p (8 * R)) :
    letI : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
      (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal hq
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ F : Finset (SpaceOfDirections q),
      (F.card : ℝ) ≤ 3 ^ n * (2 + 4 * ((4 * (pairedChartDistortion n) ^ 2 *
        Real.sqrt n * Real.sinh 2) * (5 + 1))) ^ n * δ ^ (-((n - 1 : ℕ) : ℝ)) ∧
      ∀ u : SpaceOfDirections q, ∃ v ∈ F, dist u v < δ) ∧
      dimH (univ : Set (SpaceOfDirections q)) ≤ (n - 1 : ℕ) := by
  let : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
    (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal hq
  apply direction_covering_and_dimH_of_local_comparison_and_dimH hcurves isOpen_ball hdim _ hq
  intro z hz
  exact (exists_local_fourPointComparison_intrinsicBall_iff hcurves p
    (by positivity : 0 < 8 * R) ⟨z, hz⟩).mp (hlocal ⟨z, hz⟩)

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_global_exact_tangent_direction_dimH_of_local_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    {n : ℕ} (hdim : dimH (univ : Set X) ≤ n)
    (hlocal : ∀ p : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ p ∈ Ω) :
    ∃ m : ℕ, m ≤ n ∧ dimH (univ : Set X) = m ∧
      (∀ V : Set X, IsOpen V → V.Nonempty → dimH V = m) ∧
      ∀ q : X,
        letI : HasAnglesAt q := by
          obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
          exact hasAnglesAt_of_local_fourPointComparison
            (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
        dimH (univ : Set (TangentCone q)) = m ∧
          dimH (univ : Set (SpaceOfDirections q)) = (m - 1 : ℕ) ∧
          (1 < m → ∀ a b : SpaceOfDirections q,
            ∃ f : Icc (0 : ℝ) 1 → SpaceOfDirections q,
              Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
              ∀ s t, dist (f s) (f t) = dist a b * dist s t) := by
  classical
  rcases isEmpty_or_nonempty X with hempty | hnonempty
  · have hz (V : Set X) : dimH V = 0 :=
      Set.Subsingleton.dimH_zero (fun x _ => isEmptyElim x)
    refine ⟨0, Nat.zero_le n, by simpa only [Nat.cast_zero] using hz univ, ?_⟩
    constructor
    · intro V _ _
      simpa only [Nat.cast_zero] using hz V
    · intro q
      exact isEmptyElim q
  · let p : X := Classical.choice hnonempty
    have hlocalized (R : ℝ) (hR : 0 < R) :
        ∃ m : ℕ, m ≤ n ∧ dimH (closedBall p R) = m ∧
          ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ ball p (R / 2) → dimH V = m := by
      apply exists_local_integer_dimH_of_intrinsic_eight_comparison_and_dimH
        hcurves p hR ((dimH_mono (subset_univ _)).trans hdim)
      intro z
      exact (exists_local_fourPointComparison_intrinsicBall_iff hcurves p
        (by positivity : 0 < 8 * R) z).mpr (hlocal z.val)
    obtain ⟨m, hmn, hclosed, hopen⟩ := hlocalized 1 zero_lt_one
    have hlarge (R : ℝ) (hR : 1 ≤ R) :
        dimH (closedBall p R) = m ∧
          ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ ball p (R / 2) → dimH V = m := by
      obtain ⟨k, _, hclosedR, hopenR⟩ := hlocalized R (by linarith)
      have hballne : (ball p (1 / 4 : ℝ)).Nonempty := ⟨p, mem_ball_self (by norm_num)⟩
      have heqone := hopen (ball p (1 / 4)) isOpen_ball hballne (ball_subset_ball (by norm_num))
      have heqR := hopenR (ball p (1 / 4)) isOpen_ball hballne (ball_subset_ball (by linarith))
      have heq : (k : ENNReal) = m := heqR.symm.trans heqone
      refine ⟨hclosedR.trans heq, ?_⟩
      intro V hV hVne hsub
      exact (hopenR V hV hVne hsub).trans heq
    have hglobal : dimH (univ : Set X) = m := by
      apply le_antisymm
      · rw [← iUnion_closedBall_nat p, dimH_iUnion]
        apply iSup_le
        intro k
        by_cases hk : k = 0
        · subst k
          simpa only [Nat.cast_zero] using
            (dimH_mono (closedBall_subset_closedBall (by norm_num : (0 : ℝ) ≤ 1))).trans_eq hclosed
        · exact (hlarge k (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)).1.le
      · rw [← hclosed]
        exact dimH_mono (subset_univ _)
    have hopen' : ∀ V : Set X, IsOpen V → V.Nonempty → dimH V = m := by
      intro V hV hVne
      obtain ⟨q, hq⟩ := hVne
      let R : ℝ := 2 * dist q p + 2
      have hR : 1 ≤ R := by dsimp [R]; linarith [dist_nonneg (x := q) (y := p)]
      have hqR : q ∈ ball p (R / 2) := by
        change dist q p < R / 2
        dsimp [R]
        linarith
      have hsmall := (hlarge R hR).2 (V ∩ ball p (R / 2)) (hV.inter isOpen_ball)
        ⟨q, hq, hqR⟩ inter_subset_right
      apply le_antisymm
      · exact (dimH_mono (subset_univ V)).trans_eq hglobal
      · rw [← hsmall]
        exact dimH_mono inter_subset_left
    refine ⟨m, hmn, hglobal, hopen', ?_⟩
    intro q
    let : HasAnglesAt q := by
      obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
      exact hasAnglesAt_of_local_fourPointComparison
        (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
    have hdim8 : dimH (ball q (8 * (1 : ℝ))) ≤ m :=
      (dimH_mono (subset_univ _)).trans_eq hglobal
    have hlocal8 : ∀ z : ball q (8 * (1 : ℝ)), ∃ Ω : Set (ball q (8 * (1 : ℝ))),
        @IsOpen (ball q (8 * (1 : ℝ)))
          (intrinsicBallMetricSpace hcurves q (by norm_num : (0 : ℝ) < 8 * 1)).toUniformSpace.toTopologicalSpace Ω ∧
        @fourPointComparison (ball q (8 * (1 : ℝ)))
          (intrinsicBallMetricSpace hcurves q (by norm_num : (0 : ℝ) < 8 * 1)) 1 Ω ∧ z ∈ Ω := by
      intro z
      exact (exists_local_fourPointComparison_intrinsicBall_iff hcurves q
        (by norm_num : (0 : ℝ) < 8 * 1) z).mpr (hlocal z.val)
    obtain ⟨k, _, hclosed1, hopenk, hT⟩ :=
      exists_common_tangent_dimH_of_intrinsic_eight_comparison_and_dimH
        hcurves q zero_lt_one hdim8 hlocal8
    have hhalfne : (ball q (1 / 2 : ℝ)).Nonempty :=
      ⟨q, mem_ball_self (by norm_num)⟩
    have hk : (k : ENNReal) = m :=
      (hopenk _ isOpen_ball hhalfne (Subset.refl _)).symm.trans
        (hopen' _ isOpen_ball hhalfne)
    have hTq : dimH (univ : Set (TangentCone q)) = m :=
      (hT q (mem_ball_self (by norm_num))).trans hk
    have hdir : dimH (univ : Set (SpaceOfDirections q)) ≤ (m - 1 : ℕ) :=
      (direction_covering_and_dimH_of_local_comparison_and_dimH
        hcurves isOpen_univ hglobal.le (fun z _ => hlocal z) (mem_univ q)).2
    have hgeo : 1 < m → ∀ a b : SpaceOfDirections q,
        ∃ f : Icc (0 : ℝ) 1 → SpaceOfDirections q,
          Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
          ∀ s t, dist (f s) (f t) = dist a b * dist s t := by
      intro hm
      have hlower : (1 : ENNReal) < dimH (closedBall q (1 : ℝ)) := by
        rw [hclosed1, hk]
        exact_mod_cast hm
      exact directions_geodesic_of_intrinsic_eight_comparison_and_dimH_gt_one
        hcurves q zero_lt_one hdim8 hlocal8 (by omega) hlower
        (mem_ball_self (by norm_num))
    refine ⟨hTq, le_antisymm hdir ?_, hgeo⟩
    cases m with
    | zero => simp only [Nat.zero_sub, Nat.cast_zero]; exact zero_le
    | succ k =>
        have hcone := EuclideanCone.dimH_univ_le_dimH_base_add_one
          (Y := SpaceOfDirections q)
        change dimH (univ : Set (TangentCone q)) ≤
          dimH (univ : Set (SpaceOfDirections q)) + 1 at hcone
        rw [hTq] at hcone
        have hsum : (k : ENNReal) + 1 ≤ dimH (univ : Set (SpaceOfDirections q)) + 1 := by
          simpa only [Nat.cast_succ] using hcone
        have hlow : (k : ENNReal) ≤ dimH (univ : Set (SpaceOfDirections q)) :=
          (ENNReal.add_le_add_iff_right (by simp : (1 : ENNReal) ≠ ⊤)).mp hsum
        simpa only [Nat.succ_sub_one] using hlow

theorem exists_global_integer_dimH_of_local_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    {n : ℕ} (hdim : dimH (univ : Set X) ≤ n)
    (hlocal : ∀ p : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ p ∈ Ω) :
    ∃ m : ℕ, m ≤ n ∧ dimH (univ : Set X) = m ∧
      ∀ V : Set X, IsOpen V → V.Nonempty → dimH V = m := by
  obtain ⟨m, hmn, hglobal, hopen, _⟩ :=
    exists_global_exact_tangent_direction_dimH_of_local_comparison_and_dimH hcurves hdim hlocal
  exact ⟨m, hmn, hglobal, hopen⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
