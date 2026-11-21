module

public import DifferentialGeometry.Geometry.Metric.CloudPrunedPlanes
public import DifferentialGeometry.Geometry.Metric.LargeCloudAffineMarkerLocality
public import DifferentialGeometry.Geometry.Metric.RetainedMarkerLocality

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric DifferentialGeometry.Analysis
open scoped BigOperators

namespace DifferentialGeometry.MetricGeometry

theorem actualCloud_contributor_marker_locality
    {M H E A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F' : M → H) (ρ : M → ℝ) (V : A → Submodule ℝ H) (marker : A → H → ℝ) (R : A → ℝ)
    (hR : ∀ i, 0 < R i) (hmarker : ∀ i, LipschitzWith 1 (marker i))
    (hfull : ∀ q, ∃ i, marker i (F' q) = R i)
    (hnonneg : ∀ i q, 0 ≤ marker i (F' q))
    (hsupport : ∀ i q, 0 < marker i (F' q) → 3 * R i / 4 ≤ ρ q ∧ ρ q ≤ 5 * R i / 4)
    (hblock : ∀ i q, marker i (F' q) = 0 → (V i).starProjection (F' q) = 0)
    {b σ : ℝ} (hb : 1 ≤ b) (hσ : 0 ≤ σ) (hσb : 640 * b * σ ≤ 1)
    (select model : H → M) (ref : H → A) (Tm : H → E →L[ℝ] H)
    (p : M) (x : H) (hx : F' p = x) (hselx : F' (select x) = x)
    (u : H) (hselu : F' (select u) = u) (hmodel : F' (model u) = u)
    (hfullu : marker (ref u) u = R (ref u))
    (hmeet : (closedBall u (80 * b * (σ * ρ (select u))) ∩
      ball x (8 * b * (σ * ρ (select x)))).Nonempty)
    (i : A) (hi : R i < ρ p / 16) :
    (V i).starProjection u = 0 ∧
      LinearMap.range (((actualCloudPrunedProjection V R (ref u)).comp (Tm u) : E →L[ℝ] H) :
        E →ₗ[ℝ] H) ≤ (V i)ᗮ := by
  have hb0 : 0 ≤ b := by linarith
  have hsmall : (128 * b) * σ ≤ 1 / 5 := by nlinarith
  have hlt : R i < R (ref u) / 2 :=
    small_radius_lt_half_reference_of_contributing_support F' ρ marker R hR hmarker hfull
      hsupport hb0 hσ hsmall p (select x) (select u) (model u) (hselx.trans hx.symm)
      (hselu.trans hmodel.symm) (by rw [hselu, hselx]; exact hmeet) (ref u) i
      (by rw [hmodel]; exact hfullu) hi
  have hRa := hsupport (ref u) (model u) (by rw [hmodel, hfullu]; exact hR _)
  have hzero : marker i (F' (model u)) = 0 := by
    apply le_antisymm ?_ (hnonneg i (model u))
    by_contra hpos
    have hs := hsupport i (model u) (lt_of_not_ge hpos)
    linarith [hs.2, hRa.1, hR (ref u)]
  refine ⟨by rw [← hmodel]; exact hblock i (model u) hzero, ?_⟩
  rintro w ⟨t, rfl⟩
  exact actualCloudPrunedProjection_apply_mem_orthogonal V R (ref u) i hlt.le (Tm u t)

theorem actualCloud_zero_set_small_marker_locality
    {M H E A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F' : M → H) (ρ : M → ℝ) (V : A → Submodule ℝ H) (marker : A → H → ℝ) (R : A → ℝ)
    (hR : ∀ i, 0 < R i) (hmarker : ∀ i, LipschitzWith 1 (marker i))
    (hfull : ∀ q, ∃ i, marker i (F' q) = R i)
    (hnonneg : ∀ i q, 0 ≤ marker i (F' q))
    (hsupport : ∀ i q, 0 < marker i (F' q) → 3 * R i / 4 ≤ ρ q ∧ ρ q ≤ 5 * R i / 4)
    (hblock : ∀ i q, marker i (F' q) = 0 → (V i).starProjection (F' q) = 0)
    {ε σ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ : 0 < σ) (hσε : σ ≤ ε / 640)
    (I : Set H) (hI : I.Finite) (select model : H → M) (ref : H → A) (Tm : H → E →L[ℝ] H)
    (hselI : ∀ u ∈ I, F' (select u) = u) (hmodel : ∀ u ∈ I, F' (model u) = u)
    (hfullI : ∀ u ∈ I, marker (ref u) u = R (ref u))
    (p : M) (x : H) (hx : F' p = x) (hselx : F' (select x) = x)
    (htube : ball x (8 * ε⁻¹ * (σ * ρ (select x))) ⊆
      ⋃ u ∈ I, ball u (20 * ε⁻¹ * (σ * ρ (select u)))) :
    let r : H → ℝ := fun u => σ * ρ (select u)
    let P : H → Submodule ℝ H := fun u =>
      LinearMap.range (((actualCloudPrunedProjection V R (ref u)).comp (Tm u) : E →L[ℝ] H) :
        E →ₗ[ℝ] H)
    let w : H → H → ℝ := fun c y => ballCutoff c (40 * ε⁻¹ * r c) (2 * (40 * ε⁻¹ * r c)) y /
        (∑ a ∈ hI.toFinset, ballCutoff a (40 * ε⁻¹ * r a) (2 * (40 * ε⁻¹ * r a)) y)
    let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2), Module.End.eigenspace
        (∑ c ∈ hI.toFinset, w c y • (P c)ᗮ.starProjection).toLinearMap μ
    let η : H → H := fun y => (Q y).starProjection (y - ∑ c ∈ hI.toFinset, w c y • c)
    ∀ z ∈ ball x (r x), ∀ y : H, η y = 0 →
      ‖y - (x + (P x).starProjection (z - x))‖ ≤ ε * r x →
      ∀ i, R i < ρ p / 16 → (V i).starProjection y = 0 := by
  intro r P w Q η z hz y hy hyval i hi
  have hr : ∀ c ∈ I, 0 < r c := by
    intro c _
    obtain ⟨j, hj⟩ := hfull (select c)
    have hs := hsupport j (select c) (by rw [hj]; exact hR j)
    exact mul_pos hσ (by linarith [hR j, hs.1])
  have hb : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hσb : 640 * ε⁻¹ * σ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hσε (by positivity : (0 : ℝ) ≤ 640 * ε⁻¹)
    have heq : 640 * ε⁻¹ * (ε / 640) = 1 := by field_simp
    linarith
  have hcontrib : ∀ c ∈ I, (closedBall c (80 * ε⁻¹ * r c) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
      (V i).starProjection c = 0 ∧ P c ≤ (V i)ᗮ := fun c hc hmeet =>
    actualCloud_contributor_marker_locality F' ρ V marker R hR hmarker hfull hnonneg hsupport
      hblock hb hσ.le hσb select model ref Tm p x hx hselx c (hselI c hc) (hmodel c hc)
      (hfullI c hc) hmeet i hi
  have hloc := large_cloud_affine_marker_locality I hI r P hε hε1 hr x htube (V i) 0 hcontrib
  exact hloc.2.2 z hz y hy hyval

theorem actualCloud_coordinate_lipschitz (j : Fin 2) :
    LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin 2) =>
      innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) z) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [Real.dist_eq, ← map_sub, dist_eq_norm, NNReal.coe_one, one_mul, innerSL_apply_apply]
  calc |inner ℝ (EuclideanSpace.single j (1 : ℝ)) (z - w)|
      ≤ ‖EuclideanSpace.single j (1 : ℝ)‖ * ‖z - w‖ := abs_real_inner_le_norm _ _
    _ = ‖z - w‖ := by rw [PiLp.norm_single, norm_one, one_mul]

theorem prunedProjection_coordinatePlane_kills_normal :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j => EuclideanSpace.single j 1
    let V : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun j => ℝ ∙ e j
    let R : Fin 2 → ℝ := ![1, 1 / 100]
    (V 1).starProjection (e 0) = 0 ∧ (e 0 + e 1) 1 ≠ 0 ∧
      actualCloudPrunedProjection V R 0 (e 0 + e 1) 1 = 0 := by
  intro e V R
  let coord : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun j => innerSL ℝ (e j)
  have hcoord : ∀ j y, coord j y = y j := by
    intro j y
    simp only [coord, e, innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  have hR0 : R 0 = 1 := rfl
  have hR1 : R 1 = 1 / 100 := rfl
  have he00 : e 0 0 = 1 := by simp [e]
  have he01 : e 0 1 = 0 := by simp [e]
  have hproj_zero : ∀ (j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)), y j = 0 →
      (V j).starProjection y = 0 := by
    intro j y hy
    apply ((V j).starProjection_apply_eq_zero_iff).mpr
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← innerSL_apply_apply (𝕜 := ℝ)]
    change coord j y = 0
    rw [hcoord, hy]
  have hmeet : (closedBall (e 0) (80 * 1 * ((1 / 640 : ℝ) * 1)) ∩
      ball (e 0) (8 * 1 * ((1 / 640 : ℝ) * 1))).Nonempty :=
    ⟨e 0, mem_closedBall_self (by norm_num), mem_ball_self (by norm_num)⟩
  have hres := actualCloud_contributor_marker_locality (M := Unit) (E := ℝ)
    (fun _ => e 0) (fun _ => 1) V (fun j z => coord j z) R
    (by intro j; fin_cases j <;> simp [R])
    (fun j => actualCloud_coordinate_lipschitz j)
    (fun _ => ⟨0, by rw [hcoord, he00, hR0]⟩)
    (by intro j q; fin_cases j <;> simp [hcoord, he00, he01])
    (by
      intro j q hpos
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, hR0]; norm_num
      · simp only [Fin.mk_one, Fin.isValue, hcoord, he01] at hpos
        exact absurd hpos (lt_irrefl 0))
    (by
      intro j q hzero
      exact hproj_zero j (e 0) (by rw [← hcoord]; exact hzero))
    (b := 1) (σ := 1 / 640) le_rfl (by norm_num) (by norm_num)
    (fun _ => ()) (fun _ => ()) (fun _ => 0)
    (fun _ => ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (e 0 + e 1))
    () (e 0) rfl rfl (e 0) rfl rfl (by rw [hcoord, he00, hR0]) hmeet 1
    (by rw [hR1]; norm_num)
  obtain ⟨hcentre, hplane⟩ := hres
  have hmem : actualCloudPrunedProjection V R 0 (e 0 + e 1) ∈ (V 1)ᗮ := by
    apply hplane
    exact ⟨(1 : ℝ), by simp⟩
  refine ⟨hcentre, by simp [e], ?_⟩
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← innerSL_apply_apply (𝕜 := ℝ)] at hmem
  change coord 1 (actualCloudPrunedProjection V R 0 (e 0 + e 1)) = 0 at hmem
  rwa [hcoord] at hmem

end DifferentialGeometry.MetricGeometry
