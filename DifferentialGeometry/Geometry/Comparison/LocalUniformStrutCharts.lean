module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.HyperbolicEstimates
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.HyperbolicSlope
public import DifferentialGeometry.Geometry.Comparison.AngularObstruction
public import DifferentialGeometry.Geometry.Comparison.ConsistentEndpointDirections
public import DifferentialGeometry.Geometry.Comparison.EuclideanTangentDirections
public import DifferentialGeometry.Geometry.Comparison.HingeModel
public import DifferentialGeometry.Geometry.Comparison.IntrinsicLocalComparison
public import DifferentialGeometry.Geometry.Comparison.SimplexStrutShortening
public import DifferentialGeometry.Geometry.Comparison.StrutVertexStability
public import DifferentialGeometry.Topology.MetricSpace.EndpointReversalCoordinates
public import DifferentialGeometry.Geometry.Comparison.IntrinsicAngularObstruction
import all DifferentialGeometry.Geometry.Comparison.IntrinsicEightHingeComparison

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open Real

noncomputable def shortHingeScale (a₀ θ : ℝ) : ℝ :=
  min 1 (min (a₀ / 2) ((sin θ / 2) * tanh a₀))

theorem shortHingeScale_pos {a₀ θ : ℝ} (ha₀ : 0 < a₀)
    (hθ : 0 < θ) (hθhalf : θ < Real.pi / 2) : 0 < shortHingeScale a₀ θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
  have ht : 0 < tanh a₀ := by rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.mpr ha₀) (cosh_pos _)
  exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))

private theorem tanh_le_of_le {a b : ℝ} (hab : a ≤ b) : tanh a ≤ tanh b := by
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (cosh_pos a) (cosh_pos b)]
  have h := sinh_nonneg_iff.mpr (sub_nonneg.mpr hab)
  rw [sinh_sub] at h
  nlinarith

theorem modelSide_short_hinge_le {a₀ a ℓ θ α : ℝ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hℓ : 0 < ℓ)
    (hθ : 0 < θ) (hθhalf : θ < Real.pi / 2)
    (hα : 0 ≤ α) (hαθ : α ≤ Real.pi / 2 - θ)
    (hshort : ℓ ≤ shortHingeScale a₀ θ) :
    modelSideNegCurvature 1 a ℓ α ≤ a - (sin θ / 2) * ℓ := by
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
  have hsinone := sin_le_one θ
  have hℓone : ℓ ≤ 1 := hshort.trans (min_le_left _ _)
  have hℓa : ℓ ≤ a₀ / 2 := hshort.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hℓtanh : ℓ ≤ (sin θ / 2) * tanh a :=
    (hshort.trans ((min_le_right _ _).trans (min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_left (tanh_le_of_le ha) (by positivity))
  have hcos : sin θ ≤ cos α := by
    rw [← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi hα (by linarith [pi_pos]) hαθ
  have ha' : 0 < a := ha₀.trans_le ha
  have htarget : 0 ≤ a - (sin θ / 2) * ℓ := by
    have hh := mul_le_mul_of_nonneg_right hsinone hℓ.le
    nlinarith
  have hlinear : ℓ * cosh a ≤ (sin θ / 2) * sinh a := by
    rw [tanh_eq_sinh_div_cosh, ← mul_div_assoc] at hℓtanh
    exact (le_div_iff₀ (cosh_pos a)).mp hℓtanh
  have hquadratic : cosh a * ℓ ^ 2 ≤ (sin θ / 2) * sinh a * ℓ := by
    nlinarith [mul_le_mul_of_nonneg_right hlinear hℓ.le]
  have hcosh := cosh_sub_one_le_sq hℓ.le hℓone
  have hsinh := self_le_sinh_iff.mpr hℓ.le
  have hbound : cosh (modelSideNegCurvature 1 a ℓ α) ≤
      cosh a - (sin θ / 2) * sinh a * ℓ := by
    have hlaw := cosh_sqrt_mul_modelSideNegCurvature (κ := 1) (by norm_num) ha'.le hℓ.le (θ := α)
    norm_num only [sqrt_one, one_mul] at hlaw
    have h₁ := mul_le_mul_of_nonneg_left hcos (mul_nonneg
      (sinh_nonneg_iff.mpr ha'.le) (sinh_nonneg_iff.mpr hℓ.le))
    have h₂ := mul_le_mul_of_nonneg_left hcosh (cosh_pos a).le
    have h₃ := mul_le_mul_of_nonneg_left hsinh (mul_nonneg hsin.le (sinh_nonneg_iff.mpr ha'.le))
    nlinarith
  have hslope := cosh_sub_le_sinh_mul_sub htarget
    (sub_le_self a (mul_nonneg (by positivity) hℓ.le)) le_rfl
  have hh : cosh (modelSideNegCurvature 1 a ℓ α) ≤ cosh (a - (sin θ / 2) * ℓ) := by
    nlinarith
  have hle := cosh_le_cosh.mp hh
  rwa [abs_of_nonneg (modelSideNegCurvature_nonneg ha'.le hℓ.le), abs_of_nonneg htarget] at hle

end DifferentialGeometry.Geometry.Comparison.Toponogov

namespace Metric.MinimizingHinge

open DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X] {p q : X}

theorem distance_drop_of_short_hinge (H : MinimizingHinge p q) {a₀ θ : ℝ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ dist H.center p) (hℓ : 0 < dist H.center q)
    (hθ : 0 < θ) (hθhalf : θ < Real.pi / 2)
    (hangle : H.germAngle 1 ≤ Real.pi / 2 - θ)
    (hcomparison : dist p q ≤ H.modelSide 1)
    (hshort : dist H.center q ≤ shortHingeScale a₀ θ) :
    (Real.sin θ / 2) * dist H.center q ≤ dist H.center p - dist p q := by
  have h := modelSide_short_hinge_le ha₀ ha hℓ hθ hθhalf
    (H.germAngle_mem_Icc 1).1 hangle hshort
  change H.modelSide 1 ≤ _ at h
  linarith

end Metric.MinimizingHinge
end

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open Set _root_.Metric
open scoped NNReal

universe u v
variable {X : Type u} [MetricSpace X] {m : ℕ} {q : X} {ρ a₀ θ : ℝ}

theorem exists_centered_distance_embedding_of_angular_obstruction
    (hρ : 0 < ρ) (ha₀ : 0 < a₀) (hθ : 0 < θ) (hθhalf : θ < Real.pi / 2)
    (a : Fin (m + 1) → X) (D : ball q ρ → Type v) [∀ x, MetricSpace (D x)]
    (ζ : ∀ x, Fin (m + 1) → D x)
    (ha : ∀ x : ball q ρ, ∀ j, a₀ ≤ dist x.val (a j))
    (hscale : 2 * ρ ≤ shortHingeScale a₀ θ)
    (hζ : ∀ x : ball q ρ, ∀ i j, i ≠ j →
      Real.pi / 2 + θ < dist (ζ x i) (ζ x j))
    (hangular : ∀ x : ball q ρ, AngularObstruction (D x) m θ)
    (hhinges : ∀ x y : ball q ρ, x ≠ y →
      ∃ ξ : D x, ∀ j, ∃ H : MinimizingHinge (a j) y.val,
        H.center = x.val ∧ H.germAngle 1 = dist ξ (ζ x j) ∧ dist (a j) y.val ≤ H.modelSide 1) :
    let F : ball q ρ → PiLp 2 (fun _ : Fin m => ℝ) := fun x =>
      distanceCoordinates 2 (fun j : Fin m => a j.succ) x -
        distanceCoordinates 2 (fun j : Fin m => a j.succ) q
    F ⟨q, mem_ball_self hρ⟩ = 0 ∧
      (∀ x y, (Real.sin θ / 2) * dist x y ≤ dist (F x) (F y)) ∧
      LipschitzWith (NNReal.sqrt m) F ∧
      ∃ e : ball q ρ ≃ₜ range F, ∀ x, (e x : PiLp 2 (fun _ : Fin m => ℝ)) = F x := by
  have hμ : 0 < Real.sin θ / 2 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
    positivity
  apply exists_centered_distance_embedding_of_endpoint_reversal a (mem_ball_self hρ) hμ
  intro x hx y hy hxy
  let xx : ball q ρ := ⟨x, hx⟩
  let yy : ball q ρ := ⟨y, hy⟩
  have hne : xx ≠ yy := fun hh => hxy (congrArg Subtype.val hh)
  obtain ⟨ξ, hH⟩ := hhinges xx yy hne
  obtain ⟨j, hj⟩ := (hangular xx).exists_acute_anchor (ζ xx) (hζ xx) ξ
  obtain ⟨H, hc, hangle, hcomparison⟩ := hH j
  have hlen : dist x y < 2 * ρ := by
    have ht := dist_triangle x q y
    rw [dist_comm q y] at ht
    have hx' : dist x q < ρ := hx
    have hy' : dist y q < ρ := hy
    linarith
  have hdrop := H.distance_drop_of_short_hinge ha₀
    (by rw [hc]; exact ha xx j)
    (by rw [hc]; exact dist_pos.mpr hxy) hθ hθhalf
    (by rw [hangle]; exact hj) hcomparison
    (by rw [hc]; exact hlen.le.trans hscale)
  rw [hc, dist_comm (a j) y] at hdrop
  exact ⟨j, hdrop⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open Set _root_.Metric Filter
open scoped _root_.Topology NNReal

noncomputable def strutChartDistortion (n : ℕ) : ℝ :=
  max (Real.sqrt n) (2 / Real.sin (8 * (n : ℝ))⁻¹)

private noncomputable def euclideanZeroPadding {m n : ℕ} (hmn : m ≤ n) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  let e : Fin m ⊕ Fin (n-m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
  let Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n-m))) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin (n-m) => ℝ))
  let I : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n-m))) :=
    { toLinearMap := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (LinearMap.inl ℝ _ _)
      norm_map' := fun v => by
        change ‖WithLp.toLp 2 (v, (0 : EuclideanSpace ℝ (Fin (n-m))))‖ = ‖v‖
        exact WithLp.norm_toLp_fst 2 _ _ v }
  exact Q.symm.toLinearIsometry.comp I

theorem exists_uniform_strut_chart_of_dense_directions
    {X : Type*} {T : Type*} [MetricSpace X] {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {p q : X} {R η : ℝ} (hR : 0 < R) (hq : dist q p < R / 2) (hη : 0 < η)
    (ξ : T → {v : EuclideanSpace ℝ (Fin m) // ‖v‖ = 1})
    (γ : T → ℝ → X) (r : T → ℝ)
    (hr : ∀ t, 0 < r t)
    (hradial : ∀ t, ∀ s ∈ Ioc (0 : ℝ) (r t), dist q (γ t s) = s)
    (hdense : ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ t, InnerProductGeometry.angle v (ξ t).val < ε)
    (hangle : ∀ t u, Tendsto
      (fun s : ℝ => comparisonAngleNegCurvature 1 s s (dist (γ t s) (γ u s)))
      (𝓝[>] (0 : ℝ)) (𝓝 (InnerProductGeometry.angle (ξ t).val (ξ u).val)))
    (D : ball p R → Type*) [∀ x, MetricSpace (D x)]
    (direction : ∀ x y : ball p R, x.val ≠ y.val → D x)
    (hangular : ∀ x : ball p R, dist x.val q < η →
      AngularObstruction (D x) m (8 * (n : ℝ))⁻¹)
    (hhinges : ∀ x a y : ball p R, ∀ ha : x.val ≠ a.val, ∀ hy : x.val ≠ y.val,
      ∃ H : MinimizingHinge a.val y.val,
        H.center = x.val ∧ H.germAngle 1 = dist (direction x y hy) (direction x a ha) ∧
          dist a.val y.val ≤ H.modelSide 1) :
    ∃ (d : Fin (m + 1) → T) (s ρ : ℝ), 0 < s ∧ s < R / 8 ∧
      (∀ i, s ≤ r (d i)) ∧ (∀ i, dist q (γ (d i) s) = s) ∧
      ∃ hρ : 0 < ρ, ρ < s / 8 ∧ ρ < η ∧
      (∀ i, γ (d i) s ∈ ball p R) ∧ ball q ρ ⊆ ball p R ∧
      1 ≤ strutChartDistortion n ∧
      ∃ (E : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (F : ball q ρ → EuclideanSpace ℝ (Fin n)),
        (∀ x, F x = E (distanceCoordinates 2 (fun j : Fin m => γ (d j.succ) s) x.val -
          distanceCoordinates 2 (fun j : Fin m => γ (d j.succ) s) q)) ∧
        F ⟨q, mem_ball_self hρ⟩ = 0 ∧
        (∀ x y, (strutChartDistortion n)⁻¹ * dist x y ≤ dist (F x) (F y) ∧
          dist (F x) (F y) ≤ strutChartDistortion n * dist x y) ∧
        ∃ e : ball q ρ ≃ₜ range F, ∀ x, (e x : EuclideanSpace ℝ (Fin n)) = F x := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast lt_of_lt_of_le hm hmn
  let θ : ℝ := (8 * (n : ℝ))⁻¹
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθle : θ ≤ 1 / 8 := by
    dsimp [θ]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hθhalf : θ < Real.pi / 2 := by
    have hp := Real.sin_le (show 0 ≤ Real.pi / 2 by positivity)
    rw [Real.sin_pi_div_two] at hp
    linarith
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  obtain ⟨d, s, hs, hsR, hsr, hsa, _hdirangle, hcomp⟩ :=
    exists_common_shortening_strut_of_dense_directions hm hmn q ξ γ r hr hradial hdense hangle
      (show 0 < R / 8 by positivity)
  let a : Fin (m + 1) → X := fun i => γ (d i) s
  have hscale : 0 < shortHingeScale (s / 2) θ :=
    shortHingeScale_pos (by positivity) hθ hθhalf
  obtain ⟨ρ, hρ, hρs, hρcap, hdist, hstrut⟩ := exists_ball_strut_margin hs hθ
    (lt_min hη (half_pos hscale)) a hsa hcomp
  have hρη : ρ < η := hρcap.trans_le (min_le_left _ _)
  have hρscale : 2 * ρ ≤ shortHingeScale (s / 2) θ := by
    have hh := hρcap.trans_le (min_le_right _ _)
    linarith
  have haR (i : Fin (m + 1)) : a i ∈ ball p R := by
    have ht := dist_triangle (a i) q p
    rw [dist_comm (a i) q, hsa] at ht
    change dist (a i) p < R
    linarith
  have hsubset : ball q ρ ⊆ ball p R := by
    intro x hx
    have ht := dist_triangle x q p
    have hx' : dist x q < ρ := hx
    change dist x p < R
    linarith
  let lift : ball q ρ → ball p R := fun x => ⟨x.val, hsubset x.property⟩
  let aa (i : Fin (m + 1)) : ball p R := ⟨a i, haR i⟩
  have hne (x : ball q ρ) (i : Fin (m + 1)) : x.val ≠ a i :=
    dist_pos.mp ((half_pos hs).trans (hdist x.val x.property i))
  let ζ (x : ball q ρ) (i : Fin (m + 1)) : D (lift x) := direction (lift x) (aa i) (hne x i)
  have hsep (x : ball q ρ) (i j : Fin (m + 1)) (hij : i ≠ j) :
      Real.pi / 2 + θ < dist (ζ x i) (ζ x j) := by
    obtain ⟨H, hc, hHangle, hHcomp⟩ := hhinges (lift x) (aa j) (aa i) (hne x j) (hne x i)
    have hbound := (H.comparisonAngle_le_iff_dist_le_modelSide (by norm_num : (0 : ℝ) ≤ 1)
      (by rw [hc]; exact dist_pos.mpr (hne x j))
      (by rw [hc]; exact dist_pos.mpr (hne x i))).mpr hHcomp
    rw [hc, hHangle] at hbound
    have hstrict := hstrut x.val x.property j i hij.symm
    change Real.pi / 2 + θ < dist (direction (lift x) (aa i) (hne x i))
      (direction (lift x) (aa j) (hne x j))
    linarith
  have hH (x y : ball q ρ) (hxy : x ≠ y) :
      ∃ ξ' : D (lift x), ∀ j, ∃ H : MinimizingHinge (a j) y.val,
        H.center = x.val ∧ H.germAngle 1 = dist ξ' (ζ x j) ∧ dist (a j) y.val ≤ H.modelSide 1 := by
    have hxy' : x.val ≠ y.val := fun hh => hxy (Subtype.ext hh)
    exact ⟨direction (lift x) (lift y) hxy', fun j => hhinges (lift x) (aa j) (lift y) (hne x j) hxy'⟩
  obtain ⟨hzero, hlo, hLip, _he⟩ := exists_centered_distance_embedding_of_angular_obstruction
    hρ (half_pos hs) hθ hθhalf a (fun x => D (lift x)) ζ
    (fun x i => (hdist x.val x.property i).le) hρscale hsep
    (fun x => hangular (lift x) ((show dist x.val q < ρ from x.property).trans hρη)) hH
  let G : ball q ρ → EuclideanSpace ℝ (Fin m) := fun x =>
    distanceCoordinates 2 (fun j : Fin m => a j.succ) x.val -
      distanceCoordinates 2 (fun j : Fin m => a j.succ) q
  let E := euclideanZeroPadding hmn
  let F : ball q ρ → EuclideanSpace ℝ (Fin n) := fun x => E (G x)
  have hL : 1 ≤ strutChartDistortion n := by
    have hh : 1 ≤ 2 / Real.sin θ := (le_div_iff₀ hsin).mpr (by linarith [Real.sin_le_one θ])
    exact hh.trans (le_max_right _ _)
  have hLipF : LipschitzWith (NNReal.sqrt m) F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (E (G x)) (E (G y)) ≤ _
    rw [E.isometry.dist_eq]
    exact hLip.dist_le_mul x y
  have hloF (x y : ball q ρ) : (Real.sin θ / 2) * dist x y ≤ dist (F x) (F y) := by
    change (Real.sin θ / 2) * dist x y ≤ dist (E (G x)) (E (G y))
    rw [E.isometry.dist_eq]
    exact hlo x y
  have hLinv : (strutChartDistortion n)⁻¹ ≤ Real.sin θ / 2 := by
    have hpositive : 0 < strutChartDistortion n := lt_of_lt_of_le zero_lt_one hL
    have hh : 2 / Real.sin θ ≤ strutChartDistortion n := le_max_right _ _
    apply (mul_le_mul_iff_of_pos_left hpositive).mp
    rw [mul_inv_cancel₀ hpositive.ne']
    have ht := (div_le_iff₀ hsin).mp hh
    nlinarith
  have hsqrt : (NNReal.sqrt m : ℝ) ≤ strutChartDistortion n := by
    rw [Real.coe_sqrt, NNReal.coe_natCast]
    exact (Real.sqrt_le_sqrt (by exact_mod_cast hmn)).trans (le_max_left _ _)
  obtain ⟨e, he, _, _⟩ := exists_homeomorph_range_of_lipschitz_lower_bound
    (ε := ⟨Real.sin θ / 2, by positivity⟩) hLipF
      (show (0 : ℝ) < Real.sin θ / 2 by positivity) hloF
  refine ⟨d, s, ρ, hs, hsR, hsr, hsa, hρ, hρs, hρη, haR, hsubset, hL, E, F,
    (fun _ => rfl), ?_, ?_, e, he⟩
  · change E (G ⟨q, mem_ball_self hρ⟩) = 0
    rw [show G ⟨q, mem_ball_self hρ⟩ = 0 from hzero, map_zero]
  · intro x y
    exact ⟨(mul_le_mul_of_nonneg_right hLinv dist_nonneg).trans (hloF x y),
      (hLipF.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hsqrt dist_nonneg)⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open Set _root_.Metric Filter
open scoped _root_.Topology NNReal

theorem exists_uniform_strut_chart_of_intrinsic_8_buffer
    {X : Type*} {T : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {p q : X} {R η : ℝ} (hR : 0 < R) (hq : dist q p < R / 2) (hη : 0 < η)
    [LocallyCompactSpace (ball p (8 * R))]
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω)
    (ξ : T → {v : EuclideanSpace ℝ (Fin m) // ‖v‖ = 1})
    (γ : T → ℝ → X) (r : T → ℝ)
    (hr : ∀ t, 0 < r t)
    (hradial : ∀ t, ∀ s ∈ Ioc (0 : ℝ) (r t), dist q (γ t s) = s)
    (hdense : ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ t, InnerProductGeometry.angle v (ξ t).val < ε)
    (hangle : ∀ t u, Tendsto
      (fun s : ℝ => comparisonAngleNegCurvature 1 s s (dist (γ t s) (γ u s)))
      (𝓝[>] (0 : ℝ)) (𝓝 (InnerProductGeometry.angle (ξ t).val (ξ u).val)))
    (D : ball p R → Type*) [∀ x, MetricSpace (D x)]
    (direction : ∀ x y : ball p R, x.val ≠ y.val → D x)
    (hangular : ∀ x : ball p R, dist x.val q < η →
      AngularObstruction (D x) m (8 * (n : ℝ))⁻¹)
    (hhinges : ∀ x a y : ball p R, ∀ ha : x.val ≠ a.val, ∀ hy : x.val ≠ y.val,
      ∃ H : MinimizingHinge a.val y.val,
        H.center = x.val ∧ H.germAngle 1 = dist (direction x y hy) (direction x a ha)) :
    ∃ (d : Fin (m + 1) → T) (s ρ : ℝ), 0 < s ∧ s < R / 8 ∧
      (∀ i, s ≤ r (d i)) ∧ (∀ i, dist q (γ (d i) s) = s) ∧
      ∃ hρ : 0 < ρ, ρ < s / 8 ∧ ρ < η ∧
      (∀ i, γ (d i) s ∈ ball p R) ∧ ball q ρ ⊆ ball p R ∧
      1 ≤ strutChartDistortion n ∧
      ∃ (E : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (F : ball q ρ → EuclideanSpace ℝ (Fin n)),
        (∀ x, F x = E (distanceCoordinates 2 (fun j : Fin m => γ (d j.succ) s) x.val -
          distanceCoordinates 2 (fun j : Fin m => γ (d j.succ) s) q)) ∧
        F ⟨q, mem_ball_self hρ⟩ = 0 ∧
        (∀ x y, (strutChartDistortion n)⁻¹ * dist x y ≤ dist (F x) (F y) ∧
          dist (F x) (F y) ≤ strutChartDistortion n * dist x y) ∧
        ∃ e : ball q ρ ≃ₜ range F, ∀ x, (e x : EuclideanSpace ℝ (Fin n)) = F x := by
  let δ := min (R / 2) (R / 2 - dist q p)
  have hδ : 0 < δ := lt_min (half_pos hR) (sub_pos.mpr hq)
  have hδR : δ ≤ R / 2 := min_le_left _ _
  have hδgap : δ ≤ R / 2 - dist q p := min_le_right _ _
  have hhalf (x : ball q δ) : x.val ∈ ball p (R / 2) := by
    have ht := dist_triangle x.val q p
    have hx : dist x.val q < δ := x.property
    change dist x.val p < R / 2
    linarith
  have hsub : ball q δ ⊆ ball p R := by
    intro x hx
    have hh : dist x p < R / 2 := hhalf ⟨x, hx⟩
    change dist x p < R
    linarith
  let lift : ball q δ → ball p R := fun x => ⟨x.val, hsub x.property⟩
  let D' := fun (x : ball q δ) => D (lift x)
  let direction' : ∀ x y : ball q δ, x.val ≠ y.val → D' x :=
    fun x y hxy => direction (lift x) (lift y) hxy
  have hang' (x : ball q δ) (hx : dist x.val q < η) :
      AngularObstruction (D' x) m (8 * (n : ℝ))⁻¹ := hangular (lift x) hx
  have hhinges' (x a y : ball q δ) (ha : x.val ≠ a.val) (hy : x.val ≠ y.val) :
      ∃ H : MinimizingHinge a.val y.val,
        H.center = x.val ∧ H.germAngle 1 = dist (direction' x y hy) (direction' x a ha) ∧
          dist a.val y.val ≤ H.modelSide 1 := by
    obtain ⟨H, hc, hangleH⟩ := hhinges (lift x) (lift a) (lift y) ha hy
    refine ⟨H, hc, hangleH, ?_⟩
    exact H.modelSide_ge_dist_of_intrinsic_8_buffer hcurves p (by norm_num) hR hlocal
      (by rw [hc]; exact hhalf x)
      (mem_closedBall.mpr (le_of_lt (show dist a.val p < R from (lift a).property)))
      (mem_closedBall.mpr (le_of_lt (show dist y.val p < R from (lift y).property)))
  obtain ⟨d, s, ρ, hs, hsδ, hsr, hrad, hρ, hρs, hρη, haδ, hsubδ, hL, E, F,
      hF, hzero, hbounds, he⟩ := exists_uniform_strut_chart_of_dense_directions
    hm hmn hδ (by simpa only [dist_self] using half_pos hδ) hη
    ξ γ r hr hradial hdense hangle D' direction' hang' hhinges'
  refine ⟨d, s, ρ, hs, ?_, hsr, hrad, hρ, hρs, hρη,
    (fun i => hsub (haδ i)), hsubδ.trans hsub, hL, E, F, hF, hzero, hbounds, he⟩
  linarith

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

@[expose] public section

set_option autoImplicit false

open Set Metric Filter Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_uniform_strut_chart_of_euclidean_tangent
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {p q : X} {R η : ℝ} (hR : 0 < R) (hq : dist q p < R / 2) (hη : 0 < η)
    [LocallyCompactSpace (ball p (8 * R))]
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω)
    : letI : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
        (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
        (by change dist q p < 8 * R; linarith)
      ∀ (e : TangentCone q ≃ᵢ EuclideanSpace ℝ (Fin m)), e EuclideanCone.tip = 0 →
      (∀ x : ball p R, dist x.val q < η →
        letI : HasAnglesAt x.val := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
          (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
          (by have hx : dist x.val p < R := x.property; change dist x.val p < 8 * R; linarith)
        AngularObstruction (SpaceOfDirections x.val) m (8 * (n : ℝ))⁻¹) →
    ∃ (d : Fin (m + 1) → GeodesicRepresentative q) (s ρ : ℝ), 0 < s ∧ s < R / 8 ∧
      (∀ i, s ≤ (d i).length) ∧ (∀ i, dist q ((d i).path s) = s) ∧
      ∃ hρ : 0 < ρ, ρ < s / 8 ∧ ρ < η ∧
      (∀ i, (d i).path s ∈ ball p R) ∧ ball q ρ ⊆ ball p R ∧
      1 ≤ strutChartDistortion n ∧
      ∃ (E : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (F : ball q ρ → EuclideanSpace ℝ (Fin n)),
        (∀ x, F x = E (distanceCoordinates 2 (fun j : Fin m => (d j.succ).path s) x.val -
          distanceCoordinates 2 (fun j : Fin m => (d j.succ).path s) q)) ∧
        F ⟨q, mem_ball_self hρ⟩ = 0 ∧
        (∀ x y, (strutChartDistortion n)⁻¹ * dist x y ≤ dist (F x) (F y) ∧
          dist (F x) (F y) ≤ strutChartDistortion n * dist x y) ∧
        ∃ e : ball q ρ ≃ₜ range F, ∀ x, (e x : EuclideanSpace ℝ (Fin n)) = F x := by
  have hA (x : ball p R) : HasAnglesAt x.val :=
    hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
      (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
      (by have hx : dist x.val p < R := x.property; change dist x.val p < 8 * R; linarith)
  let : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
    (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
    (by change dist q p < 8 * R; linarith)
  intro e he hangular
  let : ∀ x : ball p R, HasAnglesAt x.val := hA
  obtain ⟨σ, _, hσ⟩ := exists_consistent_geodesic_representatives_of_locally_compact_ball hcurves p hR
  let D := fun x : ball p R => SpaceOfDirections x.val
  let direction : ∀ x y : ball p R, x.val ≠ y.val → D x :=
    fun x y hxy => (σ x y hxy).direction
  have hhinges (x a y : ball p R) (ha : x.val ≠ a.val) (hy : x.val ≠ y.val) :
      ∃ H : MinimizingHinge a.val y.val,
        H.center = x.val ∧ H.germAngle 1 = dist (direction x y hy) (direction x a ha) := by
    obtain ⟨H, hc, _, _, hang⟩ := hσ x a y ha hy (hA x)
    exact ⟨H, hc, hang 1 (by norm_num)⟩
  have hangle (σ τ : GeodesicRepresentative q) :
      Tendsto (fun s : ℝ => comparisonAngleNegCurvature 1 s s
        (dist (σ.path s) (τ.path s))) (𝓝[>] (0 : ℝ))
        (𝓝 (InnerProductGeometry.angle (TangentCone.unitVector e he σ.direction).val
          (TangentCone.unitVector e he τ.direction).val)) := by
    have hdiff := tendsto_comparisonAngleNegCurvature_sub_curvature_zero_of_radial
      (κ := 1) (by norm_num) σ.length_pos τ.length_pos q σ.path τ.path
      (fun _ ht => σ.dist_base_path ⟨ht.1.le, ht.2⟩)
      (fun _ ht => τ.dist_base_path ⟨ht.1.le, ht.2⟩)
    have hcurv : Tendsto (fun z : ℝ × ℝ => comparisonAngleNegCurvature 1 z.1 z.2
        (dist (σ.path z.1) (τ.path z.2)))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (σ.angle τ)) := by
      simpa only [sub_add_cancel, zero_add] using hdiff.add (HasAnglesAt.tendsto_angle σ τ)
    have heq := (TangentCone.angle_unitVector e he σ.direction τ.direction).trans
      (σ.dist_direction τ)
    rw [heq]
    have hdiag : Tendsto (fun t : ℝ => (t, t)) (𝓝[>] (0 : ℝ))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := tendsto_id.prodMk tendsto_id
    simpa only [Function.comp_def] using hcurv.comp hdiag
  exact exists_uniform_strut_chart_of_intrinsic_8_buffer
    (T := GeodesicRepresentative q) hcurves hm hmn hR hq hη hlocal
    (fun σ => TangentCone.unitVector e he σ.direction)
    (fun σ => σ.path) (fun σ => σ.length) (fun σ => σ.length_pos)
    (fun σ _ ht => σ.dist_base_path ⟨ht.1.le, ht.2⟩)
    (fun v hv ε hε => TangentCone.exists_representative_angle_lt e he v hv hε) hangle
    D direction hangular hhinges

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

@[expose] public section

set_option autoImplicit false

open Set Metric Real
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_dense_uniform_strut_charts_of_intrinsic_eight_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nontrivial X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (p : X) {R : ℝ} (hR : 0 < R) {n : ℕ}
    (hdim : dimH (ball p (8 * R)) ≤ n)
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ dimH (closedBall p R) = m ∧
      (∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ ball p (R / 2) → dimH V = m) ∧
      (∀ (q : X) (hq : q ∈ ball p (R / 2)),
        letI : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
          (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
          (by change dist q p < 8 * R; have hh : dist q p < R / 2 := hq; linarith)
        dimH (univ : Set (TangentCone q)) = m) ∧
      ∃ S : Set (ball p (R / 2)), IsGδ S ∧ Dense S ∧
        ∀ q ∈ S,
          letI : HasAnglesAt q.val := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
            (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
            (by change dist q.val p < 8 * R; have hh : dist q.val p < R / 2 := q.property; linarith)
          ∃ e : TangentCone q.val ≃ᵢ EuclideanSpace ℝ (Fin m),
            e EuclideanCone.tip = 0 ∧ ∀ η : ℝ, 0 < η →
              ∃ (d : Fin (m + 1) → GeodesicRepresentative q.val) (s ρ : ℝ), 0 < s ∧ s < R / 8 ∧
                (∀ i, s ≤ (d i).length) ∧ (∀ i, dist q.val ((d i).path s) = s) ∧
                ∃ hρ : 0 < ρ, ρ < s / 8 ∧ ρ < η ∧
                (∀ i, (d i).path s ∈ ball p R) ∧ ball q.val ρ ⊆ ball p (R / 2) ∧
                1 ≤ strutChartDistortion n ∧
                ∃ (E : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
                  (F : ball q.val ρ → EuclideanSpace ℝ (Fin n)),
                  (∀ x, F x = E (distanceCoordinates 2 (fun j : Fin m => (d j.succ).path s) x.val -
                    distanceCoordinates 2 (fun j : Fin m => (d j.succ).path s) q.val)) ∧
                  F ⟨q.val, mem_ball_self hρ⟩ = 0 ∧
                  (∀ x y, (strutChartDistortion n)⁻¹ * dist x y ≤ dist (F x) (F y) ∧
                    dist (F x) (F y) ≤ strutChartDistortion n * dist x y) ∧
                  ∃ e : ball q.val ρ ≃ₜ range F, ∀ x, (e x : EuclideanSpace ℝ (Fin n)) = F x := by
  obtain ⟨m, hmn, hclosed, hopen, htangent, S, hGS, hDS, hregular⟩ :=
    exists_dense_euclidean_tangents_of_intrinsic_eight_comparison_and_dimH
      hcurves p hR hdim hlocal
  have hm : 0 < m := by
    obtain ⟨x, hx⟩ := exists_ne p
    obtain ⟨c, hc, hc0, hc1, _⟩ := hcurves p x 1 zero_lt_one
    have hlow := one_le_dimH_ball_of_continuous_curve (by positivity : 0 < R / 2)
      c hc hc0 (by simpa only [hc1] using hx)
    have hhalf := hopen (ball p (R / 2)) isOpen_ball
      ⟨p, mem_ball_self (by positivity)⟩ Subset.rfl
    rw [hhalf] at hlow
    have hmone : 1 ≤ m := by exact_mod_cast hlow
    omega
  obtain ⟨k, _, hkclosed, _, _, hangular⟩ :=
    exists_local_integer_dimH_and_angularObstruction_of_intrinsic_eight_comparison_and_dimH
      hcurves p hR hdim hlocal
  have hkm : k = m := by
    exact_mod_cast hkclosed.symm.trans hclosed
  subst k
  let : LocallyCompactSpace (ball p (8 * R)) :=
    locallyCompactSpace_ball_of_intrinsic_local_comparison_and_dimH hcurves p
      (by positivity : 0 < 8 * R) hdim hlocal
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 ≤ (8 * (n : ℝ))⁻¹ := by positivity
  have hθpi : (8 * (n : ℝ))⁻¹ ≤ Real.pi / 2 := by
    have hle : (8 * (n : ℝ))⁻¹ ≤ 1 := by
      apply (inv_le_one₀ (by positivity : 0 < 8 * (n : ℝ))).mpr
      linarith
    have hpi : 1 < Real.pi / 2 := by
      simpa only [Real.sin_pi_div_two] using Real.sin_lt Real.pi_div_two_pos
    exact hle.trans hpi.le
  refine ⟨m, hm, hmn, hclosed, hopen, htangent, S, hGS, hDS, ?_⟩
  intro q hqS
  let : HasAnglesAt q.val := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
    (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
    (by change dist q.val p < 8 * R
        have hh : dist q.val p < R / 2 := q.property
        linarith)
  obtain ⟨e, he⟩ := hregular q hqS
  refine ⟨e, he, ?_⟩
  intro η hη
  have hqp : dist q.val p < R / 2 := q.property
  let η' : ℝ := min η ((R / 2 - dist q.val p) / 2)
  have hη' : 0 < η' := lt_min hη (by linarith)
  have hball (x : X) (hx : dist x q.val < η') : x ∈ ball p (R / 2) := by
    have hbound : η' ≤ (R / 2 - dist q.val p) / 2 := min_le_right _ _
    have htri := dist_triangle x q.val p
    change dist x p < R / 2
    linarith
  obtain ⟨d, s, ρ, hs, hsR, hlength, hrad, hρ, hρs, hρη, hanchors, _, hL,
      E, F, hF, hFq, hdist, hhomeo⟩ :=
    exists_uniform_strut_chart_of_euclidean_tangent hcurves hm hmn hR hqp hη' hlocal
      e he (fun x hx => hangular x.val (hball x.val hx) _ hθ hθpi)
  exact ⟨d, s, ρ, hs, hsR, hlength, hrad, hρ, hρs,
    hρη.trans_le (min_le_left _ _), hanchors,
    (fun x hx => hball x (lt_trans hx hρη)), hL, E, F, hF, hFq, hdist, hhomeo⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
