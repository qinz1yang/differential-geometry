module

public import DifferentialGeometry.Geometry.Metric.TangentNorm
public import DifferentialGeometry.Geometry.Comparison.VectorAdaptedStability
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Basic

public section

set_option autoImplicit false

noncomputable section
open Set Bundle Manifold
open _root_.Metric
open scoped Manifold ContDiff Topology NNReal RealInnerProductSpace
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison
open ContinuousLinearMap

namespace DifferentialGeometry.Geometry.Metric

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem rank_two_adapted_of_scaled_perturbation (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {x : M} {χ J P : M → EuclideanSpace ℝ (Fin 2)} {γ q : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1 / 100) (hq : 0 < q)
    (hχ : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ χ (ball x (300 * q)))
    (hJ : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ J (ball x (300 * q)))
    (hχx : χ x = 0)
    (hχL : ∀ y ∈ ball x (100 * q), ∀ z ∈ ball x (100 * q),
      ‖χ y - χ z‖ ≤ (1 + γ / 4) * (dist y z / q))
    (hχI : ∀ y ∈ ball x (100 * q),
      infDist (χ y) (ball (0 : EuclideanSpace ℝ (Fin 2)) 100) < 25 * γ)
    (hχI' : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 100,
      ∃ y ∈ ball x (100 * q), ‖χ y - v‖ < 25 * γ)
    (hχtest : ∀ y ∈ ball x (100 * q), ∀ z ∈ ball x (400 * q / γ), q < dist y z →
      ∀ W : TangentSpace I y, g.inner y W W = 1 →
      intrinsicGeodesic g hEnorm y W (dist y z) = z →
      ‖q • mvfderiv I χ y W - (dist y z / q)⁻¹ • (P z - P y)‖ < γ / 4)
    (hgram : ∀ y ∈ ball x (300 * q),
      let L := q • mvfderiv I χ y
      ‖L.comp L.adjoint - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ < γ / 4)
    (hDJ : ∀ y ∈ ball x (300 * q), ∀ w : TangentSpace I y,
      ‖q • mvfderiv I J y w - q • mvfderiv I χ y w‖ ≤ γ / 100 * Real.sqrt (g.inner y w w)) :
    (∀ y ∈ ball x (100 * q), Function.Surjective (mvfderiv I J y)) ∧
      (∀ y ∈ ball x (100 * q), ∀ z ∈ ball x (100 * q),
        ‖J y - J z‖ ≤ (1 + γ) * (dist y z / q)) ∧
      (∀ y ∈ ball x (100 * q), infDist (J y) (ball (J x) 100) < 100 * γ) ∧
      (∀ v ∈ ball (J x) 100, ∃ y ∈ ball x (100 * q), ‖J y - v‖ < 100 * γ) ∧
      (∀ y ∈ ball x (100 * q), ∀ z ∈ ball x (100 * q / γ), q < dist y z →
        ∀ W : TangentSpace I y, g.inner y W W = 1 →
        intrinsicGeodesic g hEnorm y W (dist y z) = z →
        ‖q • mvfderiv I J y W - (dist y z / q)⁻¹ • (P z - P y)‖ < γ) := by
  have hqinv : 0 < q⁻¹ := inv_pos.mpr hq
  have hder (y : M) (hy : y ∈ ball x (300 * q)) :
      ‖mvfderiv I J y - mvfderiv I χ y‖ ≤ γ / (100 * q) := by
    refine opNorm_le_bound _ (by positivity) fun w => ?_
    have h := hDJ y hy w
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hq,
      ← norm_tangent_eq_sqrt_gInner hEnorm] at h
    rw [sub_apply]
    have h' : ‖mvfderiv I J y w - mvfderiv I χ y w‖ ≤ γ / 100 * ‖w‖ / q := by
      rw [le_div_iff₀ hq, mul_comm]; exact h
    calc ‖mvfderiv I J y w - mvfderiv I χ y w‖ ≤ γ / 100 * ‖w‖ / q := h'
      _ = γ / (100 * q) * ‖w‖ := by field_simp
  have hd (y : M) (hy : y ∈ ball x (300 * q)) :
      MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun z => J z - χ z) y :=
    ((hJ.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)).sub
      ((hχ.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp))
  have hc (y : M) (hy : y ∈ ball x (300 * q)) :
      mvfderiv I (fun z => J z - χ z) y = mvfderiv I J y - mvfderiv I χ y :=
    _root_.mvfderiv_sub
      ((hJ.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp))
      ((hχ.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp))
  have hscalar (a : EuclideanSpace ℝ (Fin 2)) (y : M) (hy : y ∈ ball x (300 * q))
      (w : TangentSpace I y) :
      mvfderiv I (fun z => inner ℝ a (J z - χ z)) y w =
        inner ℝ a ((mvfderiv I J y - mvfderiv I χ y) w) := by
    let L := innerSL ℝ a
    have hh := _root_.mvfderiv_comp_apply y L.differentiableAt.mdifferentiableAt (hd y hy) w
    have heq : L ∘ (fun z => J z - χ z) = (fun z => inner ℝ a (J z - χ z)) := by
      funext z
      exact innerSL_apply_apply ℝ a (J z - χ z)
    rw [heq, mvfderiv_eq_fderiv, L.fderiv] at hh
    have hh' : mvfderiv I (fun z => inner ℝ a (J z - χ z)) y w =
        inner ℝ a (mvfderiv I (fun z => J z - χ z) y w) := by
      simpa only [mvfderiv, comp_apply, L, innerSL_apply_apply] using hh
    rw [hc y hy] at hh'
    exact hh'
  have h3 : 3 * (100 * q) = 300 * q := by ring
  have hD : ∀ a : EuclideanSpace ℝ (Fin 2), ‖a‖ = 1 → ∀ y ∈ ball x (3 * (100 * q)),
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => inner ℝ a (J z - χ z)) y := by
    intro a _ha y hy
    rw [h3] at hy
    exact (innerSL ℝ a).differentiableAt.mdifferentiableAt.comp y (hd y hy)
  have hgrad : ∀ a : EuclideanSpace ℝ (Fin 2), ‖a‖ = 1 → ∀ y ∈ ball x (3 * (100 * q)),
      Real.sqrt (g.inner y (gradFun g (fun z => inner ℝ a (J z - χ z)) y)
        (gradFun g (fun z => inner ℝ a (J z - χ z)) y)) ≤ γ / (100 * q) := by
    intro a ha y hy
    rw [h3] at hy
    let V := gradFun g (fun z => inner ℝ a (J z - χ z)) y
    have hh := abs_real_inner_le_norm a ((mvfderiv I J y - mvfderiv I χ y) V)
    rw [ha, one_mul, ← hscalar a y hy, ← inner_gradientFun] at hh
    change |g.inner y V V| ≤ ‖(mvfderiv I J y - mvfderiv I χ y) V‖ at hh
    rw [← hEnorm.inner_eq, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hh
    have hb : ‖(mvfderiv I J y - mvfderiv I χ y) V‖ ≤ γ / (100 * q) * ‖V‖ :=
      (le_opNorm _ V).trans (mul_le_mul_of_nonneg_right (hder y hy) (norm_nonneg V))
    have hn := norm_nonneg V
    have hpos : 0 < γ / (100 * q) := by positivity
    have hg : ‖V‖ ≤ γ / (100 * q) := by nlinarith
    simpa only [← norm_tangent_eq_sqrt_gInner hEnorm] using hg
  have hdiff (y : M) (hy : y ∈ ball x (100 * q)) (z : M) (hz : z ∈ ball x (100 * q)) :
      ‖(J y - χ y) - (J z - χ z)‖ ≤ γ / 100 * (dist y z / q) := by
    have h := norm_sub_le_of_gradFun_inner_le_on_ball g hEnorm (D := fun w => J w - χ w)
      (R := 100 * q) hD hgrad hy hz
    calc ‖(J y - χ y) - (J z - χ z)‖ ≤ γ / (100 * q) * dist y z := h
      _ = γ / 100 * (dist y z / q) := by field_simp
  have hx100 : x ∈ ball x (100 * q) := mem_ball_self (by positivity)
  have hsmall (y : M) (hy : y ∈ ball x (100 * q)) : ‖J y - (J x + χ y)‖ < γ := by
    have h := hdiff y hy x hx100
    rw [hχx, sub_zero] at h
    have hyx : dist y x < 100 * q := hy
    have e : J y - (J x + χ y) = (J y - χ y) - J x := by abel
    rw [e]
    calc ‖(J y - χ y) - J x‖ ≤ γ / 100 * (dist y x / q) := h
      _ < γ / 100 * (100 * q / q) := by
          apply mul_lt_mul_of_pos_left _ (by positivity)
          exact div_lt_div_of_pos_right hyx hq
      _ = γ := by field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hy300 : y ∈ ball x (300 * q) := _root_.Metric.ball_subset_ball (by linarith) hy
    have hB : ‖q • mvfderiv I J y - q • mvfderiv I χ y‖ < ((γ + 1 / 100) / 2) / 100 := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hq]
      have h := mul_le_mul_of_nonneg_left (hder y hy300) hq.le
      have he : q * (γ / (100 * q)) = γ / 100 := by field_simp
      rw [he] at h
      linarith
    have hs := surjective_of_gram_perturbation (γ := (γ + 1 / 100) / 2) (by linarith)
      ((hgram y hy300).trans (by linarith)) hB
    intro v
    obtain ⟨w, hw⟩ := hs (q • v)
    refine ⟨w, ?_⟩
    have he' : q • mvfderiv I J y w = q • v := by rw [← smul_apply]; exact hw
    have he'' := congrArg (fun z => q⁻¹ • z) he'
    simpa only [smul_smul, inv_mul_cancel₀ hq.ne', one_smul] using he''
  · intro y hy z hz
    have e : J y - J z = (χ y - χ z) + ((J y - χ y) - (J z - χ z)) := by abel
    rw [e]
    have hdz : 0 ≤ dist y z / q := by positivity
    calc ‖(χ y - χ z) + ((J y - χ y) - (J z - χ z))‖
        ≤ ‖χ y - χ z‖ + ‖(J y - χ y) - (J z - χ z)‖ := norm_add_le _ _
      _ ≤ (1 + γ / 4) * (dist y z / q) + γ / 100 * (dist y z / q) :=
          add_le_add (hχL y hy z hz) (hdiff y hy z hz)
      _ ≤ (1 + γ) * (dist y z / q) := by nlinarith
  · intro y hy
    have h1 : infDist (J x + χ y) (ball (J x) 100) =
        infDist (χ y) (ball (0 : EuclideanSpace ℝ (Fin 2)) 100) := by
      have hb : ball (J x) 100 =
          IsometryEquiv.addLeft (J x) '' ball (0 : EuclideanSpace ℝ (Fin 2)) 100 := by
        rw [IsometryEquiv.image_ball, IsometryEquiv.addLeft_apply, add_zero]
      rw [hb]
      exact infDist_image (IsometryEquiv.addLeft (J x)).isometry
    have h2 := infDist_le_infDist_add_dist (x := J y) (y := J x + χ y) (s := ball (J x) 100)
    rw [h1, dist_eq_norm] at h2
    linarith [hχI y hy, hsmall y hy]
  · intro v hv
    have hv' : v - J x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 100 := by
      rw [mem_ball, dist_zero_right, ← dist_eq_norm]
      exact hv
    obtain ⟨y, hy, hyv⟩ := hχI' _ hv'
    refine ⟨y, hy, ?_⟩
    have e : J y - v = (J y - (J x + χ y)) + (χ y - (v - J x)) := by abel
    rw [e]
    calc ‖(J y - (J x + χ y)) + (χ y - (v - J x))‖
        ≤ ‖J y - (J x + χ y)‖ + ‖χ y - (v - J x)‖ := norm_add_le _ _
      _ < γ + 25 * γ := add_lt_add (hsmall y hy) hyv
      _ ≤ 100 * γ := by linarith
  · intro y hy z hz hyz W hW hWz
    have hz' : z ∈ ball x (400 * q / γ) :=
      _root_.Metric.ball_subset_ball (div_le_div_of_nonneg_right (by nlinarith) hγ.le) hz
    have hy300 : y ∈ ball x (300 * q) := _root_.Metric.ball_subset_ball (by linarith) hy
    have hdw := hDJ y hy300 W
    rw [hW, Real.sqrt_one, mul_one] at hdw
    have ht := hχtest y hy z hz' hyz W hW hWz
    have e : q • mvfderiv I J y W - (dist y z / q)⁻¹ • (P z - P y) =
        (q • mvfderiv I J y W - q • mvfderiv I χ y W) +
          (q • mvfderiv I χ y W - (dist y z / q)⁻¹ • (P z - P y)) := by abel
    rw [e]
    calc ‖(q • mvfderiv I J y W - q • mvfderiv I χ y W) +
          (q • mvfderiv I χ y W - (dist y z / q)⁻¹ • (P z - P y))‖
        ≤ ‖q • mvfderiv I J y W - q • mvfderiv I χ y W‖ +
          ‖q • mvfderiv I χ y W - (dist y z / q)⁻¹ • (P z - P y)‖ := norm_add_le _ _
      _ < γ / 100 + γ / 4 := by linarith
      _ < γ := by linarith

end DifferentialGeometry.Geometry.Metric
