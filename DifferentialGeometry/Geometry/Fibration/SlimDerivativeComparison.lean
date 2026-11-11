module

public import DifferentialGeometry.Geometry.Collapse.SlimChartAlignment
public import DifferentialGeometry.Geometry.Fibration.CircleGram
public import DifferentialGeometry.Geometry.Geodesic.Rescaling

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Kernel

theorem abs_apply_le_of_form_saturation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, 0 ≤ B v v)
    (f : V →L[ℝ] ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hf : ∀ z, |f z| ≤ (1 + ε) * Real.sqrt (B z z)) (w : V) (hw : B w w = 1)
    (hfw : 1 - ε ≤ f w) (u : V) (hu : B w u = 0) :
    |f u| ≤ 6 * Real.sqrt ε * Real.sqrt (B u u) := by
  set c := f u with hc
  set n2 := B u u with hn2
  have hn2pos : 0 ≤ n2 := hpos u
  have key : ∀ k : ℝ, 0 < k → (1 - ε + k * c ^ 2) ^ 2 ≤ (1 + ε) ^ 2 * (1 + k ^ 2 * c ^ 2 * n2) := by
    intro k hk
    have hB : B (w + (k * c) • u) (w + (k * c) • u) = 1 + k ^ 2 * c ^ 2 * n2 := by
      simp only [map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul]
      rw [hw, hu, hsymm u w, hu]
      ring
    have hfz : f (w + (k * c) • u) = f w + k * c ^ 2 := by
      rw [map_add, map_smul, smul_eq_mul, ← hc]
      ring
    have h1 := hf (w + (k * c) • u)
    rw [hB, hfz] at h1
    have h0 : 0 ≤ 1 - ε + k * c ^ 2 := by nlinarith [sq_nonneg c]
    have h2 : 1 - ε + k * c ^ 2 ≤ (1 + ε) * Real.sqrt (1 + k ^ 2 * c ^ 2 * n2) := by
      have := le_abs_self (f w + k * c ^ 2)
      linarith
    have hs := Real.sq_sqrt (show 0 ≤ 1 + k ^ 2 * c ^ 2 * n2 by positivity)
    calc (1 - ε + k * c ^ 2) ^ 2 ≤ ((1 + ε) * Real.sqrt (1 + k ^ 2 * c ^ 2 * n2)) ^ 2 :=
          pow_le_pow_left₀ h0 h2 2
      _ = (1 + ε) ^ 2 * (1 + k ^ 2 * c ^ 2 * n2) := by rw [mul_pow, hs]
  have hsq : c ^ 2 ≤ 36 * ε * n2 := by
    rcases hn2pos.eq_or_lt with h0 | hpos'
    · rw [← h0]
      by_contra hne
      have hc2 : 0 < c ^ 2 := by simpa using not_le.mp hne
      have hk : 0 < (2 * ε + 1) / c ^ 2 := by positivity
      have h := key _ hk
      rw [← h0, mul_zero, add_zero, mul_one] at h
      have hkc : (2 * ε + 1) / c ^ 2 * c ^ 2 = 2 * ε + 1 := div_mul_cancel₀ _ hc2.ne'
      rw [hkc] at h
      nlinarith
    · set k := (1 - ε) / ((1 + ε) ^ 2 * n2) with hk
      have hden : 0 < (1 + ε) ^ 2 * n2 := by positivity
      have hkpos : 0 < k := div_pos (by linarith) hden
      have h := key k hkpos
      have hkn : (1 + ε) ^ 2 * k * n2 = 1 - ε := by
        rw [hk]; field_simp
      have h3 : (1 - ε) * k * c ^ 2 ≤ 4 * ε := by
        have e1 : (1 + ε) ^ 2 * (1 + k ^ 2 * c ^ 2 * n2) =
            (1 + ε) ^ 2 + ((1 + ε) ^ 2 * k * n2) * (k * c ^ 2) := by ring
        rw [e1, hkn] at h
        nlinarith [sq_nonneg (k * c ^ 2)]
      have h4 : (1 - ε) * k = (1 - ε) ^ 2 / ((1 + ε) ^ 2 * n2) := by
        rw [hk]; ring
      rw [h4, div_mul_eq_mul_div, div_le_iff₀ hden] at h3
      have h5 : (1 + ε) ^ 2 ≤ 9 * (1 - ε) ^ 2 := by nlinarith
      have h6 : 0 < (1 - ε) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4 * ε * n2 by positivity)]
  have hr : Real.sqrt (c ^ 2) ≤ Real.sqrt (36 * ε * n2) := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs] at hr
  have he : Real.sqrt (36 * ε * n2) = 6 * Real.sqrt ε * Real.sqrt n2 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

theorem abs_sub_le_of_form_saturation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, 0 ≤ B v v)
    (f h : V →L[ℝ] ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hf : ∀ z, |f z| ≤ (1 + ε) * Real.sqrt (B z z))
    (hh : ∀ z, |h z| ≤ (1 + ε) * Real.sqrt (B z z)) (w : V) (hw : B w w = 1)
    (hfw : 1 - ε ≤ f w) (hhw : 1 - ε ≤ h w) (z : V) :
    |f z - h z| ≤ (2 * ε + 12 * Real.sqrt ε) * Real.sqrt (B z z) := by
  set t := B w z with ht
  set u := z - t • w with hu
  have hwu : B w u = 0 := by
    rw [hu, map_sub, map_smul, smul_eq_mul, hw, mul_one, ← ht, sub_self]
  have huu : B u u = B z z - t ^ 2 := by
    simp only [hu, map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul]
    rw [hw, hsymm z w, ← ht]
    ring
  have hz : z = t • w + u := by rw [hu]; abel
  have hfu := abs_apply_le_of_form_saturation B hsymm hpos f hε hε1 hf w hw hfw u hwu
  have hhu := abs_apply_le_of_form_saturation B hsymm hpos h hε hε1 hh w hw hhw u hwu
  have hfw1 : f w ≤ 1 + ε := by
    have := hf w; rw [hw, Real.sqrt_one, mul_one] at this; linarith [le_abs_self (f w)]
  have hhw1 : h w ≤ 1 + ε := by
    have := hh w; rw [hw, Real.sqrt_one, mul_one] at this; linarith [le_abs_self (h w)]
  have hdiff : |f w - h w| ≤ 2 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsplit : f z - h z = t * (f w - h w) + (f u - h u) := by
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hBz : 0 ≤ B z z := hpos z
  have ht2 : t ^ 2 ≤ B z z := by have := hpos u; linarith
  have hta : |t| ≤ Real.sqrt (B z z) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ht2
  have hua : Real.sqrt (B u u) ≤ Real.sqrt (B z z) :=
    Real.sqrt_le_sqrt (by rw [huu]; nlinarith [sq_nonneg t])
  have hsε := Real.sqrt_nonneg ε
  rw [hsplit]
  calc |t * (f w - h w) + (f u - h u)| ≤ |t| * |f w - h w| + (|f u| + |h u|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        exact add_le_add le_rfl (abs_sub _ _)
    _ ≤ Real.sqrt (B z z) * (2 * ε) +
          (6 * Real.sqrt ε * Real.sqrt (B z z) + 6 * Real.sqrt ε * Real.sqrt (B z z)) := by
        gcongr
        · exact hfu.trans (by gcongr)
        · exact hhu.trans (by gcongr)
    _ = (2 * ε + 12 * Real.sqrt ε) * Real.sqrt (B z z) := by ring

end Kernel

section Geodesic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X]

theorem exists_rescaled_minimizing (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) (x y : X) :
    ∃ v : TangentSpace 𝓘(ℝ, E3) x, g.inner x v v = dist x y ^ 2 ∧
      ∀ (R : ℝ) (hR : 0 < R),
        let hMc : CompleteSpace X := complete_of_compact
        letI := mX.rescale R⁻¹ (inv_pos.mpr hR)
        letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
        letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
          Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
        letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
          radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
        letI : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
          scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
        have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
        ∀ c t : ℝ, c * t = 1 → intrinsicGeodesic gR hnR x (c • v) t = y := by
  let D : ℝ := @dist X mX.toDist x y
  by_cases hxy : x = y
  · subst y
    refine ⟨0, by simp, ?_⟩
    intro R hR
    let hMc : CompleteSpace X := complete_of_compact
    let : MetricSpace X := mX.rescale R⁻¹ (inv_pos.mpr hR)
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
      scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
    let : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E3) x) := ⟨gR.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle gR.toContinuousRiemannianMetric
    let : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
    let : IsRiemannianManifold 𝓘(ℝ, E3) X := ⟨fun a b => by
      have hn : IsMetricNorm gR := isMetricNorm_of_riemannianBundle gR
      rw [← riemannianEDistOf_eq_riemannianEDist gR hn, edistOf_scale, hmetric,
        Real.sqrt_sq (by positivity)]
      rw [edist_dist]
      change ENNReal.ofReal (R⁻¹ * @dist X mX.toDist a b) = _
      exact ENNReal.ofReal_mul (by positivity)⟩
    have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR :=
      isMetricNorm_of_riemannianBundle gR
    dsimp only
    intro c t hct
    change intrinsicGeodesic gR hnR x (c • (0 : TangentSpace 𝓘(ℝ, E3) x)) t = x
    rw [smul_zero]
    have hzero1 : intrinsicGeodesic gR hnR x (0 : TangentSpace 𝓘(ℝ, E3) x) 1 = x := by
      simpa using intrinsicGeodesic_smul gR hnR x (0 : TangentSpace 𝓘(ℝ, E3) x) 0
    simpa [hzero1] using
      (intrinsicGeo_smul_apply gR hnR x (0 : TangentSpace 𝓘(ℝ, E3) x) t 1).symm
  · obtain ⟨w, hw, hgeo⟩ :=
      DifferentialGeometry.Geometry.exists_forall_radial_scale_geodesic
        (I := 𝓘(ℝ, E3)) (M := X) g hmetric x y hxy
    refine ⟨D • w, ?_, ?_⟩
    · rw [SmoothRiemannianMetric.metric_inner_smul_self, hw, mul_one]
    · intro R hR
      let hMc : CompleteSpace X := complete_of_compact
      let : MetricSpace X := mX.rescale R⁻¹ (inv_pos.mpr hR)
      let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
        scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
      let : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E3) x) := ⟨gR.toRiemannianMetric⟩
      let : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
        Bundle.instIsContinuousRiemannianBundle gR.toContinuousRiemannianMetric
      let : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
      let : IsRiemannianManifold 𝓘(ℝ, E3) X := ⟨fun a b => by
        have hn : IsMetricNorm gR := isMetricNorm_of_riemannianBundle gR
        rw [← riemannianEDistOf_eq_riemannianEDist gR hn, edistOf_scale, hmetric,
          Real.sqrt_sq (by positivity)]
        rw [edist_dist]
        change ENNReal.ofReal (R⁻¹ * @dist X mX.toDist a b) = _
        exact ENNReal.ofReal_mul (by positivity)⟩
      have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR :=
        isMetricNorm_of_riemannianBundle gR
      dsimp only
      intro c t hct
      have hdist : dist x y = R⁻¹ * D := by
        rw [MetricSpace.rescale_dist]
      have hcoef : (c * D / R) * t = dist x y := by
        rw [hdist]
        field_simp [hR.ne']
        calc c * D * t = D * (c * t) := by ring
          _ = D := by rw [hct, mul_one]
      have hsmul : c • (D • w) = ((c * D / R) • (R • w) : TangentSpace 𝓘(ℝ, E3) x) := by
        rw [smul_smul, smul_smul]
        congr 1
        field_simp [hR.ne']
      change intrinsicGeodesic gR hnR x (c • (D • w)) t = y
      rw [hsmul, intrinsicGeo_smul_apply gR hnR x (R • w) (c * D / R) t, hcoef]
      exact hgeo R hR

end Geodesic

section Centre

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Δ σs : ℝ} {K : ℕ}

theorem abs_sub_lt_of_normalized {A U r σ : ℝ} (hr : 0 < r) (h : |r⁻¹ * A - U / r| < σ) :
    |A - U| < σ * r := by
  have he : r⁻¹ * A - U / r = (A - U) / r := by field_simp
  rw [he, abs_div, abs_of_pos hr, div_lt_iff₀ hr] at h
  exact h

theorem SlimCentre.abs_coord_sub_le {β₁ : ℝ} {j : X}
    (S : SlimCentre X g hmetric ρ hρ β₁ Δ σs K j) (hσs : 0 ≤ σs) (y z : X) :
    |S.coord y - S.coord z| ≤ (1 + σs) * (ρ j)⁻¹ * dist y z := by
  have hr := hρ j
  have hK : ((Real.toNNReal (1 + σs) : NNReal) : ℝ) = 1 + σs := Real.coe_toNNReal _ (by linarith)
  suffices h' : |S.coord y - S.coord z| ≤ (1 + σs) * ((ρ j)⁻¹ * dist y z) by
    calc |S.coord y - S.coord z| ≤ (1 + σs) * ((ρ j)⁻¹ * dist y z) := h'
      _ = (1 + σs) * (ρ j)⁻¹ * dist y z := by ring
  let P := S.zeroLevelChart
  let iZ := S.instZ
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr hr)
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr hr)
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr hr)).mpr hMc
  have h := P.lipschitz.dist_le_mul y z
  rw [hK, Real.dist_eq] at h
  exact h

theorem SlimCentre.abs_mvfderiv_le {β₁ : ℝ} {j : X}
    (S : SlimCentre X g hmetric ρ hρ β₁ Δ σs K j) (hσs : 0 ≤ σs) {x : X}
    (hx : x ∈ ball j (10 ^ 6 * Δ * ρ j)) (z : TangentSpace 𝓘(ℝ, E3) x) :
    |mvfderiv 𝓘(ℝ, E3) S.coord x z| ≤ (1 + σs) * (ρ j)⁻¹ * Real.sqrt (g.inner x z z) := by
  have hdiff : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) S.coord x :=
    (S.contMDiffOn_coord.contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have hM : CompleteSpace X := complete_of_compact
  exact abs_mvfderiv_le_of_lipschitzOn_riem g hmetric isOpen_ball hx hdiff
    (fun y _ z _ => S.abs_coord_sub_le hσs y z) z

theorem SlimCentre.test_phys {β₁ : ℝ} {j : X} (S : SlimCentre X g hmetric ρ hρ β₁ Δ σs K j)
    {x y : X} (hx : x ∈ ball j (10 ^ 6 * Δ * ρ j)) (hy : y ∈ ball j (10 ^ 6 * Δ / σs * ρ j))
    (hxy : 10 ^ 6 * Δ * ρ j < dist x y) {v : TangentSpace 𝓘(ℝ, E3) x}
    (hvv : g.inner x v v = dist x y ^ 2)
    (hgeo : let hMc : CompleteSpace X := complete_of_compact
      letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
      letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
      letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
        Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
      letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
        radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
      letI : CompleteSpace X :=
        (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
      let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
        scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g
      have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
      ∀ c t : ℝ, c * t = 1 → intrinsicGeodesic gR hnR x (c • v) t = y) :
    |mvfderiv 𝓘(ℝ, E3) S.coord x v - ((sgpSplitMap S y).fst - (sgpSplitMap S x).fst)| <
      σs * ((ρ j)⁻¹ * dist x y) := by
  have hr := hρ j
  have hL : 0 < 10 ^ 6 * Δ * ρ j := pos_of_mem_ball hx
  have hx' : (ρ j)⁻¹ * dist x j < 10 ^ 6 * Δ := inv_mul_dist_lt_of_mem_ball hr hx
  have hy' : (ρ j)⁻¹ * dist y j < 10 ^ 6 * Δ / σs := inv_mul_dist_lt_of_mem_ball hr hy
  have hxy' : 10 ^ 6 * Δ < (ρ j)⁻¹ * dist x y := by
    rw [lt_inv_mul_iff₀ hr]
    linarith
  have hd : 0 < dist x y := hL.trans hxy
  set d := dist x y with hddef
  set r := (ρ j)⁻¹ * d with hrdef
  have hrpos : 0 < r := by positivity
  have hct : ρ j / d * r = 1 := by rw [hrdef]; field_simp
  have hcr : ρ j / d = r⁻¹ := by rw [hrdef]; field_simp
  have hw1 : (ρ j)⁻¹ ^ 2 * g.inner x ((ρ j / d) • v) ((ρ j / d) • v) = 1 := by
    rw [SmoothRiemannianMetric.metric_inner_smul_self, hvv]
    field_simp
  have hsm : mvfderiv 𝓘(ℝ, E3) S.coord x ((ρ j / d) • v) =
      r⁻¹ * mvfderiv 𝓘(ℝ, E3) S.coord x v := by
    rw [map_smul, smul_eq_mul, hcr]
  suffices hT' : |mvfderiv 𝓘(ℝ, E3) S.coord x ((ρ j / d) • v) -
      ((sgpSplitMap S y).fst - (sgpSplitMap S x).fst) / r| < σs by
    rw [hsm] at hT'
    exact abs_sub_lt_of_normalized hrpos hT'
  let P := S.zeroLevelChart
  let iZ := S.instZ
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr hr)
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr hr)
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr hr)).mpr hMc
  let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
    scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g
  have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
  have hxR : x ∈ ball j (10 ^ 6 * Δ) := hx'
  have hyR : y ∈ ball j (10 ^ 6 * Δ / σs) := hy'
  have hxyR : 10 ^ 6 * Δ < dist x y := hxy'
  have hw : gR.inner x ((ρ j / d) • v) ((ρ j / d) • v) = 1 := by
    rw [scaleMetric_inner]
    exact hw1
  have hg : intrinsicGeodesic gR hnR x ((ρ j / d) • v) (dist x y) = y := hgeo _ _ hct
  exact P.test x hxR y hyR hxyR _ hw hg

end Centre

section Arithmetic

theorem ratio {D r δ E c : ℝ} (hD : 0 < D) (hr1 : D < r) (hr2 : r < D + 4 * δ)
    (hc0 : 0 ≤ c) (hc : c ≤ 2 * E) : 1 - (3 * δ + 2 * E) / D ≤ (D + δ - c) / r := by
  have hr : 0 < r := hD.trans hr1
  have hδ : 0 ≤ δ := by linarith
  have e1 : (D + δ - c) / r = 1 - (r - D - δ + c) / r := by field_simp; ring
  have h1 : (r - D - δ + c) / r ≤ (3 * δ + c) / r :=
    div_le_div_of_nonneg_right (by linarith) hr.le
  have h2 : (3 * δ + c) / r ≤ (3 * δ + c) / D :=
    div_le_div_of_nonneg_left (by linarith) hD hr1.le
  have h3 : (3 * δ + c) / D ≤ (3 * δ + 2 * E) / D :=
    div_le_div_of_nonneg_right (by linarith) hD.le
  rw [e1]
  linarith

theorem lower_i {A U a r σ δ E D : ℝ} (ha : a = 1 ∨ a = -1) (hD : 0 < D)
    (hr1 : D < r) (hr2 : r < D + 4 * δ) (hE : 0 ≤ E) (hT : |A - U| < σ * r)
    (hV : D + δ < a * U) : 1 - (σ + (3 * δ + 2 * E) / D) ≤ a * (r⁻¹ * A) := by
  have hr : 0 < r := hD.trans hr1
  have haA : a * U - σ * r < a * A := by
    have he : a * A = a * U + a * (A - U) := by ring
    have hb : |a * (A - U)| < σ * r := by
      have hab : |a * (A - U)| = |A - U| := by
        rw [abs_mul]
        rcases ha with rfl | rfl <;> norm_num
      rw [hab]
      exact hT
    rw [he]
    linarith [neg_abs_le (a * (A - U))]
  have hq := ratio (E := E) (c := 0) hD hr1 hr2 le_rfl (by linarith)
  have hdiv : (D + δ - 0) / r ≤ (a * A + σ * r) / r :=
    div_le_div_of_nonneg_right (by linarith) hr.le
  have he2 : (a * A + σ * r) / r = a * (r⁻¹ * A) + σ := by field_simp
  linarith

theorem lower_j {A U W s r σ δ E D : ℝ} (hs : 0 < s) (hD : 0 < D) (hr1 : D < r)
    (hr2 : r < D + 4 * δ) (hT : |A - U| < σ * (r / s)) (hRA : |s * U - W| < 2 * E)
    (hV : D + δ < W) : 1 - (σ + (3 * δ + 2 * E) / D) ≤ s * (r⁻¹ * A) := by
  have hr : 0 < r := hD.trans hr1
  have hE : 0 ≤ E := by linarith [abs_nonneg (s * U - W)]
  have hsA : s * U - σ * r < s * A := by
    have h := (abs_lt.mp hT).1
    have h' : s * (-(σ * (r / s))) < s * (A - U) := mul_lt_mul_of_pos_left h hs
    have hrs : s * (σ * (r / s)) = σ * r := by field_simp
    nlinarith
  have hsU : D + δ - 2 * E < s * U := by linarith [(abs_lt.mp hRA).1]
  have hq := ratio (c := 2 * E) hD hr1 hr2 (by linarith) le_rfl
  have hdiv : (D + δ - 2 * E) / r ≤ (s * A + σ * r) / r :=
    div_le_div_of_nonneg_right (by linarith) hr.le
  have he2 : (s * A + σ * r) / r = s * (r⁻¹ * A) + σ := by field_simp
  linarith

theorem budget {σ δ E L θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hσ0 : 0 ≤ σ)
    (hσ : σ < θ ^ 2 / 10 ^ 6) (hδ0 : 0 ≤ δ) (hδ : δ < θ ^ 2 / 10 ^ 6) (hE0 : 0 ≤ E)
    (hE : E < θ ^ 2 / 10 ^ 6) (hL : 1000000 ≤ L) :
    0 ≤ σ + (3 * δ + 2 * E) / (10 * L - 2 * δ) ∧ σ ≤ σ + (3 * δ + 2 * E) / (10 * L - 2 * δ) ∧
      σ + (3 * δ + 2 * E) / (10 * L - 2 * δ) ≤ 1 / 2 ∧
      2 * (σ + (3 * δ + 2 * E) / (10 * L - 2 * δ)) +
        12 * Real.sqrt (σ + (3 * δ + 2 * E) / (10 * L - 2 * δ)) ≤ θ := by
  have hθ2 : θ ^ 2 < θ := by nlinarith
  have hden : 1 ≤ 10 * L - 2 * δ := by nlinarith
  have hq0 : 0 ≤ (3 * δ + 2 * E) / (10 * L - 2 * δ) := div_nonneg (by linarith) (by linarith)
  have hq : (3 * δ + 2 * E) / (10 * L - 2 * δ) ≤ 3 * δ + 2 * E := div_le_self (by linarith) hden
  set ε := σ + (3 * δ + 2 * E) / (10 * L - 2 * δ) with hε
  have hεθ : ε < θ ^ 2 / 2500 := by nlinarith
  have hsq : Real.sqrt ε < θ / 50 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

theorem mul_mul_le_mul_mul {k k' L ρ : ℝ} (hk : k ≤ k') (hL : 0 ≤ L) (hρ : 0 ≤ ρ) :
    k * L * ρ ≤ k' * L * ρ :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hL) hρ

theorem num_far {L ρi ρj r δ : ℝ} (hL : 1000000 ≤ L) (hδ1 : δ < 1) (hri : 0 < ρi)
    (hji : ρj ≤ 101 / 100 * ρi) (hr1 : 10 * L - 2 * δ < r) : L * ρj < ρi * r := by
  have h1 : L * ρj ≤ L * (101 / 100 * ρi) := mul_le_mul_of_nonneg_left hji (by linarith)
  have h2 : L * (101 / 100 * ρi) < ρi * r := by
    have : 101 / 100 * L < r := by linarith
    nlinarith
  linarith

theorem num_outer {L σ k : ℝ} (hL : 0 ≤ L) (hσ : 0 < σ) (hσk : σ * k ≤ 1) :
    k * L ≤ L / σ := by
  rw [le_div_iff₀ hσ]
  nlinarith

theorem num_lift {L ρi ρj a b : ℝ} (hL : 0 < L) (hri : 0 < ρi)
    (hij : ρi < 100 / 99 * ρj) (ha : a < 21 * L * ρi) (hb : b < 2 * L * ρi) :
    a + b < 24 * L * ρj := by
  have h : 23 * L * ρi < 24 * L * ρj := by nlinarith
  linarith

end Arithmetic

section Reference

theorem dist_le_fst_add_snd {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x y : WithLp 2 (α × β)) : dist x y ≤ dist x.fst y.fst + dist x.snd y.snd := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2]
  have ha := dist_nonneg (x := x.fst) (y := y.fst)
  have hb := dist_nonneg (x := x.snd) (y := y.snd)
  rw [← Real.sqrt_eq_rpow, Real.rpow_two, Real.rpow_two, Real.sqrt_le_left (by positivity)]
  nlinarith

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}

theorem reference_lift (S : SlimFamily X g hmetric ρ hρ β Δ σs K) {δ : ℝ}
    (hΔ : 1 ≤ Δ) (hδ1 : δ < 1) (hβ : β 1 ≤ min (1 / (1000 * (1000000 * Δ))) (δ / 100)) {i : X}
    (hi : i ∈ S.centres) {x : X} (hx : x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i)) {a : ℝ}
    (ha : a = 1 ∨ a = -1) :
    ∃ y ∈ ball i (21 * (1000000 * Δ) * ρ i),
      |(ρ i)⁻¹ * dist x y - 10 * (1000000 * Δ)| < 2 * δ ∧
      10 * (1000000 * Δ) - δ < a * (sgpRaw S i y - sgpRaw S i x) := by
  have hri := hρ i
  have hΔ0 : 0 < Δ := by linarith
  have hL0 : 0 < 1000000 * Δ * ρ i := by positivity
  obtain ⟨-, hdist, hlift⟩ := sgpSplitMap_reference_tests S hΔ hβ hi
  let iZ := (S.centre i hi).instZ
  set F := sgpSplitMap (S.centre i hi) with hF
  have hdist' : ∀ x ∈ ball i (100 * (1000000 * Δ) * ρ i),
      ∀ x' ∈ ball i (100 * (1000000 * Δ) * ρ i),
      |dist (F x) (F x') - (ρ i)⁻¹ * dist x x'| ≤ δ := hdist
  have hlift' : ∀ y, dist y (F i) < 20 * (1000000 * Δ) →
      ∃ x ∈ ball i (21 * (1000000 * Δ) * ρ i), dist y (F x) < δ := hlift
  have hx100 : x ∈ ball i (100 * (1000000 * Δ) * ρ i) := _root_.Metric.ball_subset_ball (by nlinarith) hx
  have hi100 : i ∈ ball i (100 * (1000000 * Δ) * ρ i) := mem_ball_self (by positivity)
  have hxi := hdist' x hx100 i hi100
  have hxi' : (ρ i)⁻¹ * dist x i < 95 / 100 * (1000000 * Δ) :=
    inv_mul_dist_lt_of_mem_ball hri hx
  have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have haabs : |a| = 1 := by rcases ha with rfl | rfl <;> norm_num
  let ystar : WithLp 2 (ℝ × (S.centre i hi).Z) :=
    WithLp.toLp 2 ((F x).fst + 10 * (1000000 * Δ) * a, (F x).snd)
  have hxs : dist (F x) ystar = 10 * (1000000 * Δ) := by
    have he : F x = WithLp.toLp 2 ((F x).fst, (F x).snd) := rfl
    calc dist (F x) ystar = dist (WithLp.toLp 2 ((F x).fst, (F x).snd)) ystar := by rw [← he]
      _ = dist (F x).fst ((F x).fst + 10 * (1000000 * Δ) * a) := DifferentialGeometry.Geometry.Collapse.dist_toLp_eq_dist_of_same_snd _ _ _
      _ = 10 * (1000000 * Δ) := by
        rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_mul, haabs, mul_one,
          abs_of_pos (by positivity)]
  have hys : dist ystar (F i) < 20 * (1000000 * Δ) := by
    have h1 := dist_triangle ystar (F x) (F i)
    rw [dist_comm ystar (F x), hxs] at h1
    have h2 := (abs_le.mp hxi).2
    nlinarith
  obtain ⟨y, hy, hyd⟩ := hlift' ystar hys
  have hy100 : y ∈ ball i (100 * (1000000 * Δ) * ρ i) := _root_.Metric.ball_subset_ball (by nlinarith) hy
  have hxy := hdist' x hx100 y hy100
  have hFxy : |dist (F x) (F y) - 10 * (1000000 * Δ)| < δ := by
    have t1 := dist_triangle (F x) ystar (F y)
    have t2 := dist_triangle (F x) (F y) ystar
    have t3 := dist_comm (F y) ystar
    rw [hxs] at t1 t2
    rw [abs_lt]
    constructor <;> linarith
  have hfst : |(F y).fst - ((F x).fst + 10 * (1000000 * Δ) * a)| < δ := by
    have h := WithLp.dist_fst_le (F y) ystar
    rw [Real.dist_eq] at h
    have hyd' : dist (F y) ystar < δ := by rw [dist_comm]; exact hyd
    exact lt_of_le_of_lt h hyd'
  refine ⟨y, hy, ?_, ?_⟩
  · rw [abs_lt] at hFxy ⊢
    rw [abs_le] at hxy
    constructor <;> linarith [hxy.1, hxy.2, hFxy.1, hFxy.2]
  · simp only [sgpRaw_of_mem S hi]
    have he : a * ((F y).fst - (F x).fst) =
        a * ((F y).fst - ((F x).fst + 10 * (1000000 * Δ) * a)) +
          10 * (1000000 * Δ) * (a * a) := by ring
    have hb : |a * ((F y).fst - ((F x).fst + 10 * (1000000 * Δ) * a))| < δ := by
      rw [abs_mul, haabs, one_mul]
      exact hfst
    rw [he, ha2, mul_one]
    linarith [neg_abs_le (a * ((F y).fst - ((F x).fst + 10 * (1000000 * Δ) * a)))]

end Reference

section Clauses

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}

theorem derivative (S : SlimFamily X g hmetric ρ hρ β Δ σs K) {θ E δ : ℝ}
    (hΔ : 1 ≤ Δ) (hθ : 0 < θ) (hθ1 : θ < 1) (hE : 0 ≤ E) (hEθ : E < θ ^ 2 / 10 ^ 6)
    (hδ : 0 < δ) (hδθ : δ < θ ^ 2 / 10 ^ 6) (hσs : 0 < σs) (hσθ : σs < θ ^ 2 / 10 ^ 6)
    (hβ : β 1 ≤ min (1 / (1000 * (1000000 * Δ))) (δ / 100)) {i j : X} (hi : i ∈ S.centres)
    (hj : j ∈ S.centres) (hs1 : 99 / 100 < ρ j / ρ i) (hs2 : ρ j / ρ i < 101 / 100)
    (hdij : dist i j < 2 * (1000000 * Δ) * ρ i) {a : ℝ} (ha : a = 1 ∨ a = -1)
    (hRA : ∀ x ∈ ball i (30 * (1000000 * Δ) * ρ i),
      |ρ j / ρ i * sgpRaw S j x - a * sgpRaw S i x - ρ j / ρ i * sgpRaw S j i| < E)
    {x : X} (hxi : x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i))
    (hxj : x ∈ ball j (1000000 * Δ * ρ j)) (w : TangentSpace 𝓘(ℝ, E3) x) :
    |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (S.centre j hj).coord x w -
        a * mvfderiv 𝓘(ℝ, E3) (S.centre i hi).coord x w| ≤
      θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hri := hρ i
  have hrj := hρ j
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hθ2 : θ ^ 2 < 1 := by nlinarith only [hθ, hθ1]
  have hδ1 : δ < 1 := by linarith only [hδθ, hθ2]
  have h106 : (10 : ℝ) ^ 6 * Δ = 1000000 * Δ := by norm_num
  have hLpos : 0 < 1000000 * Δ := by positivity
  have hsj : 0 < ρ j / ρ i := div_pos hrj hri
  have hij : ρ i < 100 / 99 * ρ j := by
    rw [lt_div_iff₀ hri] at hs1
    linarith only [hs1]
  have hji : ρ j < 101 / 100 * ρ i := by
    rw [div_lt_iff₀ hri] at hs2
    linarith only [hs2]
  obtain ⟨y, hy21, hdxy, hay⟩ := reference_lift S hΔ hδ1 hβ hi hxi ha
  obtain ⟨v, hvv, hgeo⟩ := exists_rescaled_minimizing g hmetric x y
  set d := dist x y with hd
  set r := (ρ i)⁻¹ * d with hr
  have hr1 : 10 * (1000000 * Δ) - 2 * δ < r := by linarith only [(abs_lt.mp hdxy).1]
  have hr2 : r < 10 * (1000000 * Δ) - 2 * δ + 4 * δ := by linarith only [(abs_lt.mp hdxy).2]
  have hD : 0 < 10 * (1000000 * Δ) - 2 * δ := by linarith only [hΔ, hδ1]
  have hrpos : 0 < r := hD.trans hr1
  have hdeq : d = ρ i * r := by rw [hr]; field_simp [hri.ne']
  have hL6 : (1000000 : ℝ) ≤ 1000000 * Δ := by linarith only [hΔ]
  have hxLi : x ∈ ball i (10 ^ 6 * Δ * ρ i) := by
    rw [h106]
    refine _root_.Metric.ball_subset_ball ?_ hxi
    simpa only [one_mul] using
      (mul_mul_le_mul_mul (k := 95 / 100) (k' := 1) (by norm_num) hLpos.le hri.le)
  have hσ24 : σs * 24 ≤ 1 := by linarith only [hσθ, hθ2]
  have hyLi : y ∈ ball i (10 ^ 6 * Δ / σs * ρ i) := by
    rw [h106]
    refine _root_.Metric.ball_subset_ball ?_ hy21
    exact mul_le_mul_of_nonneg_right
      (num_outer hLpos.le hσs (by linarith only [hσ24, hσs])) hri.le
  have hxyi : 10 ^ 6 * Δ * ρ i < d := by
    rw [h106, hdeq]
    exact num_far hL6 hδ1 hri (by linarith only [hri]) hr1
  have Ti := (S.centre i hi).test_phys hxLi hyLi hxyi hvv (hgeo (ρ i) hri)
  have hxLj : x ∈ ball j (10 ^ 6 * Δ * ρ j) := by rw [h106]; exact hxj
  have hyLj : y ∈ ball j (10 ^ 6 * Δ / σs * ρ j) := by
    rw [h106, mem_ball]
    have hyi : dist y i < 21 * (1000000 * Δ) * ρ i := hy21
    have htri := dist_triangle y i j
    have h24 := mul_le_mul_of_nonneg_right (num_outer hLpos.le hσs hσ24) hrj.le
    have hl := num_lift hLpos hri hij hyi hdij
    exact htri.trans_lt (hl.trans_le h24)
  have hxyj : 10 ^ 6 * Δ * ρ j < d := by
    rw [h106, hdeq]
    exact num_far hL6 hδ1 hri hji.le hr1
  have Tj := (S.centre j hj).test_phys hxLj hyLj hxyj hvv (hgeo (ρ j) hrj)
  have hrj' : (ρ j)⁻¹ * d = r / (ρ j / ρ i) := by
    rw [hr]
    field_simp [hri.ne', hrj.ne']
  rw [hrj'] at Tj
  have hRx := hRA x (_root_.Metric.ball_subset_ball
    (mul_mul_le_mul_mul (k := 95 / 100) (k' := 30) (by norm_num) hLpos.le hri.le) hxi)
  have hRy := hRA y (_root_.Metric.ball_subset_ball
    (mul_mul_le_mul_mul (k := 21) (k' := 30) (by norm_num) hLpos.le hri.le) hy21)
  simp only [sgpRaw_of_mem S hj, sgpRaw_of_mem S hi] at hRx hRy hay
  set uix := (sgpSplitMap (S.centre i hi) x).fst
  set uiy := (sgpSplitMap (S.centre i hi) y).fst
  set ujx := (sgpSplitMap (S.centre j hj) x).fst
  set ujy := (sgpSplitMap (S.centre j hj) y).fst
  set c := (sgpSplitMap (S.centre j hj) i).fst
  have hinc : |ρ j / ρ i * (ujy - ujx) - a * (uiy - uix)| < 2 * E := by
    have he : ρ j / ρ i * (ujy - ujx) - a * (uiy - uix) =
        (ρ j / ρ i * ujy - a * uiy - ρ j / ρ i * c) -
          (ρ j / ρ i * ujx - a * uix - ρ j / ρ i * c) := by
      ring
    rw [he]
    calc _ ≤ |ρ j / ρ i * ujy - a * uiy - ρ j / ρ i * c| +
          |ρ j / ρ i * ujx - a * uix - ρ j / ρ i * c| := abs_sub _ _
      _ < E + E := add_lt_add hRy hRx
      _ = 2 * E := by ring
  obtain ⟨ε, hεdef, hε0, hσε, hε1, hεθ⟩ : ∃ ε : ℝ,
      ε = σs + (3 * δ + 2 * E) / (10 * (1000000 * Δ) - 2 * δ) ∧ 0 ≤ ε ∧ σs ≤ ε ∧ ε ≤ 1 / 2 ∧
        2 * ε + 12 * Real.sqrt ε ≤ θ :=
    ⟨_, rfl, budget hθ hθ1 hσs.le hσθ hδ.le hδθ hE hEθ hL6⟩
  let B : E3 →L[ℝ] E3 →L[ℝ] ℝ := ((ρ i)⁻¹ ^ 2) • (g.inner x : E3 →L[ℝ] E3 →L[ℝ] ℝ)
  have hB : ∀ z z' : E3, B z z' = (ρ i)⁻¹ ^ 2 * g.inner x z z' := fun _ _ => rfl
  have hsqrt : ∀ z : E3, Real.sqrt (B z z) = (ρ i)⁻¹ * Real.sqrt (g.inner x z z) := by
    intro z
    rw [hB, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hri.le)]
  have hsymm : ∀ z z' : E3, B z z' = B z' z := by
    intro z z'
    rw [hB, hB, g.symm x z z']
  have hpos : ∀ z : E3, 0 ≤ B z z := fun z => by
    rw [hB]
    exact mul_nonneg (sq_nonneg _) (gInner_self_nonneg g x z)
  let f : E3 →L[ℝ] ℝ := (ρ j / ρ i) • (mvfderiv 𝓘(ℝ, E3) (S.centre j hj).coord x : E3 →L[ℝ] ℝ)
  let h : E3 →L[ℝ] ℝ := a • (mvfderiv 𝓘(ℝ, E3) (S.centre i hi).coord x : E3 →L[ℝ] ℝ)
  have hfapp : ∀ z : E3, f z = ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (S.centre j hj).coord x z :=
    fun _ => rfl
  have happ : ∀ z : E3, h z = a * mvfderiv 𝓘(ℝ, E3) (S.centre i hi).coord x z := fun _ => rfl
  have haabs : |a| = 1 := by
    rcases ha with ha | ha <;> rw [ha] <;> norm_num
  have hf : ∀ z, |f z| ≤ (1 + ε) * Real.sqrt (B z z) := by
    intro z
    have hb := (S.centre j hj).abs_mvfderiv_le hσs.le hxLj z
    have hg0 := Real.sqrt_nonneg (g.inner x z z)
    rw [hfapp, abs_mul, abs_of_pos hsj, hsqrt]
    have hk : ρ j / ρ i * ((1 + σs) * (ρ j)⁻¹ * Real.sqrt (g.inner x z z)) =
        (1 + σs) * ((ρ i)⁻¹ * Real.sqrt (g.inner x z z)) := by
      field_simp [hri.ne', hrj.ne']
    calc ρ j / ρ i * |mvfderiv 𝓘(ℝ, E3) (S.centre j hj).coord x z|
        ≤ ρ j / ρ i * ((1 + σs) * (ρ j)⁻¹ * Real.sqrt (g.inner x z z)) :=
          mul_le_mul_of_nonneg_left hb hsj.le
      _ = (1 + σs) * ((ρ i)⁻¹ * Real.sqrt (g.inner x z z)) := hk
      _ ≤ (1 + ε) * ((ρ i)⁻¹ * Real.sqrt (g.inner x z z)) :=
        mul_le_mul_of_nonneg_right (_root_.add_le_add (le_refl (1 : ℝ)) hσε)
          (mul_nonneg (inv_nonneg.mpr hri.le) hg0)
  have hh : ∀ z, |h z| ≤ (1 + ε) * Real.sqrt (B z z) := by
    intro z
    have hb := (S.centre i hi).abs_mvfderiv_le hσs.le hxLi z
    rw [happ, abs_mul, haabs, one_mul, hsqrt]
    calc |mvfderiv 𝓘(ℝ, E3) (S.centre i hi).coord x z|
        ≤ (1 + σs) * (ρ i)⁻¹ * Real.sqrt (g.inner x z z) := hb
      _ = (1 + σs) * ((ρ i)⁻¹ * Real.sqrt (g.inner x z z)) := by ring
      _ ≤ (1 + ε) * ((ρ i)⁻¹ * Real.sqrt (g.inner x z z)) :=
        mul_le_mul_of_nonneg_right (_root_.add_le_add (le_refl (1 : ℝ)) hσε)
          (mul_nonneg (inv_nonneg.mpr hri.le) (Real.sqrt_nonneg _))
  have hcr : ρ i / d = r⁻¹ := by
    rw [hr, mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm]
  have hw : B ((ρ i / d) • v) ((ρ i / d) • v) = 1 := by
    change (ρ i)⁻¹ ^ 2 * g.inner x ((ρ i / d) • v) ((ρ i / d) • v) = 1
    rw [SmoothRiemannianMetric.metric_inner_smul_self, hvv, hdeq]
    field_simp [hri.ne', hrpos.ne']
  have hfw : 1 - ε ≤ f ((ρ i / d) • v) := by
    change 1 - ε ≤ ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (S.centre j hj).coord x ((ρ i / d) • v)
    rw [map_smul, smul_eq_mul, hcr]
    have hV : 10 * (1000000 * Δ) - 2 * δ + δ < a * (uiy - uix) := by
      linarith only [hay]
    rw [hεdef]
    exact lower_j hsj hD hr1 hr2 Tj hinc hV
  have hhw : 1 - ε ≤ h ((ρ i / d) • v) := by
    change 1 - ε ≤ a * mvfderiv 𝓘(ℝ, E3) (S.centre i hi).coord x ((ρ i / d) • v)
    rw [map_smul, smul_eq_mul, hcr]
    have hV : 10 * (1000000 * Δ) - 2 * δ + δ < a * (uiy - uix) := by
      linarith only [hay]
    rw [hεdef]
    exact lower_i ha hD hr1 hr2 hE Ti hV
  have key := abs_sub_le_of_form_saturation B hsymm hpos f h hε0 hε1 hf hh _ hw hfw hhw w
  have key' : |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (S.centre j hj).coord x w -
      a * mvfderiv 𝓘(ℝ, E3) (S.centre i hi).coord x w| ≤
      (2 * ε + 12 * Real.sqrt ε) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := key
  exact key'.trans (mul_le_mul_of_nonneg_right hεθ (Real.sqrt_nonneg _))

theorem model_support (S : SlimFamily X g hmetric ρ hρ β Δ σs K) {δ E vs : ℝ}
    (hΔ : 1 ≤ Δ) (hδ1 : δ < 1) (hβ : β 1 ≤ min (1 / (1000 * (1000000 * Δ))) (δ / 100))
    {i j : X} (hi : i ∈ S.centres) (hj : j ∈ S.centres) (hs1 : 99 / 100 < ρ j / ρ i)
    (hdij : dist i j < 2 * (1000000 * Δ) * ρ i) {a : ℝ} (ha : a = 1 ∨ a = -1)
    (hE1 : E < 1 / 100) (hvs1 : vs < 1 / 100)
    (hRA : ∀ x ∈ ball i (30 * (1000000 * Δ) * ρ i),
      |ρ j / ρ i * sgpRaw S j x - a * sgpRaw S i x - ρ j / ρ i * sgpRaw S j i| < E)
    (hval : ∀ x ∈ ball i (10 ^ 6 * Δ * ρ i), |(S.centre i hi).coord x - sgpRaw S i x| < vs)
    {x : X} (hxi : x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i))
    (hf : slimCutoffProfile ((a * (S.centre i hi).coord x + ρ j / ρ i * sgpRaw S j i) /
      (ρ j / ρ i * (100000 * Δ))) ≠ 0) :
    x ∈ ball j (91 / 100 * (1000000 * Δ) * ρ j) := by
  have hri := hρ i
  have hrj := hρ j
  have hΔ0 : 0 < Δ := by linarith
  have hsj : 0 < ρ j / ρ i := div_pos hrj hri
  have hij : ρ i < 100 / 99 * ρ j := by
    rw [lt_div_iff₀ hri] at hs1
    linarith
  have haabs : |a| = 1 := by rcases ha with rfl | rfl <;> norm_num
  set t := (a * (S.centre i hi).coord x + ρ j / ρ i * sgpRaw S j i) /
    (ρ j / ρ i * (100000 * Δ)) with ht
  have htl : -(89 / 10) < t := by
    by_contra hle
    exact hf (intervalPlateauProfile_zero_left (by norm_num) (by linarith [not_lt.mp hle]))
  have htr : t < 89 / 10 := by
    by_contra hle
    exact hf (intervalPlateauProfile_zero_right (by norm_num) (by linarith [not_lt.mp hle]))
  have hden : 0 < ρ j / ρ i * (100000 * Δ) := by positivity
  have hlam : |a * (S.centre i hi).coord x + ρ j / ρ i * sgpRaw S j i| <
      89 / 10 * (ρ j / ρ i * (100000 * Δ)) := by
    rw [abs_lt]
    rw [ht, lt_div_iff₀ hden] at htl
    rw [ht, div_lt_iff₀ hden] at htr
    constructor <;> linarith
  have hRx := hRA x (_root_.Metric.ball_subset_ball (by nlinarith) hxi)
  have hvx := hval x (_root_.Metric.ball_subset_ball (by nlinarith) hxi)
  have huj : |sgpRaw S j x| < 89 / 10 * (100000 * Δ) + 1 := by
    have he : ρ j / ρ i * sgpRaw S j x =
        (a * (S.centre i hi).coord x + ρ j / ρ i * sgpRaw S j i) +
          a * (sgpRaw S i x - (S.centre i hi).coord x) +
          (ρ j / ρ i * sgpRaw S j x - a * sgpRaw S i x - ρ j / ρ i * sgpRaw S j i) := by ring
    have hb : |ρ j / ρ i * sgpRaw S j x| < 89 / 10 * (ρ j / ρ i * (100000 * Δ)) + vs + E := by
      rw [he]
      have h1 := abs_add_le (a * (S.centre i hi).coord x + ρ j / ρ i * sgpRaw S j i +
        a * (sgpRaw S i x - (S.centre i hi).coord x))
        (ρ j / ρ i * sgpRaw S j x - a * sgpRaw S i x - ρ j / ρ i * sgpRaw S j i)
      have h2 := abs_add_le (a * (S.centre i hi).coord x + ρ j / ρ i * sgpRaw S j i)
        (a * (sgpRaw S i x - (S.centre i hi).coord x))
      have h3 : |a * (sgpRaw S i x - (S.centre i hi).coord x)| < vs := by
        rw [abs_mul, haabs, one_mul, abs_sub_comm]
        exact hvx
      linarith
    rw [abs_mul, abs_of_pos hsj] at hb
    have hvE : vs + E < ρ j / ρ i := by
      have := abs_nonneg ((S.centre i hi).coord x - sgpRaw S i x)
      linarith
    have hq : (89 / 10 * (ρ j / ρ i * (100000 * Δ)) + vs + E) / (ρ j / ρ i) <
        89 / 10 * (100000 * Δ) + 1 := by
      rw [div_lt_iff₀ hsj]
      nlinarith
    calc |sgpRaw S j x| = ρ j / ρ i * |sgpRaw S j x| / (ρ j / ρ i) := by field_simp
      _ < (89 / 10 * (ρ j / ρ i * (100000 * Δ)) + vs + E) / (ρ j / ρ i) :=
          div_lt_div_of_pos_right hb hsj
      _ < _ := hq
  obtain ⟨-, hdist, -⟩ := sgpSplitMap_reference_tests S hΔ hβ hj
  let iZ := (S.centre j hj).instZ
  set F := sgpSplitMap (S.centre j hj) with hF
  have hdist' : ∀ x ∈ ball j (100 * (1000000 * Δ) * ρ j),
      ∀ x' ∈ ball j (100 * (1000000 * Δ) * ρ j),
      |dist (F x) (F x') - (ρ j)⁻¹ * dist x x'| ≤ δ := hdist
  have hx100 : x ∈ ball j (100 * (1000000 * Δ) * ρ j) := by
    rw [mem_ball]
    have hxi' : dist x i < 95 / 100 * (1000000 * Δ) * ρ i := hxi
    have htri := dist_triangle x i j
    nlinarith
  have hxj := hdist' x hx100 j (mem_ball_self (by positivity))
  have hFj : F j = WithLp.toLp 2 ((0 : ℝ), (S.centre j hj).z) := sgpSplitMap_center _
  have hFx : |(F x).fst| < 89 / 10 * (100000 * Δ) + 1 := by
    rw [← sgpRaw_of_mem S hj]
    exact huj
  have hd := dist_le_fst_add_snd (F x) (F j)
  rw [hFj] at hd
  have hd1 : dist (F x).fst (WithLp.toLp 2 ((0 : ℝ), (S.centre j hj).z)).fst = |(F x).fst| := by
    rw [Real.dist_eq]
    change |(F x).fst - 0| = _
    rw [sub_zero]
  have hd2 : dist (F x).snd (WithLp.toLp 2 ((0 : ℝ), (S.centre j hj).z)).snd ≤ 10 ^ 3 * Δ :=
    (S.centre j hj).factor_dist _ _
  rw [hd1] at hd
  rw [hFj] at hxj
  have hdj : (ρ j)⁻¹ * dist x j < 91 / 100 * (1000000 * Δ) := by
    have := (abs_le.mp hxj).1
    nlinarith
  rw [mem_ball]
  rw [inv_mul_lt_iff₀ hrj] at hdj
  linarith

end Clauses

section Row

theorem slim_affine_comparison {Δ β₂ θ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) (hθ : 0 < θ)
    (hθ1 : θ < 1) (hE : 0 < E) (hEθ : E < θ ^ 2 / 10 ^ 6) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ)
        (P : LocalChartAtlasWithSlimValue X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr
          e T V vs),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        0 < σs → σs < θ ^ 2 / 10 ^ 6 → vs < θ / 100 →
        ∀ i (hi : i ∈ P.slim.centres), ∀ j (hj : j ∈ sgpSlimList P.slim i), ∃ a : ℝ,
          (a = 1 ∨ a = -1) ∧
          (∀ x ∈ ball i (30 * (1000000 * Δ) * ρ i),
            |ρ j / ρ i * sgpRaw P.slim j x - a * sgpRaw P.slim i x -
              ρ j / ρ i * sgpRaw P.slim j i| < E) ∧
          (∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i), x ∈ ball j (1000000 * Δ * ρ j) →
            ∀ w : TangentSpace 𝓘(ℝ, E3) x,
              |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj.1).coord x w -
                a * mvfderiv 𝓘(ℝ, E3) (P.slim.centre i hi).coord x w| ≤
                θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) ∧
          (∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i),
            slimCutoffProfile ((a * (P.slim.centre i hi).coord x +
              ρ j / ρ i * sgpRaw P.slim j i) / (ρ j / ρ i * (100000 * Δ))) ≠ 0 →
            x ∈ ball j (91 / 100 * (1000000 * Δ) * ρ j)) ∧
          ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i), x ∈ ball j (1000000 * Δ * ρ j) →
            |ρ j / ρ i * (P.slim.centre j hj.1).coord x -
              (a * (P.slim.centre i hi).coord x + ρ j / ρ i * sgpRaw P.slim j i)| < θ := by
  obtain ⟨Lc, η₀, hLc, hη₀, hRArow⟩ := slim_raw_alignment hΔ hβ₂ hβ₂1 hE
  have hθ2 : θ ^ 2 < 1 := by nlinarith
  have hΔ0 : 0 < Δ := by linarith
  have hδr0 : (0 : ℝ) < θ ^ 2 / (2 * 10 ^ 6) := by positivity
  have hδrθ : θ ^ 2 / (2 * 10 ^ 6) < θ ^ 2 / 10 ^ 6 := by
    apply div_lt_div_of_pos_left (by positivity) (by positivity) (by norm_num)
  have hδr1 : θ ^ 2 / (2 * 10 ^ 6) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  refine ⟨Lc, min η₀ (min (1 / (1000 * (1000000 * Δ))) (θ ^ 2 / (2 * 10 ^ 6) / 100)), hLc,
    lt_min hη₀ (lt_min (by positivity) (by positivity)), ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs P hβ2
    hβ1 hLmax hΛ hLΛ hσs hσθ hvθ i hi j hj
  have hβη : β 1 ≤ η₀ := hβ1.trans (min_le_left _ _)
  have hβref : β 1 ≤ min (1 / (1000 * (1000000 * Δ))) (θ ^ 2 / (2 * 10 ^ 6) / 100) :=
    hβ1.trans (min_le_right _ _)
  obtain ⟨a, ha, hRA⟩ := hRArow X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax
    P.toLocalChartFamilyQ hβ2 hβη hLmax hΛ hLΛ i hi j hj
  obtain ⟨-, hs1, hs2, hdij⟩ := sgpSlimList_bounds P.toLocalChartFamily hΔ0 hΛ hLΛ hj
  have hri := hρ i
  have hii : i ∈ ball i (10 ^ 6 * Δ * ρ i) := mem_ball_self (by positivity)
  have hvs0 : 0 ≤ vs := (abs_nonneg _).trans (P.slim_value_sgpRaw hi hii).le
  have hEθ' : E < θ / 100 := by nlinarith
  refine ⟨a, ha, hRA, fun x hxi hxj w => ?_, fun x hxi hf => ?_, fun x hxi hxj => ?_⟩
  · exact derivative P.slim hΔ hθ hθ1 hE.le hEθ hδr0 hδrθ hσs hσθ hβref hi hj.1 hs1
      hs2 hdij ha hRA hxi hxj w
  · exact model_support P.slim hΔ hδr1 hβref hi hj.1 hs1 hdij ha (by linarith)
      (by linarith) hRA (fun x hx => P.slim_value_sgpRaw hi hx) hxi hf
  · have hxL : x ∈ ball i (10 ^ 6 * Δ * ρ i) := by
      refine _root_.Metric.ball_subset_ball ?_ hxi
      have := mul_mul_le_mul_mul (k := 95 / 100) (k' := 1) (L := 1000000 * Δ) (by norm_num)
        (by positivity) hri.le
      norm_num at this ⊢
      linarith
    have hxj' : x ∈ ball j (10 ^ 6 * Δ * ρ j) := by norm_num; exact hxj
    have h := abs_mul_sub_add_lt_of_abs_sub_lt (div_pos (hρ j) hri) ha (P.slim_value_sgpRaw hj.1 hxj')
      (P.slim_value_sgpRaw hi hxL) (hRA x (_root_.Metric.ball_subset_ball (by
        have := mul_mul_le_mul_mul (k := 95 / 100) (k' := 30) (L := 1000000 * Δ)
          (by norm_num) (by positivity) hri.le
        linarith) hxi))
    exact h.trans (slim_value_comparison hs2 hvs0 hvθ hEθ')

end Row

end DifferentialGeometry.Geometry.Collapse
