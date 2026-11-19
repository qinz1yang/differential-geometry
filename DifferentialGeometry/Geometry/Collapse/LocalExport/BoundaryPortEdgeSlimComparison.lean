module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeAffineComparison
public import DifferentialGeometry.Geometry.Metric.DirectionalComparison
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimRawRow
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSupportRows
public import DifferentialGeometry.Geometry.Fibration.EdgeSlimAffineComparison
public import DifferentialGeometry.Geometry.Metric.Approximation.EndpointProductLifts

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open scoped InnerProductSpace
open DifferentialGeometry.Geometry.Riemannian.Exponential

section Pair

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem SlimCentreOn.abs_deriv_le {β₁ : ℝ} {i j : X}
    (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) (hσ : 0 ≤ 1 + σs) {x : X}
    (hx : x ∈ ball j (10 ^ 6 * Δ * ρ j)) (w : TangentSpace 𝓘(ℝ, E3) x) :
    |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) c.coord x w| ≤
      (1 + σs) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hri := hρ i
  have hrj := hρ j
  have hud : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) c.coord x :=
    (c.contMDiffOn_coord.contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := Comparison.abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf g hmetric isOpen_univ (mem_univ x) hud
    (fun y _ z _ => slimCentreOn_coord_lipschitz c hσ y z) w
  rw [DifferentialGeometry.Analysis.Real.sqrt_inv_sq_mul hri, abs_mul, abs_of_pos (div_pos hrj hri)]
  calc ρ j / ρ i * |mvfderiv 𝓘(ℝ, E3) c.coord x w|
      ≤ ρ j / ρ i * ((1 + σs) / ρ j * Real.sqrt (g.inner x w w)) :=
        mul_le_mul_of_nonneg_left h (div_pos hrj hri).le
    _ = (1 + σs) * ((ρ i)⁻¹ * Real.sqrt (g.inner x w w)) := by
        field_simp

theorem slim_edge_saturation_of_meeting_ball
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    {E a : ℝ} (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hβL : β 1 ≤ 1 / (1000 * (1000000 * Δ))) (hσs0 : 0 < σs) (hσs12 : σs ≤ 1 / 12)
    {i j : X} (hi : i ∈ L.edgeB.centres) (hjc : j ∈ L.slim.centres)
    (hj : (tsupport (L.slim.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty)
    (ha : a = 1 ∨ a = -1)
    (hER : ∀ x ∈ ball i (600 * Δ * ρ i), |ρ j / ρ i * slimRaw L.slim j x - a * edgeGraphCoordinate L.edgeB i x -
      ρ j / ρ i * slimRaw L.slim j i| < E) :
    ∀ x ∈ ball i (20 * Δ * ρ i), x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧ 0 < σc ∧
      0 ≤ (7 * β 1 + 2 * E) / (200 * Δ) ∧ ∃ v : TangentSpace 𝓘(ℝ, E3) x,
        (ρ i)⁻¹ ^ 2 * g.inner x v v = 1 ∧
        1 - (σs + (7 * β 1 + 2 * E) / (200 * Δ)) ≤
          ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (L.slim.centre j hjc).coord x v ∧
        1 - (σc + (7 * β 1 + 2 * E) / (200 * Δ)) ≤
          a * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x v := by
  intro x hx
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hri := hρ i
  have hrj := hρ j
  have hρL : LipschitzWith (Real.toNNReal Λ) ρ := L.lipschitz_scale
  have hc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ
  obtain ⟨y₀, hy1, hy2⟩ := hj
  have hsl := slim_support L hΔ0 hjc
  have hm : (closedBall j ((910000 * Δ) * ρ j) ∩ ball i ((20 * Δ) * ρ i)).Nonempty :=
    ⟨y₀, hsl.1 hy1, hy2⟩
  have hΛ1 : 250 * (Λ * (20 * Δ)) ≤ 1 := by
    have e : Λ * (20 * Δ) = 1 / 50000 * (1000000 * Δ * Λ) := by ring
    linarith only [e, hLΛ]
  have hΛ2 : 250 * (Λ * (910000 * Δ)) ≤ 1 := by
    have e : Λ * (910000 * Δ) = 91 / 100 * (1000000 * Δ * Λ) := by ring
    linarith only [e, hLΛ]
  obtain ⟨hs1, hs2, -, h4⟩ := support_meeting_sharp_bounds hρL hri hrj (a := 20 * Δ)
    (c := 910000 * Δ) (by positivity) (by positivity) (by rw [hc]; exact hΛ1)
    (by rw [hc]; exact hΛ2) hm
  have hΔρi : 0 < Δ * ρ i := mul_pos hΔ0 hri
  have hΔρj : 0 < Δ * ρ j := mul_pos hΔ0 hrj
  have hsub : ball i (20 * Δ * ρ i) ⊆ ball j (92 / 100 * (1000000 * Δ) * ρ j) :=
    (h4 (20 * Δ) (by positivity)).trans (_root_.Metric.ball_subset_ball
      (mul_le_mul_of_nonneg_right (by linarith only [hΔ0]) hrj.le))
  have hxj : dist x j < 92 / 100 * (1000000 * Δ) * ρ j := hsub hx
  have hxjR : (ρ j)⁻¹ * dist x j < 92 / 100 * (1000000 * Δ) :=
    inv_mul_dist_lt_of_mem_ball hrj (hsub hx)
  have hxi : dist x i < 20 * Δ * ρ i := hx
  have hx6 : x ∈ ball j (10 ^ 6 * Δ * ρ j) := mem_ball.mpr (by linarith only [hxj, hΔρj])
  have hx100i : x ∈ ball i (100 * Δ * ρ i) := mem_ball.mpr (by linarith only [hxi, hΔρi])
  have hx600 : x ∈ ball i (600 * Δ * ρ i) := mem_ball.mpr (by linarith only [hxi, hΔρi])
  have hE0 : 0 < E := lt_of_le_of_lt (abs_nonneg _) (hER i (mem_ball_self (by positivity)))
  have habs : |a| = 1 := by rcases ha with rfl | rfl <;> simp
  have hsj : 0 < ρ j / ρ i := div_pos hrj hri
  have hρij : 99 / 100 * ρ i < ρ j := by
    have := (lt_div_iff₀ hri).mp hs1
    linarith only [this]
  have hraw : ∀ p, slimRaw L.slim j p = (splitMap (L.slim.centre j hjc) p).fst :=
    slim_raw_of_mem L.slim hjc
  let Sj := L.slim.centre j hjc
  let _ := Sj.instZ
  have hb0 : 0 < β 1 := @KleinerLottApprox.error_pos X (WithLp 2 (ℝ × Sj.Z))
    (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ j _ (β 1) Sj.split
  have hbinv : 1000 * (1000000 * Δ) ≤ (β 1)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hb0]
    simpa only [one_div] using hβL
  have hbΔ : β 1 * (1000 * (1000000 * Δ)) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hβL
    exact hβL
  have hbb : β 1 ≤ β 1 * Δ := le_mul_of_one_le_right hb0.le hΔ
  have hb1 : 5 * β 1 ≤ Δ := by linarith only [hbΔ, hbb, hΔ]
  set Lw : ℝ := 1000000 * Δ with hLw
  have hL10 : |10 * Lw| = 10 * Lw := abs_of_pos (by positivity)
  obtain ⟨y, hyR, hyu, hyd⟩ := @DifferentialGeometry.MetricGeometry.KleinerLottApprox.exists_offset_lift X Sj.Z
    (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) Sj.instZ j Sj.z (β 1) Sj.split x (10 * Lw) (by
      change |10 * Lw| + 2 * ((ρ j)⁻¹ * dist x j) + 5 * β 1 < (β 1)⁻¹
      rw [hL10]
      linarith only [hxjR, hb1, hbinv, hLw, hΔ0])
  change (ρ j)⁻¹ * dist y j < |10 * Lw| + 2 * ((ρ j)⁻¹ * dist x j) + 5 * β 1 at hyR
  change abs ((ρ j)⁻¹ * dist x y - |10 * Lw|) < 3 * β 1 at hyd
  rw [hL10] at hyR hyd
  change |(splitMap Sj y).fst - (splitMap Sj x).fst - 10 * Lw| < 2 * β 1 at hyu
  rw [← hraw, ← hraw] at hyu
  have hyjR : (ρ j)⁻¹ * dist y j < 12 * Lw := by linarith only [hyR, hxjR, hb1, hLw, hΔ0]
  have hdj1 : 10 * Lw - 3 * β 1 < (ρ j)⁻¹ * dist x y := by linarith only [(abs_lt.mp hyd).1]
  have hdj2 : (ρ j)⁻¹ * dist x y < 10 * Lw + 3 * β 1 := by linarith only [(abs_lt.mp hyd).2]
  have hdxy : (9 * Lw) * ρ j < dist x y := by
    have h := hdj1
    rw [lt_inv_mul_iff₀ hrj] at h
    have h' := mul_le_mul_of_nonneg_right (show 9 * Lw ≤ 10 * Lw - 3 * β 1 by linarith only [hb1, hLw, hΔ0]) hrj.le
    linarith only [h, h']
  have hxy : x ≠ y := by
    intro h
    rw [h, dist_self] at hdxy
    have : 0 < 9 * Lw * ρ j := by positivity
    linarith only [this, hdxy]
  obtain ⟨v, hv, hgeo⟩ := exists_unitTangent_geodesic_scaledMetric g hmetric hri hxy
  set ℓ := (ρ i)⁻¹ * dist x y with hℓ
  have hℓs : ℓ = ρ j / ρ i * ((ρ j)⁻¹ * dist x y) := by
    rw [hℓ]
    field_simp
  have hyS : y ∈ ball j (10 ^ 6 * Δ / σs * ρ j) := by
    rw [mem_ball]
    have h := hyjR
    rw [inv_mul_lt_iff₀ hrj] at h
    have h12 : 12 * Lw ≤ 10 ^ 6 * Δ / σs := by
      rw [le_div_iff₀ hσs0, hLw]
      have := mul_le_mul_of_nonneg_left hσs12 (show 0 ≤ 12 * (1000000 * Δ) by positivity)
      linarith only [this]
    have := mul_le_mul_of_nonneg_right h12 hrj.le
    linarith only [this, h]
  have hsepS : 10 ^ 6 * Δ * ρ j < dist x y := by
    have : 10 ^ 6 * Δ * ρ j ≤ 9 * Lw * ρ j := by
      rw [hLw]
      have := hΔρj.le
      linarith only [this]
    linarith only [this, hdxy]
  have htS := SlimCentreOn.test_at_scale Sj hri hx6 hyS hsepS v hv hgeo
  have hℓ200 : 200 * Δ ≤ ℓ := by
    rw [hℓs]
    have h1 : 0 < (ρ j)⁻¹ * dist x y := by linarith only [hdj1, hb1, hLw, hΔ0]
    have h2 : 99 / 100 ≤ ρ j / ρ i := hs1.le
    have h3 := mul_le_mul h2 (show 9 * Lw ≤ (ρ j)⁻¹ * dist x y by linarith only [hdj1, hb1, hLw, hΔ0]) (by positivity)
      hsj.le
    rw [hLw] at h3
    linarith only [h3, hΔ0]
  let rescaledGeodesic (t : ℝ) : X :=
    let hMc : CompleteSpace X := ‹CompleteSpace X›
    letI := mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)
    letI := radialScaledBundle g (ρ i)⁻¹ (inv_pos.mpr hri)
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hri) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ i)⁻¹ (inv_pos.mpr hri)
    letI : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ i)⁻¹ (inv_pos.mpr hri)).mpr hMc
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
      scaleMetric ((ρ i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hri) 2) g
    have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
    intrinsicGeodesic gR hnR x v t
  obtain ⟨z, hzdef⟩ : ∃ z : X, z = rescaledGeodesic (200 * Δ) := ⟨_, rfl⟩
  have hz : (ρ i)⁻¹ * dist x z = 200 * Δ ∧ (ρ i)⁻¹ * dist z y = ℓ - 200 * Δ := by
    rw [hzdef]
    exact dist_intrinsicGeodesic_eq_of_minimizing g hmetric hri v hv hgeo (by positivity) hℓ200
  obtain ⟨hz1, hz2⟩ := hz
  have hgz : rescaledGeodesic ((ρ i)⁻¹ * dist x z) = z := by
    rw [hz1, hzdef]
  have hdxz : dist x z = 200 * Δ * ρ i := by
    rw [inv_mul_eq_iff_eq_mul₀ hri.ne'] at hz1
    linarith only [hz1]
  have hz1000 : z ∈ ball i (1000 * Δ * ρ i) := by
    rw [mem_ball]
    have ht := dist_triangle z x i
    rw [dist_comm z x] at ht
    linarith only [ht, hdxz, hxi, hΔρi]
  have hz600 : z ∈ ball i (600 * Δ * ρ i) := by
    rw [mem_ball]
    have ht := dist_triangle z x i
    rw [dist_comm z x] at ht
    linarith only [ht, hdxz, hxi, hΔρi]
  have hsepz : 100 * Δ * ρ i < dist x z := by linarith only [hdxz, hΔρi]
  have htE := L.edgeB.test_at_scale hi hri hx100i hz1000 hsepz v hv hgz
  rw [div_self hri.ne', one_mul, one_mul, hz1] at htE
  have hσc0 : 0 < σc := lt_of_le_of_lt (abs_nonneg _) htE
  have hzjR : (ρ j)⁻¹ * dist z j < (β 1)⁻¹ := by
    have ht := dist_triangle z x j
    rw [dist_comm z x] at ht
    have h' : dist z j < 2 * Lw * ρ j := by
      have := mul_lt_mul_of_pos_left hρij hΔ0
      rw [hLw]
      linarith only [this, ht, hdxz, hxj, hΔρj]
    rw [inv_mul_lt_iff₀ hrj]
    have := mul_le_mul_of_nonneg_right (show 2 * Lw ≤ (β 1)⁻¹ by linarith only [hbinv, hLw, hΔ0]) hrj.le
    linarith only [this, h']
  have hyjB : (ρ j)⁻¹ * dist y j < (β 1)⁻¹ := by linarith only [hyjR, hbinv, hLw, hΔ0]
  have hdist := @KleinerLottApprox.distortion X (WithLp 2 (ℝ × Sj.Z))
    (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hrj)) _ j _ (β 1) Sj.split y hyjB z hzjR
  change |dist (splitMap Sj y) (splitMap Sj z) - (ρ j)⁻¹ * dist y z| ≤ β 1 at hdist
  have hfst := WithLp.dist_fst_le (splitMap Sj y) (splitMap Sj z)
  rw [Real.dist_eq] at hfst
  have hyz : slimRaw L.slim j y - slimRaw L.slim j z ≤ (ρ j)⁻¹ * dist y z + β 1 := by
    rw [hraw, hraw]
    linarith only [hfst, le_abs_self ((splitMap Sj y).fst - (splitMap Sj z).fst), (abs_le.mp hdist).2]
  have hyzi : ρ j / ρ i * ((ρ j)⁻¹ * dist y z) = ℓ - 200 * Δ := by
    rw [← hz2, dist_comm y z]
    field_simp
  set Gj := ρ j / ρ i * (slimRaw L.slim j y - slimRaw L.slim j x) with hGj
  set Gi := a * (edgeGraphCoordinate L.edgeB i z - edgeGraphCoordinate L.edgeB i x) with hGi
  obtain ⟨hGj2, hGi1⟩ := slim_gains hsj hs2 hb0 hyu hdj2 hℓs hyz hyzi (hER x hx600)
    (hER z hz600) ha
  have h200 : 0 < 200 * Δ := by positivity
  have he0 : 0 ≤ 7 * β 1 + 2 * E := by positivity
  have htesti : |a * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x v - Gi / (200 * Δ)| ≤ σc := by
    have he : a * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x v - Gi / (200 * Δ) =
        a * (mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x v -
          (edgeGraphCoordinate L.edgeB i z - edgeGraphCoordinate L.edgeB i x) / (200 * Δ)) := by
      rw [hGi]; ring
    rw [he, abs_mul, habs, one_mul]
    exact htE.le
  have htestj : |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) Sj.coord x v - Gj / ℓ| ≤ σs := by
    have he : Gj / ℓ = ρ j / ρ i * ((splitMap Sj y).fst - (splitMap Sj x).fst) / ℓ := by
      rw [hGj, hraw, hraw]
    rw [he]
    exact htS.le
  have hsi := ContinuousLinearMap.saturation_of_test_gain h200 le_rfl he0 htesti hGi1
  have hsj' := ContinuousLinearMap.saturation_of_test_gain h200 hℓ200 he0 htestj hGj2
  exact ⟨hx6, hσc0, div_nonneg he0 h200.le, v, hv, hsj', hsi⟩

theorem slim_edge_derivative_close_of_meeting_ball
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    {θ E a : ℝ} (hΔ : 1 ≤ Δ) (hθ : 0 < θ) (hθ1 : θ < 1) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hβθ : β 1 ≤ θ ^ 2 / 10 ^ 8)
    (hβL : β 1 ≤ 1 / (1000 * (1000000 * Δ))) (hE : E ≤ θ ^ 2 / 10 ^ 8)
    (hσc : σc ≤ θ ^ 2 / 10 ^ 8) (hσs0 : 0 < σs) (hσs : σs ≤ θ ^ 2 / 10 ^ 8)
    {i j : X} (hi : i ∈ L.edgeB.centres) (hjc : j ∈ L.slim.centres)
    (hj : (tsupport (L.slim.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty)
    (ha : a = 1 ∨ a = -1)
    (hER : ∀ x ∈ ball i (600 * Δ * ρ i), |ρ j / ρ i * slimRaw L.slim j x - a * edgeGraphCoordinate L.edgeB i x -
      ρ j / ρ i * slimRaw L.slim j i| < E) :
    ∀ x ∈ ball i (20 * Δ * ρ i), ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
        |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (L.slim.centre j hjc).coord x w -
          a * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w| < θ := by
  intro x hx w hw
  have hσs12 : σs ≤ 1 / 12 := by
    have : θ ^ 2 ≤ 1 := by nlinarith only [hθ, hθ1]
    linarith only [this, hσs]
  obtain ⟨hx6, hσc0, hfrac0, v, hv, hsj', hsi⟩ :=
    slim_edge_saturation_of_meeting_ball L hΔ hΛ hLΛ hβL hσs0 hσs12 hi hjc hj ha hER x hx
  have hx100i : x ∈ ball i (100 * Δ * ρ i) := by
    have hri := hρ i
    have hΔ0 : 0 < Δ := by linarith only [hΔ]
    have hxi : dist x i < 20 * Δ * ρ i := hx
    exact mem_ball.mpr (by linarith only [hxi, mul_pos hΔ0 hri])
  obtain ⟨εs, hεs⟩ : ∃ e : ℝ, e = σc + σs + (7 * β 1 + 2 * E) / (200 * Δ) := ⟨_, rfl⟩
  have hεs0 : 0 ≤ εs := by rw [hεs]; exact add_nonneg (add_nonneg hσc0.le hσs0.le) hfrac0
  have hεθ : εs < θ ^ 2 / 10 ^ 6 := by
    rw [hεs]
    exact slim_eps_budget hθ hσc hσs (slim_frac_budget hΔ hβθ hE)
  have hDj : ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      |((ρ j / ρ i) • mvfderiv 𝓘(ℝ, E3) (L.slim.centre j hjc).coord x) w| ≤
        (1 + εs) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
    intro w
    rw [smul_apply, smul_eq_mul]
    refine ((L.slim.centre j hjc).abs_deriv_le (by linarith only [hσs0]) hx6 w).trans ?_
    gcongr
    linarith only [hεs, hσc0, hfrac0]
  have hDi : ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      |(a • mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x) w| ≤
        (1 + εs) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
    intro w
    have habs : |a| = 1 := by rcases ha with rfl | rfl <;> simp
    rw [smul_apply, smul_eq_mul, abs_mul, habs, one_mul]
    have h := L.edgeB.abs_deriv_le (i := i) (by linarith only [hσc0]) hi hx100i w
    rw [div_self (hρ i).ne', one_mul] at h
    refine h.trans ?_
    gcongr
    linarith only [hεs, hσs0, hfrac0]
  have hsat := DifferentialGeometry.Geometry.Metric.abs_sub_le_of_common_unit_metric g x (c := (ρ i)⁻¹ ^ 2)
    (pow_pos (inv_pos.mpr (hρ i)) 2) ((ρ j / ρ i) • mvfderiv 𝓘(ℝ, E3) (L.slim.centre j hjc).coord x)
    (a • mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x) hεs0 hDj hDi v hv
    (by rw [smul_apply, smul_eq_mul]; linarith only [hsj', hεs, hσc0])
    (by rw [smul_apply, smul_eq_mul]; linarith only [hsi, hεs, hσs0]) w hw
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hsat
  exact hsat.trans_lt (riesz_budget hεs0 hθ hθ1 hεθ)

end Pair

section Row

theorem slim_block_derivative_comparison {Δ β₂ θ : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂)
    (hβ₂1 : β₂ < 1 / 1000000) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 → σc ≤ θ ^ 2 / 10 ^ 8 →
        0 < σs → σs ≤ θ ^ 2 / 10 ^ 8 → ∀ i ∈ L.edgeB.centres, ∀ j (hj : j ∈ L.slim.centres),
          (tsupport (L.slim.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty →
          ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ x ∈ ball i (20 * Δ * ρ i),
            ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
              |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (L.slim.centre j hj).coord x w -
                a * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w| < θ := by
  have hE : (0 : ℝ) < θ ^ 2 / 10 ^ 8 := by positivity
  obtain ⟨Lc, η₃, hLc, hη₃, h3⟩ := raw_alignment_edge hΔ hβ₂ hβ₂1 hE
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  refine ⟨Lc, min η₃ (min (θ ^ 2 / 10 ^ 8) (1 / (1000 * (1000000 * Δ)))), hLc,
    lt_min hη₃ (lt_min hE (by positivity)), ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂ L hb hs hβ1 hLmax hΛ
    hLΛ hμ hτ hσc hσs0 hσs i hi j hj hmeet
  obtain ⟨-, hsl⟩ := h3 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂ L
    (hb.trans (min_le_left _ _)) hs (hβ1.trans (min_le_left _ _)) hLmax hΛ hLΛ hμ hτ i hi
  obtain ⟨a, ha, hER⟩ := hsl j ⟨hj, hmeet⟩
  exact ⟨a, ha, slim_edge_derivative_close_of_meeting_ball L hΔ hθ hθ1 hΛ hLΛ
    (hβ1.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hβ1.trans ((min_le_right _ _).trans (min_le_right _ _))) le_rfl hσc hσs0 hσs hi hj hmeet ha
    hER⟩

end Row

section Pair

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem slim_centre_meeting_ball_scale_and_subset
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) {i j : X}
    (hjc : j ∈ L.slim.centres)
    (hj : (tsupport (L.slim.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty) :
    ρ j / ρ i < 101 / 100 ∧ ball i (20 * Δ * ρ i) ⊆ ball j (10 ^ 6 * Δ * ρ j) := by
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hri := hρ i
  have hrj := hρ j
  have hρL : LipschitzWith (Real.toNNReal Λ) ρ := L.lipschitz_scale
  have hc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ
  obtain ⟨y₀, hy1, hy2⟩ := hj
  have hsl := slim_support L hΔ0 hjc
  have hm : (closedBall j ((910000 * Δ) * ρ j) ∩ ball i ((20 * Δ) * ρ i)).Nonempty :=
    ⟨y₀, hsl.1 hy1, hy2⟩
  have hΛ1 : 250 * (Λ * (20 * Δ)) ≤ 1 := by
    have e : Λ * (20 * Δ) = 1 / 50000 * (1000000 * Δ * Λ) := by ring
    linarith only [e, hLΛ]
  have hΛ2 : 250 * (Λ * (910000 * Δ)) ≤ 1 := by
    have e : Λ * (910000 * Δ) = 91 / 100 * (1000000 * Δ * Λ) := by ring
    linarith only [e, hLΛ]
  obtain ⟨-, hs2, -, h4⟩ := support_meeting_sharp_bounds hρL hri hrj (a := 20 * Δ)
    (c := 910000 * Δ) (by positivity) (by positivity) (by rw [hc]; exact hΛ1)
    (by rw [hc]; exact hΛ2) hm
  refine ⟨hs2, (h4 (20 * Δ) (by positivity)).trans (_root_.Metric.ball_subset_ball ?_)⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [hΔ0]) hrj.le

theorem slim_edge_value_close_of_meeting_ball
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    {θ E a : ℝ} (hΔ : 1 ≤ Δ) (hθ : 0 < θ) (hθ1 : θ < 1) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hE : E ≤ θ ^ 2 / 10 ^ 8) (hμ : μ * Δ < θ / 100)
    (hvs : vs < θ / 100) {i j : X} (hi : i ∈ P.edgeB.centres) (hjc : j ∈ P.slim.centres)
    (hj : (tsupport (P.slim.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty)
    (ha : a = 1 ∨ a = -1)
    (hER : ∀ x ∈ ball i (600 * Δ * ρ i), |ρ j / ρ i * slimRaw P.slim j x - a * edgeGraphCoordinate P.edgeB i x -
      ρ j / ρ i * slimRaw P.slim j i| < E) :
    ∀ x ∈ ball i (20 * Δ * ρ i),
      |ρ j / ρ i * (P.slim.centre j hjc).coord x -
        (a * P.edgeB.coord i x + ρ j / ρ i * slimRaw P.slim j i)| < θ := by
  intro x hx
  obtain ⟨hs2, hsub⟩ := slim_centre_meeting_ball_scale_and_subset P.toLocalChartFamilyWithEdgeFamilyOn hΔ hΛ hLΛ hjc hj
  have hri := hρ i
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hxi : dist x i < 20 * Δ * ρ i := hx
  have hΔρi : 0 < Δ * ρ i := mul_pos hΔ0 hri
  have hx100i : x ∈ ball i (100 * Δ * ρ i) := mem_ball.mpr (by linarith only [hxi, hΔρi])
  have hx600 : x ∈ ball i (600 * Δ * ρ i) := mem_ball.mpr (by linarith only [hxi, hΔρi])
  exact slim_value_arith (div_pos (hρ j) hri) hs2 ha
    (P.slim_value_sgpRaw hjc (hsub hx)) (P.edgeB.value hi hx100i) (hER x hx600) hθ hθ1 hE hμ
    hvs

end Pair

section Row

theorem exists_signed_edge_slim_comparison {Δ β₂ θ : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 → σc ≤ θ ^ 2 / 10 ^ 8 →
        μ * Δ < θ / 100 → 0 < σs → σs ≤ θ ^ 2 / 10 ^ 8 → vs < θ / 100 → ∀ i ∈ P.edgeB.centres,
          (∀ j ∈ edgeComparisonList P.toLocalChartFamilyWithEdgeFamilyOn i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (20 * Δ * ρ i),
              |ρ j / ρ i * P.edgeB.coord j x -
                  (a * P.edgeB.coord i x + ρ j / ρ i * edgeGraphCoordinate P.edgeB j i)| < θ ∧
                ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                  |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord j) x w -
                    a * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x w| < θ) ∧
          ∀ j (hj : j ∈ P.slim.centres),
            (tsupport (P.slim.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty →
            ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ x ∈ ball i (20 * Δ * ρ i),
              |ρ j / ρ i * (P.slim.centre j hj).coord x -
                  (a * P.edgeB.coord i x + ρ j / ρ i * slimRaw P.slim j i)| < θ ∧
                ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                  |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord x w -
                    a * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) x w| < θ := by
  have hE : (0 : ℝ) < θ ^ 2 / 10 ^ 8 := by positivity
  obtain ⟨Lc, η₃, hLc, hη₃, h3⟩ := raw_alignment_edge hΔ hβ₂ hβ₂1 hE
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  refine ⟨Lc, min η₃ (min (θ ^ 2 / 10 ^ 8) (1 / (1000 * (1000000 * Δ)))), hLc,
    lt_min hη₃ (lt_min hE (by positivity)), ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P hb hs
    hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs i hi
  obtain ⟨he, hsl⟩ := h3 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂
    P.toLocalChartFamilyWithEdgeFamilyOn (hb.trans (min_le_left _ _)) hs (hβ1.trans (min_le_left _ _)) hLmax hΛ
    hLΛ hμ hτ i hi
  refine ⟨fun j hj => ?_, fun j hj hmeet => ?_⟩
  · obtain ⟨a, ha, hER⟩ := he j hj
    exact ⟨a, ha, edge_affine_comparison_pair P.toLocalChartFamilyWithEdgeFamilyOn hΔ hθ hθ1 hΛ hLΛ hμ hτ
      (hb.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hb.trans ((min_le_right _ _).trans (min_le_right _ _))) le_rfl hσc hμΔ hi hj ha hER⟩
  · obtain ⟨a, ha, hER⟩ := hsl j ⟨hj, hmeet⟩
    have hval := slim_edge_value_close_of_meeting_ball P hΔ hθ hθ1 hΛ hLΛ le_rfl hμΔ hvs hi hj hmeet ha hER
    have hder := slim_edge_derivative_close_of_meeting_ball P.toLocalChartFamilyWithEdgeFamilyOn hΔ hθ hθ1 hΛ hLΛ
      (hβ1.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hβ1.trans ((min_le_right _ _).trans (min_le_right _ _))) le_rfl hσc hσs0 hσs hi hj hmeet
      ha hER
    exact ⟨a, ha, fun x hx => ⟨hval x hx, hder x hx⟩⟩

end Row

theorem slim_edge_value_derivative_close_at_centre {Δ β₂ θ : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂)
    (hβ₂1 : β₂ < 1 / 1000000) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 → σc ≤ θ ^ 2 / 10 ^ 8 →
        μ * Δ < θ / 100 → 0 < σs → σs ≤ θ ^ 2 / 10 ^ 8 → vs < θ / 100 → ∀ i ∈ P.edgeB.centres,
          ∀ j (hj : j ∈ P.slim.centres),
            (tsupport (P.slim.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty →
            ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
              |ρ j / ρ i * (P.slim.centre j hj).coord i -
                  (a * P.edgeB.coord i i + ρ j / ρ i * slimRaw P.slim j i)| < θ ∧
                ∀ w : TangentSpace 𝓘(ℝ, E3) i, (ρ i)⁻¹ ^ 2 * g.inner i w w = 1 →
                  |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj).coord i w -
                    a * mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord i) i w| < θ := by
  obtain ⟨Lc, η₀, hLc, hη₀, h⟩ := exists_signed_edge_slim_comparison hΔ hβ₂ hβ₂1 hθ hθ1
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P hb hs
    hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs i hi j hj hmeet
  obtain ⟨-, hsl⟩ := h X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P
    hb hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs i hi
  obtain ⟨a, ha, hEC⟩ := hsl j hj hmeet
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hri := hρ i
  exact ⟨a, ha, hEC i (mem_ball_self (by positivity))⟩

end DifferentialGeometry.Geometry.Collapse
