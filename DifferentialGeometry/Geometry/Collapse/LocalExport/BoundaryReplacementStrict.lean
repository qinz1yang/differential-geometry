import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementWitnessBCF2KApplications

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem bcf02_replacement_constants_BCF2K {Δ : ℝ} (hΔ : 2 ≤ Δ) :
    Δ + 101 / 100 ≤ 2 * Δ ∧ 1001 / 1000 * (Δ + 101 / 100) + 31 / 1000 * Δ < 2 * Δ :=
  ⟨by linarith only [hΔ], by linarith only [hΔ]⟩

theorem bcf02_register_delta_BCF2K {β₂ Δ : ℝ} (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 100)
    (hΔ : 100 / β₂ < Δ) : 2 ≤ Δ := by
  have h : 10000 < 100 / β₂ := by
    rw [lt_div_iff₀ hβ₂]
    linarith only [hβ₂1]
  linarith only [h, hΔ]

theorem bcf02_replacement_core_BCF2K {X : Type} [PseudoMetricSpace X] {ρ : X → ℝ}
    (hρ : ∀ p, 0 < ρ p) {Λ Δ σc : ℝ} (hlip : LipschitzWith (Real.toNNReal Λ) ρ) (hΔ : 1 ≤ Δ)
    (hΛ : 0 ≤ Λ) (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    {ηi ηj ζj t : X → ℝ} {i j : X} (hself : ηj j = 0)
    (hηlip : ∀ y z, |ηj y - ηj z| ≤ max (1 + σc) 0 / ρ j * dist y z)
    (hplat : ∀ x ∈ ball j (100 * Δ * ρ j), |ηj x| ≤ 8 * Δ → t x / ρ x ≤ 8 * Δ → ζj x = 1)
    {q q' : X} (hq'i : dist q' i < 41 / 10 * Δ * ρ i) (hqq' : dist q q' < 42 / 10 * Δ * ρ i)
    (hη' : |ηi q' - ηi q| < Δ / 100) (ht' : t q' / ρ q' < Δ / 100)
    (htq : t q / ρ q ≤ 401 / 100 * Δ) {R : ℝ} (hR : R ≤ 2 * Δ) (hq'j : dist q' j < R * ρ j) :
    ζj q' = 1 ∧ q' ∈ ball i (20 * Δ * ρ i) ∧
      ∀ a θ c : ℝ, (a = 1 ∨ a = -1) → θ ≤ 1 / 100 →
        (∀ x ∈ ball i (20 * Δ * ρ i), |ρ j / ρ i * ηj x - (a * ηi x + c)| < θ) →
        dist q j < 7 * Δ * ρ j ∧ |ηj q| < 1001 / 1000 * R + 31 / 1000 * Δ ∧ ζj q = 1 := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hri := hρ i
  have hrj := hρ j
  have hκ : Δ * Λ ≤ 1 / 10 ^ 10 := by linarith only [hlam]
  have hq'j2 : dist q' j < 2 * Δ * ρ j := by
    exact lt_of_lt_of_le hq'j (mul_le_mul_of_nonneg_right hR hrj.le)
  have hij : dist i j < 41 / 10 * Δ * ρ i + 2 * Δ * ρ j := by
    have h := dist_triangle i q' j
    rw [dist_comm i q'] at h
    linarith only [h, hq'i, hq'j2]
  have hρij : |ρ j - ρ i| ≤ 41 / 10 * (Δ * Λ) * ρ i + 2 * (Δ * Λ) * ρ j := by
    have h1 := hlip.dist_le_mul j i
    rw [Real.coe_toNNReal _ hΛ, Real.dist_eq, dist_comm] at h1
    have h2 : Λ * dist i j ≤ Λ * (41 / 10 * Δ * ρ i + 2 * Δ * ρ j) :=
      mul_le_mul_of_nonneg_left hij.le hΛ
    linarith only [h1, h2]
  have hκi : (Δ * Λ) * ρ i ≤ 1 / 10 ^ 10 * ρ i := mul_le_mul_of_nonneg_right hκ hri.le
  have hκj : (Δ * Λ) * ρ j ≤ 1 / 10 ^ 10 * ρ j := mul_le_mul_of_nonneg_right hκ hrj.le
  have hr1 : 99 / 100 * ρ i ≤ ρ j := by
    linarith only [(abs_le.mp hρij).1, hκi, hκj, hri]
  have hlip' := hηlip q' j
  rw [hself, sub_zero] at hlip'
  have hmax : max (1 + σc) 0 ≤ 1001 / 1000 := max_le (by linarith only [hσc]) (by norm_num)
  have hcq' : |ηj q'| < 1001 / 1000 * R := by
    have h1 : max (1 + σc) 0 / ρ j * dist q' j ≤ 1001 / 1000 / ρ j * dist q' j :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmax hrj.le) dist_nonneg
    have h2 : 1001 / 1000 / ρ j * dist q' j < 1001 / 1000 / ρ j * (R * ρ j) :=
      mul_lt_mul_of_pos_left hq'j (by positivity)
    have h3 : 1001 / 1000 / ρ j * (R * ρ j) = 1001 / 1000 * R := by
      field_simp
    linarith only [hlip', h1, h2, h3]
  have hDj : 0 < Δ * ρ j := mul_pos hΔ0 hrj
  have hDi : 0 < Δ * ρ i := mul_pos hΔ0 hri
  have hq'jB : q' ∈ ball j (100 * Δ * ρ j) := by
    rw [mem_ball]
    linarith only [hq'j2, hDj]
  have hζq' : ζj q' = 1 := hplat q' hq'jB
    (by linarith only [hcq', hR, hΔ]) (by linarith only [ht', hΔ])
  have hq'D : q' ∈ ball i (20 * Δ * ρ i) := by
    rw [mem_ball]
    linarith only [hq'i, hDi]
  refine ⟨hζq', hq'D, fun a θ c ha hθ hEC => ?_⟩
  have hqD : q ∈ ball i (20 * Δ * ρ i) := by
    rw [mem_ball]
    have h := dist_triangle q q' i
    linarith only [h, hqq', hq'i, hDi]
  have h1 := hEC q hqD
  have h2 := hEC q' hq'D
  set sj := ρ j / ρ i with hsj
  have hsj99 : 99 / 100 ≤ sj := by
    rw [hsj, le_div_iff₀ hri]
    exact hr1
  have hdiff : sj * |ηj q - ηj q'| < 3 / 100 * Δ := by
    have hai : |a * ηi q - a * ηi q'| < Δ / 100 := by
      rcases ha with rfl | rfl
      · rw [one_mul, one_mul, abs_sub_comm]
        exact hη'
      · have he : -1 * ηi q - -1 * ηi q' = ηi q' - ηi q := by ring
        rw [he]
        exact hη'
    have hs0 : 0 ≤ sj := by linarith only [hsj99]
    rw [← abs_of_nonneg hs0, ← abs_mul, mul_sub]
    have h3 := abs_sub_le (sj * ηj q) (a * ηi q + c) (sj * ηj q')
    have h4 := abs_sub_le (a * ηi q + c) (a * ηi q' + c) (sj * ηj q')
    have h5 : (a * ηi q + c) - (a * ηi q' + c) = a * ηi q - a * ηi q' := by ring
    rw [h5] at h4
    rw [abs_sub_comm (a * ηi q' + c)] at h4
    linarith only [h3, h4, h1, h2, hai, hθ, hΔ]
  have hdiff' : |ηj q - ηj q'| < 31 / 1000 * Δ := by
    have h3 : 99 / 100 * |ηj q - ηj q'| ≤ sj * |ηj q - ηj q'| :=
      mul_le_mul_of_nonneg_right hsj99 (abs_nonneg _)
    linarith only [h3, hdiff, hΔ]
  have hcq : |ηj q| < 1001 / 1000 * R + 31 / 1000 * Δ := by
    have h3 := abs_sub_abs_le_abs_sub (ηj q) (ηj q')
    linarith only [h3, hcq', hdiff']
  have hqj : dist q j < 7 * Δ * ρ j := by
    have h3 := dist_triangle q q' j
    have h4 : 99 / 100 * (Δ * ρ i) ≤ Δ * ρ j := by
      have h := mul_le_mul_of_nonneg_left hr1 hΔ0.le
      linarith only [h]
    linarith only [h3, h4, hqq', hq'j2, hDj]
  have hqjB : q ∈ ball j (100 * Δ * ρ j) := by
    rw [mem_ball]
    linarith only [hqj, hDj]
  exact ⟨hqj, hcq, hplat q hqjB (by linarith only [hcq, hR, hΔ])
    (by linarith only [htq, hΔ])⟩

theorem bcf02_strict_marker_core_BCF2K {Δ c₃ R ρq η ζ w : ℝ} (hR : 0 < R) (hρq : 0 < ρq)
    (hρ : ρq ≤ 2 * R) (hc₃ : c₃ ≤ Δ / 2) (hη : |η| < 2 * Δ) (hζ : ζ = 1)
    (herr : |w - R * (η * ζ)| < c₃ * ρq) : |w| / R < 3 * Δ := by
  rw [hζ, mul_one] at herr
  have hc0 : 0 < c₃ := by
    have h0 := (abs_nonneg _).trans_lt herr
    by_contra hc
    push Not at hc
    exact h0.not_ge (mul_nonpos_of_nonpos_of_nonneg hc hρq.le)
  have hw : |w| < R * |η| + c₃ * ρq := by
    have h1 := abs_sub_abs_le_abs_sub w (R * η)
    rw [abs_mul, abs_of_pos hR] at h1
    linarith only [h1, herr]
  have h2 : R * |η| < R * (2 * Δ) := mul_lt_mul_of_pos_left hη hR
  have h3 : c₃ * ρq ≤ Δ / 2 * (2 * R) := mul_le_mul hc₃ hρ hρq.le (le_trans hc0.le hc₃)
  rw [div_lt_iff₀ hR]
  linarith only [hw, h2, h3]

section Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem EdgeFamilyOn.cutoff_eq_one_of_le_BCF2K
    (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) (hΔ : 0 < Δ) {j : X}
    (hj : j ∈ F.centres) {x : X} (hx : x ∈ ball j (100 * Δ * ρ j))
    (hη : |F.coord_BAUGA j x| ≤ 8 * Δ) (hF : F.smoothing x / ρ x ≤ 8 * Δ) :
    F.cutoff_BAUGA j x = 1 := by
  rw [F.cutoff_eq_formula_BAUGA hj hx]
  have hh : edgeHeightProfile (F.smoothing x / ρ x / Δ) = 1 := by
    refine descendingIntervalProfile_one (by norm_num) ?_
    rw [div_le_iff₀ hΔ]
    exact hF
  have hcp : edgeCoordinateProfile (F.coord_BAUGA j x / Δ) = 1 := by
    refine (edgeProfiles_plateaus (x := F.coord_BAUGA j x / Δ)).1 ⟨?_, ?_⟩
    · rw [le_div_iff₀ hΔ]
      linarith only [(abs_le.mp hη).1]
    · rw [div_le_iff₀ hΔ]
      exact (abs_le.mp hη).2
  rw [hh, hcp, mul_one]

theorem LocalPacketsOnB.bcf02_replacement_of_comparison_BCF2K
    (F : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    {i : X} {q q' : X} (hq'i : dist q' i < 41 / 10 * Δ * ρ i)
    (hqq' : dist q q' < 42 / 10 * Δ * ρ i)
    (hη' : |F.edgeB.coord_BAUGA i q' - F.edgeB.coord_BAUGA i q| < Δ / 100)
    (ht' : F.edgeB.smoothing q' / ρ q' < Δ / 100)
    (htq : F.edgeB.smoothing q / ρ q ≤ 401 / 100 * Δ)
    {R : ℝ} (hR : R ≤ 2 * Δ) {j : X} (hj : j ∈ F.edgeB.centres) (hq'j : dist q' j < R * ρ j) :
    F.edgeB.cutoff_BAUGA j q' = 1 ∧ q' ∈ ball i (20 * Δ * ρ i) ∧
      ∀ a θ c : ℝ, (a = 1 ∨ a = -1) → θ ≤ 1 / 100 →
        (∀ x ∈ ball i (20 * Δ * ρ i),
          |ρ j / ρ i * F.edgeB.coord_BAUGA j x - (a * F.edgeB.coord_BAUGA i x + c)| < θ) →
        dist q j < 7 * Δ * ρ j ∧ |F.edgeB.coord_BAUGA j q| < 1001 / 1000 * R + 31 / 1000 * Δ ∧
          F.edgeB.cutoff_BAUGA j q = 1 :=
  bcf02_replacement_core_BCF2K hρ F.lipschitz_scale hΔ hΛ hlam hσc
    (F.edgeB.coord_self_BCF2K hj) (F.edgeB.coord_lipschitz_BCF2K hj)
    (fun x hx hη ht => F.edgeB.cutoff_eq_one_of_le_BCF2K
      (lt_of_lt_of_le zero_lt_one hΔ) hj hx hη ht)
    hq'i hqq' hη' ht' htq hR hq'j

theorem LocalPacketsOnB.bcf02_strict_marker_BCF2K
    (F : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) {Y : Type} (E : X → Y) (π₂ : Y → Y) (u v : X → Y → ℝ) {c₃ : ℝ}
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8) (hc₃ : c₃ ≤ Δ / 2)
    (hERR : ∀ j ∈ F.edgeB.centres, ∀ x, |u j (π₂ (E x)) -
      ρ j * (F.edgeB.coord_BAUGA j x * F.edgeB.cutoff_BAUGA j x)| < c₃ * ρ x)
    (hFM : ∀ j ∈ F.edgeB.centres, ∀ x, dist x j < 100 * Δ * ρ j →
      |F.edgeB.coord_BAUGA j x| < 6 * Δ → F.edgeB.smoothing x / ρ x < 6 * Δ →
        v j (π₂ (E x)) = ρ j)
    {j q : X} (hj : j ∈ F.edgeB.centres) (hqj : dist q j < 7 * Δ * ρ j)
    (hηq : |F.edgeB.coord_BAUGA j q| < 2 * Δ) (hζq : F.edgeB.cutoff_BAUGA j q = 1)
    (htq : F.edgeB.smoothing q / ρ q ≤ 401 / 100 * Δ) :
    v j (π₂ (E q)) = ρ j ∧ |u j (π₂ (E q))| / ρ j < 3 * Δ := by
  have hrj := hρ j
  have hDj : 0 < Δ * ρ j := mul_pos hΔ hrj
  refine ⟨hFM j hj q (by linarith only [hqj, hDj])
    (by linarith only [hηq, hΔ]) (by linarith only [htq, hΔ]), ?_⟩
  have hρq : ρ q ≤ 2 * ρ j := by
    have h1 := F.lipschitz_scale.dist_le_mul q j
    rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at h1
    have h2 : Λ * dist q j ≤ Λ * (7 * Δ * ρ j) := mul_le_mul_of_nonneg_left hqj.le hΛ
    have h3 : Δ * Λ * ρ j ≤ 1 / 10 ^ 10 * ρ j :=
      mul_le_mul_of_nonneg_right (by linarith only [hlam]) hrj.le
    have h4 : Λ * (7 * Δ * ρ j) = 7 * (Δ * Λ * ρ j) := by ring
    linarith only [(abs_le.mp h1).2, h2, h3, h4, hrj]
  exact bcf02_strict_marker_core_BCF2K hrj (hρ q) hρq hc₃ hηq hζq (hERR j hj q)

end Generic

section Carrier

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

theorem LocalPacketsOnBFRZ.bcf02_strict_replacement_of_comparison_BCF2K (W : CompactCarrier.{0})
    [ConnectedSpace W.Carrier] (g : SmoothRiemannianMetric W.model W.Carrier)
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ}
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz c₃ : ℝ}
    (hΔ : 2 ≤ Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000) (hn : 1140 * Δ ≤ 35 * n)
    (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100) (hb : b < 1 / 1000000)
    (hs : s < 1 / 1000000) (hβ2 : β 2 < 1 / 1000000) (hc₃ : c₃ ≤ Δ / 2)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3) :
    letI := inducedMetricSpace ĝ
    ∀ [CompleteSpace (W.pieceInterior ⊤)]
      (F : LocalPacketsOnBFRZ (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
        (fun x => ρ x) (fun x => hρ x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} oM)
      {Y : Type} (E : W.pieceInterior ⊤ → Y) (π₂ : Y → Y) (u v : W.pieceInterior ⊤ → Y → ℝ),
      (∀ j ∈ F.edgeB.centres, ∀ x, |u j (π₂ (E x)) -
        ρ j * (F.edgeB.coord_BAUGA j x * F.edgeB.cutoff_BAUGA j x)| < c₃ * ρ x) →
      (∀ j ∈ F.edgeB.centres, ∀ x, dist x j < 100 * Δ * ρ j →
        |F.edgeB.coord_BAUGA j x| < 6 * Δ → F.edgeB.smoothing x / ρ x < 6 * Δ →
          v j (π₂ (E x)) = ρ j) →
      ∀ i : W.pieceInterior ⊤, i ∈ F.edgeB.centres →
      ∀ q : W.pieceInterior ⊤, dist q i < 100 * Δ * ρ i →
        |F.edgeB.coord_BAUGA i q| ≤ 401 / 100 * Δ →
        F.edgeB.smoothing q / ρ q ≤ 401 / 100 * Δ →
        ENNReal.ofReal 35 ≤ distanceToBoundary W g q →
        (letI := F.instMetricN; letI := F.instChartedN; letI := F.instMetricC
          ∀ z (hz : z ∈ F.zero.centres), 38 / 100 * (F.zero.zero z hz).radius ≤ dist q z) →
        (∀ k (hk : k ∈ F.slim.centres), dist q k < 9 * Δ * ρ k →
          10 * Δ ≤ |(F.slim.centre k hk).coord_BCG2 q|) →
        ∃ j ∈ F.edgeB.centres, ∃ q' : W.pieceInterior ⊤, F.edgeB.cutoff_BAUGA j q' = 1 ∧
          q' ∈ ball i (20 * Δ * ρ i) ∧
          ∀ a θ c : ℝ, (a = 1 ∨ a = -1) → θ ≤ 1 / 100 →
            (∀ x ∈ ball i (20 * Δ * ρ i),
              |ρ j / ρ i * F.edgeB.coord_BAUGA j x - (a * F.edgeB.coord_BAUGA i x + c)| < θ) →
            |F.edgeB.coord_BAUGA j q| < 2 * Δ ∧ F.edgeB.cutoff_BAUGA j q = 1 ∧
              v j (π₂ (E q)) = ρ j ∧ |u j (π₂ (E q))| / ρ j < 3 * Δ := by
  let _ : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro _ F Y E π₂ u v hERR hFM i hi q hq hηq htq hq35 hZ hS
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hΔ
  obtain ⟨-, -, q', a, -, hq'i, hqq', hcoord, htq', -, hq'a, -, j, hj, haj⟩ :=
    F.bcf02_steps_one_three_BCF2K W g ĝ hle ρ hρ hbcp hΔ hΛ hμ hτ hlam hn hT hσs
      hσs1 hb hs hβ2 oM i hi q hq hηq htq hq35 hZ hS
  have hrj := hρ j
  have hρa : ρ a ≤ 101 / 100 * ρ j := by
    have h1 := F.lipschitz_scale.dist_le_mul a j
    rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at h1
    have h2 : Λ * dist a j ≤ Λ * (Δ * ρ j) := mul_le_mul_of_nonneg_left haj.le hΛ
    have h3 : Δ * Λ * ρ j ≤ 1 / 10 ^ 10 * ρ j :=
      mul_le_mul_of_nonneg_right (by linarith only [hlam]) hrj.le
    have h4 : Λ * (Δ * ρ j) = Δ * Λ * ρ j := by ring
    linarith only [(abs_le.mp h1).2, h2, h3, h4, hrj]
  have hq'j : dist q' j < (Δ + 101 / 100) * ρ j := by
    have h := dist_triangle q' a j
    have he : (Δ + 101 / 100) * ρ j = Δ * ρ j + 101 / 100 * ρ j := by ring
    rw [he]
    linarith only [h, hq'a, haj, hρa]
  obtain ⟨hR, hR2⟩ := bcf02_replacement_constants_BCF2K hΔ
  obtain ⟨hζq', hq'D, hrep⟩ := F.toLocalPacketsOnB.bcf02_replacement_of_comparison_BCF2K
    (le_trans (by norm_num : (1 : ℝ) ≤ 2) hΔ) hΛ hlam hσc hq'i hqq' hcoord htq' htq hR hj hq'j
  refine ⟨j, hj, q', hζq', hq'D, fun a' θ c ha' hθ hEC => ?_⟩
  obtain ⟨hqj, hηj, hζj⟩ := hrep a' θ c ha' hθ hEC
  have hη2 : |F.edgeB.coord_BAUGA j q| < 2 * Δ := lt_trans hηj hR2
  obtain ⟨hv, hu⟩ := F.toLocalPacketsOnB.bcf02_strict_marker_BCF2K E π₂ u v hΔ0 hΛ hlam hc₃
    hERR hFM hj hqj hη2 hζj htq
  exact ⟨hη2, hζj, hv, hu⟩

end Carrier

end DifferentialGeometry.Geometry.Collapse
