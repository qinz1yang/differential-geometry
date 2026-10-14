import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL84Glue_O12

/-!
# CH12-O22 G5: KL84.2 ⇒ `hG2`, glue with an existential traced-region radius `κ₀ r0`

Same as `hG2_of_kl82_v3_O22` but `hG2c` only provides some radius factor `κ₀ > 0` (in the ∃-list)
instead of the fixed `1/40`; it accepts every fixed-radius form (`r0/8`, `r0/40`, …) and the
radius `κ₀ r0` with `κ₀` depending on the canonical-neighbourhood constants that the spatial
route to Sub86.3 produces.  Glue constants: `κ := min κ₀ (min τ₂ (1/(K+1)))`, `σ κ ≤ κ₀/2`.
-/

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.VolumeComparison DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace GC.LongTime.Ch12

universe u

private theorem kappa_scale_estimates_O22 {κ K τ₂ : ℝ}
    (hκ : 0 < κ) (hK : 0 < K) (hκτ₂ : κ ≤ τ₂) (hκK1 : κ ≤ 1 / (K + 1)) :
    κ * K ≤ 1 ∧ κ ≤ 1 ∧ κ ^ 2 * K ≤ 1 ∧ κ ^ 2 ≤ τ₂ ∧ κ ^ 2 ≤ 1 := by
  have hκK : κ * K ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hκK1 (by linarith only [hK] : (0 : ℝ) ≤ K + 1)
    rw [one_div, inv_mul_cancel₀ (by linarith only [hK] : (K + 1) ≠ 0)] at h1
    have h2 := mul_le_mul_of_nonneg_left (by linarith only : K ≤ K + 1) hκ.le
    linarith only [h1, h2]
  have hκ1 : κ ≤ 1 := by
    have h1 : 1 / (K + 1) ≤ 1 := by rw [div_le_one (by linarith only [hK])]; linarith only [hK]
    exact hκK1.trans h1
  have hκ2K : κ ^ 2 * K ≤ 1 := by
    calc κ ^ 2 * K = κ * (κ * K) := by ring
      _ ≤ κ * 1 := mul_le_mul_of_nonneg_left hκK hκ.le
      _ ≤ 1 := by simpa only [mul_one] using hκ1
  have hκ2τ : κ ^ 2 ≤ τ₂ := by
    calc κ ^ 2 = κ * κ := sq κ
      _ ≤ 1 * κ := mul_le_mul_of_nonneg_right hκ1 hκ.le
      _ ≤ τ₂ := by simpa only [one_mul] using hκτ₂
  have hκ2 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ.le hκ1
  exact ⟨hκK, hκ1, hκ2K, hκ2τ, hκ2⟩

private theorem sigma_scale_estimates_O22 {σ κ κ₀ K m τ₂ : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (hK : 0 < K) (hσ4 : σ ≤ 1 / 4)
    (hσm : σ ≤ m / 4) (hκκ₀ : κ ≤ κ₀) (hκ1 : κ ≤ 1)
    (hκ2K : κ ^ 2 * K ≤ 1) (hκ2τ : κ ^ 2 ≤ τ₂) :
    σ ≤ 1 / 2 ∧ σ ^ 2 ≤ m / 8 ∧ σ ^ 2 ≤ 1 / 4 ∧ σ * κ ≤ κ₀ / 2 ∧
      σ * κ ≤ 1 / 2 ∧ σ ^ 2 * κ ^ 2 ≤ τ₂ ∧ 3 * σ ^ 2 * (κ ^ 2 * K) ≤ 1 := by
  have hσ2 : σ ≤ 1 / 2 := by linarith only [hσ4]
  have hσ2m : σ ^ 2 ≤ m / 8 := by
    calc σ ^ 2 = σ * σ := sq σ
      _ ≤ (1 / 2) * σ := mul_le_mul_of_nonneg_right hσ2 hσ.le
      _ ≤ m / 8 := by linarith only [hσm]
  have hσsq : σ ^ 2 ≤ 1 / 4 := by
    calc σ ^ 2 = σ * σ := sq σ
      _ ≤ (1 / 2) * (1 / 2) := mul_le_mul hσ2 hσ2 hσ.le (by norm_num)
      _ = 1 / 4 := by norm_num
  have hσκ : σ * κ ≤ κ₀ / 2 := by
    have := mul_le_mul hσ2 hκκ₀ hκ.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [this]
  have hσκ1 : σ * κ ≤ 1 / 2 := by
    have := mul_le_mul hσ2 hκ1 hκ.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [this]
  have hσκτ : σ ^ 2 * κ ^ 2 ≤ τ₂ := by
    have := mul_le_mul_of_nonneg_right hσsq (sq_nonneg κ)
    linarith only [this, hκ2τ, sq_nonneg κ]
  have h3σκK : 3 * σ ^ 2 * (κ ^ 2 * K) ≤ 1 := by
    have := mul_le_mul hσsq hκ2K (by positivity) (by norm_num)
    linarith only [this]
  exact ⟨hσ2, hσ2m, hσsq, hσκ, hσκ1, hσκτ, h3σκK⟩

private theorem scaled_inverse_square_mul_square_O22 (K κ x : ℝ) (hx : x ≠ 0) :
    K * (x ^ 2)⁻¹ * (κ * x) ^ 2 = κ ^ 2 * K := by
  rw [mul_pow]
  calc K * (x ^ 2)⁻¹ * (κ ^ 2 * x ^ 2) = κ ^ 2 * K * ((x ^ 2)⁻¹ * x ^ 2) := by ring
    _ = κ ^ 2 * K := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hx), mul_one]

private theorem sqrt_three_scaled_inverse_square_O22 (K σ κ x : ℝ) (hx : x ≠ 0) :
    K * (x ^ 2)⁻¹ * (Real.sqrt 3 * (σ * κ * x)) ^ 2 =
      3 * σ ^ 2 * (κ ^ 2 * K) := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  calc K * (x ^ 2)⁻¹ * (3 * (σ * κ * x) ^ 2) =
        3 * (K * (x ^ 2)⁻¹ * ((σ * κ) * x) ^ 2) := by ring
    _ = 3 * ((σ * κ) ^ 2 * K) := by
      rw [scaled_inverse_square_mul_square_O22 K (σ * κ) x hx]
    _ = 3 * σ ^ 2 * (κ ^ 2 * K) := by ring

private theorem sub_div_mul_square_eq_O22 (t v x : ℝ) (hx : x ≠ 0) :
    v = t - (t - v) / x ^ 2 * x ^ 2 := by
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hx)]
  ring

/-- KL84.2 in the exact `hG2` shape of `W2_of_G2_CX2`, from KL82.1 (`hKL82`, `[FROZEN v2]
CH12-O11` shape), the slice pinching input `hpinchS` (`hpinchS_O16`) and KL Lemma 86.2 in
traced-family form with radius `κ₀ * r0`, `κ₀` existential (`[FROZEN] CH12-O22 G5`). -/
theorem hG2_of_kl82_kappa_O22 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (_hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hKL82 : ∀ w : ℝ, 0 < w → ∃ τ₀ K₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < K₀ ∧
      ∀ (H : ObservedHistory.{u}) (top : Icc (0 : ℝ) H.horizon) (x0 : (H.stageAt top).Carrier)
        (r0 τ K : ℝ) (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ top)
        (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
          (H.activeStage_mono hat) x0) {Phi : ℝ → ℝ},
        Perelman.AdmissiblePinchingFunction Phi →
        (∀ v : Icc (0 : ℝ) H.horizon, v ≤ top → ∀ x,
          curvatureOperatorLowerBoundAt (H.stageMetric (H.activeStage v) v) x
            (metricAlgebraicCurvatureTensorAt (H.stageMetric (H.activeStage v) v) x)
            (Phi (metricScalarAt (H.stageMetric (H.activeStage v) v) x))) →
        0 < r0 → 0 < τ → τ ≤ τ₀ → (a : ℝ) = top - τ * r0 ^ 2 →
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
          ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
              (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
            ∃ A : BackwardPointTrace H (H.activeStage a) (H.activeStage v)
                (H.activeStage_mono hav) q, A.isRmBoundedBy (hat := hav) K) →
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
          ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
              (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
            SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) q (-(r0 ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r0 ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage top) top) x0 r0 →
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
          (top : ℝ) - 3 / 4 * τ * r0 ^ 2 ≤ v →
          ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
              (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
              (r0 / 4),
            metricScalarAt (H.stageMetric (H.activeStage v) v) q ≤ K₀ * τ⁻¹ * (r0 ^ 2)⁻¹) ∧
        ENNReal.ofReal (w * (r0 / 4) ^ 3 / 10) ≤
          ballVolume (H.stageMetric (H.activeStage a) a)
            (X.point (H.activeStage a) le_rfl (H.activeStage_mono hat)) (r0 / 4))
    (hpinchS : ∃ Phi : ℝ → ℝ, Perelman.AdmissiblePinchingFunction Phi ∧
      ∀ s : RegularSlice F.observation, ∀ v : Icc (0 : ℝ) s.history.horizon, v ≤ sliceTop_S8 s →
        ∀ x, curvatureOperatorLowerBoundAt (s.history.stageMetric (s.history.activeStage v) v) x
          (metricAlgebraicCurvatureTensorAt (s.history.stageMetric (s.history.activeStage v) v) x)
          (Phi (metricScalarAt (s.history.stageMetric (s.history.activeStage v) v) x)))
    (hG2c : ∃ ε C₁ K τ₁ τ₂ κ₀ b T : ℝ, 0 < ε ∧ 1 ≤ C₁ ∧ 0 < K ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ 0 < κ₀ ∧
      0 < b ∧ 0 < T ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (x0 : (s.history.stageAt (sliceTop_S8 s)).Carrier) (r0 : ℝ), 0 < r0 →
        r0 ≤ b * Real.sqrt s.time →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, C₁ * (Hp.records n i).nominalRadius h ≤ r0) →
        (∀ q ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time) x0 r0,
          SectionalBoundedBelowAt
            (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time)
            q (-(r0 ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time) x0 r0,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              ballVolume (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time)
                z ρ) →
        ∃ (a : Icc (0 : ℝ) s.history.horizon) (hat : a ≤ sliceTop_S8 s)
          (X : BackwardPointTrace s.history (s.history.activeStage a)
            (s.history.activeStage (sliceTop_S8 s)) (s.history.activeStage_mono hat) x0),
          (a : ℝ) = s.time - τ₁ * r0 ^ 2 ∧
          ∀ (u : Icc (0 : ℝ) s.history.horizon) (hau : a ≤ u) (hut : u ≤ sliceTop_S8 s),
            s.history.isTracedRegion u
              (X.point (s.history.activeStage u) (s.history.activeStage_mono hau)
                (s.history.activeStage_mono hut))
              (κ₀ * r0) (τ₂ * r0 ^ 2) (K * (r0 ^ 2)⁻¹)) :
    ∀ w : ℝ, 0 < w → ∃ a c c₁ Λ₀ b₀ T₀ : ℝ,
      0 < a ∧ 2 * a ^ 2 < c ∧ 0 < c₁ ∧ 1 ≤ Λ₀ ∧ 0 < b₀ ∧ 0 < T₀ ∧
      ∀ s : RegularSlice F.observation, T₀ ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop_S8 s)).Carrier) (r : ℝ), 0 < r →
        r ≤ b₀ * Real.sqrt s.time →
        (∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time) p r,
          SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time)
            q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ ballVolume
          (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time) p r →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, Λ₀ * (Hp.records n i).nominalRadius h ≤ r) →
        ∃ y ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time) p r,
          ∀ v : Icc (0 : ℝ) s.history.horizon, s.time - c * r ^ 2 ≤ v.val →
          ∃ yv : (s.history.stageAt v).Carrier,
            (v.val = s.time → HEq yv y) ∧
            hasSmallParabolicCurvature s.history v yv (a * r) ∧
            ENNReal.ofReal (c₁ * (a * r) ^ 3) ≤
              ballVolume (s.history.stageMetric (s.history.activeStage v) v) yv (a * r) ∧
            ∃ A : BackwardPointTrace s.history (s.history.activeStage v)
                (s.history.activeStage (sliceTop_S8 s))
                (s.history.activeStage_mono (show v ≤ sliceTop_S8 s from v.property.2)) y,
              A.point (s.history.activeStage v) le_rfl
                (s.history.activeStage_mono (show v ≤ sliceTop_S8 s from v.property.2)) = yv := by
  intro w hw
  obtain ⟨ε, C₁, K, τ₁, τ₂, κ₀, b, T, hε, hC₁, hK, hτ₁, hτ₂, hκ₀, hb, hT, hc⟩ := hG2c
  have hω : 0 < euclideanUnitBallVolume 3 := euclideanUnitBallVolume_pos 3
  set ϖ := euclideanUnitBallVolume 3 with hϖdef
  set ε' : ℝ := min ε (1 / 2) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'half : ε' ≤ 1 / 2 := min_le_right _ _
  have hhalf : ϖ / 2 ≤ (1 - ε') * ϖ := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith only [hε'half] : (1 / 2 : ℝ) ≤ 1 - ε') hω.le
    linarith only [h1]
  obtain ⟨θ₀, hθ₀, hG1⟩ := almost_euclidean_subball_CX7.{u} w hw ε' hε'pos
  set θ : ℝ := min θ₀ 1 with hθdef
  have hθ : 0 < θ := lt_min hθ₀ one_pos
  have hθθ₀ : θ ≤ θ₀ := min_le_left _ _
  have hθ1 : θ ≤ 1 := min_le_right _ _
  obtain ⟨τ₀, K₀, hτ₀, _, _, hkl⟩ := hKL82 (ϖ / 2) (by positivity)
  obtain ⟨Phi, hPhi, hpin⟩ := hpinchS
  obtain ⟨csd, hcsd, hsd⟩ := seed_scale_down_S21.{u}
  set κ : ℝ := min κ₀ (min τ₂ (1 / (K + 1))) with hκdef
  have hκ : 0 < κ := lt_min hκ₀ (lt_min hτ₂ (by positivity))
  have hκκ₀ : κ ≤ κ₀ := min_le_left _ _
  have hκτ₂ : κ ≤ τ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hκK1 : κ ≤ 1 / (K + 1) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hκK, hκ1, hκ2K, hκ2τ, hκ2⟩ :=
    kappa_scale_estimates_O22 hκ hK hκτ₂ hκK1
  set m : ℝ := min τ₀ (min τ₁ τ₂) with hmdef
  have hm : 0 < m := lt_min hτ₀ (lt_min hτ₁ hτ₂)
  have hmτ₀ : m ≤ τ₀ := min_le_left _ _
  have hmτ₁ : m ≤ τ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hmτ₂ : m ≤ τ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hκm1 : κ ^ 2 * m ≤ τ₁ := by
    have := mul_le_mul_of_nonneg_right hκ2 hm.le
    linarith only [this, hmτ₁]
  have hκm2 : κ ^ 2 * m ≤ τ₂ := by
    have := mul_le_mul_of_nonneg_right hκ2 hm.le
    linarith only [this, hmτ₂]
  set σ : ℝ := min (1 / 4) (m / 4) with hσdef
  have hσ : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσ4 : σ ≤ 1 / 4 := min_le_left _ _
  have hσm : σ ≤ m / 4 := min_le_right _ _
  obtain ⟨hσ2, hσ2m, hσsq, hσκ, hσκ1, hσκτ, h3σκK⟩ :=
    sigma_scale_estimates_O22 hσ hκ hK hσ4 hσm hκκ₀ hκ1 hκ2K hκ2τ
  set c₁ : ℝ := min (csd * (ϖ / 20)) (ϖ / 2) with hc₁def
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hc₁sd : c₁ ≤ csd * (ϖ / 20) := min_le_left _ _
  have hc₁ϖ : c₁ ≤ (1 - ε') * ϖ := (min_le_right _ _).trans hhalf
  refine ⟨σ * κ * θ, (κ * θ) ^ 2 * m, c₁, C₁ / θ, b / θ, T, by positivity, ?_, hc₁,
    (one_le_div hθ).2 (hθ1.trans hC₁), by positivity, hT, ?_⟩
  · have hkt : 0 < (κ * θ) ^ 2 := by positivity
    have e : 2 * (σ * κ * θ) ^ 2 = 2 * σ ^ 2 * (κ * θ) ^ 2 := by ring
    rw [e]
    linarith only [mul_le_mul_of_nonneg_right hσ2m hkt.le, mul_pos hm hkt]
  intro s hs p r hr hrb hsec hvol hrec
  obtain ⟨y, hysub, hyvol⟩ := hG1 _
    (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time) p r hr hsec hvol
  have hr0 : 0 < θ * r := mul_pos hθ hr
  have hθr : θ * r ≤ θ₀ * r := mul_le_mul_of_nonneg_right hθθ₀ hr.le
  have hr0r : θ * r ≤ r := (mul_le_mul_of_nonneg_right hθ1 hr.le).trans_eq (one_mul r)
  have hyB : y ∈ riemannianBallOf
      (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time) y (θ₀ * r) :=
    mem_ball_self_O12 _ y (mul_pos hθ₀ hr)
  have hyp := hysub hyB
  obtain ⟨a, hat, X, haeq, hTF⟩ := hc s hs y (θ * r) hr0
    (by
      calc θ * r ≤ θ * (b / θ * Real.sqrt s.time) := mul_le_mul_of_nonneg_left hrb hθ.le
        _ = b * Real.sqrt s.time := by field_simp)
    (fun n i hi h => by
      have h1 := mul_le_mul_of_nonneg_left (hrec n i hi h) hθ.le
      calc C₁ * (Hp.records n i).nominalRadius h
          = θ * (C₁ / θ * (Hp.records n i).nominalRadius h) := by field_simp
        _ ≤ θ * r := h1)
    (fun q hq => (hsec q (hysub (riemannianBallOf_mono _ _ hθr hq))).mono (by
      have h1 : (r ^ 2)⁻¹ ≤ ((θ * r) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0.le hr0r 2)
      linarith only [h1]))
    (fun z hz ρ hρ hρr => by
      refine (ENNReal.ofReal_le_ofReal ?_).trans
        (hyvol z (riemannianBallOf_mono _ _ hθr hz) ρ hρ (hρr.trans hθr))
      have h1 : 1 - ε ≤ 1 - ε' := by linarith only [hε'le]
      have h3 : 0 ≤ ϖ * ρ ^ 3 := by positivity
      linarith only [mul_le_mul_of_nonneg_right h1 h3])
  refine ⟨y, hyp, fun v hv => ?_⟩
  have hvt : v ≤ sliceTop_S8 s := v.property.2
  have hvR : (v : ℝ) ≤ s.time := v.property.2
  have hθr2 : 0 < (θ * r) ^ 2 := by positivity
  have ewin : (κ * θ) ^ 2 * m * r ^ 2 = (κ ^ 2 * m) * (θ * r) ^ 2 := by ring
  have hav : a ≤ v := by
    change (a : ℝ) ≤ v
    rw [haeq]
    linarith only [hv, mul_le_mul_of_nonneg_right hκm1 hθr2.le]
  have hTFv := hTF v hav hvt
  have hK0 : 0 ≤ K * ((θ * r) ^ 2)⁻¹ := by positivity
  refine ⟨X.point (s.history.activeStage v) (s.history.activeStage_mono hav)
      (s.history.activeStage_mono hvt), ?_, ?_, ?_,
    X.restrictFirst (s.history.activeStage_mono hav) (s.history.activeStage_mono hvt), rfl⟩
  · intro hvt'
    have hveq : v = sliceTop_S8 s := Subtype.ext hvt'
    subst hveq
    exact heq_of_eq X.endpoint_eq
  · refine hasSmall_of_traced_S23 hTFv (by positivity) ?_ ?_ hK0 ?_
    · have hrad_bound := mul_le_mul_of_nonneg_right hσκ hr0.le
      have hrad_pos := mul_pos hκ₀ hr0
      linarith only [hrad_bound, hrad_pos]
    · calc (σ * κ * θ * r) ^ 2 = (σ ^ 2 * κ ^ 2) * (θ * r) ^ 2 := by ring
        _ ≤ τ₂ * (θ * r) ^ 2 := mul_le_mul_of_nonneg_right hσκτ hθr2.le
    · refine le_inv_of_mul_le_one_O12 (by positivity) ?_
      have e : K * ((θ * r) ^ 2)⁻¹ * (Real.sqrt 3 * (σ * κ * θ * r)) ^ 2 =
          3 * σ ^ 2 * (κ ^ 2 * K) := by
        simpa only [mul_assoc] using
          sqrt_three_scaled_inverse_square_O22 K σ κ (θ * r) hr0.ne'
      rw [e]
      exact h3σκK
  · by_cases hvt' : (v : ℝ) = s.time
    · have hveq : v = sliceTop_S8 s := Subtype.ext hvt'
      subst hveq
      have he : X.point (s.history.activeStage (sliceTop_S8 s)) (s.history.activeStage_mono hav)
          (s.history.activeStage_mono hvt) = y := X.endpoint_eq
      rw [he]
      refine (ENNReal.ofReal_le_ofReal ?_).trans
        (hyvol y hyB (σ * κ * θ * r) (by positivity) ?_)
      · have h3 : 0 ≤ (σ * κ * θ * r) ^ 3 := by positivity
        linarith only [mul_le_mul_of_nonneg_right hc₁ϖ h3]
      · have := mul_le_mul_of_nonneg_right hσκ1 hr0.le
        linarith only [this, hθr, hr0]
    · have hvlt : (v : ℝ) < s.time := lt_of_le_of_ne hvR hvt'
      have hr1 : 0 < κ * (θ * r) := by positivity
      have hr1sq : 0 < (κ * (θ * r)) ^ 2 := by positivity
      have hτpos : 0 < (s.time - v) / (κ * (θ * r)) ^ 2 := div_pos (by linarith only [hvlt]) hr1sq
      have hτle : (s.time - v) / (κ * (θ * r)) ^ 2 ≤ τ₀ := by
        rw [div_le_iff₀ hr1sq]
        have e : (κ * θ) ^ 2 * m * r ^ 2 = m * (κ * (θ * r)) ^ 2 := by ring
        linarith only [hv, mul_le_mul_of_nonneg_right hmτ₀ hr1sq.le]
      have hKr1 : K * ((θ * r) ^ 2)⁻¹ ≤ ((κ * (θ * r)) ^ 2)⁻¹ := by
        refine le_inv_of_mul_le_one_O12 hr1sq ?_
        have e : K * ((θ * r) ^ 2)⁻¹ * (κ * (θ * r)) ^ 2 = κ ^ 2 * K :=
          scaled_inverse_square_mul_square_O22 K κ (θ * r) hr0.ne'
        rw [e]
        exact hκ2K
      have hr1ρ : κ * (θ * r) ≤ κ₀ * (θ * r) := mul_le_mul_of_nonneg_right hκκ₀ hr0.le
      have hr1le : κ * (θ * r) ≤ 1 * (θ * r) := mul_le_mul_of_nonneg_right hκ1 hr0.le
      have hwin : ((sliceTop_S8 s : Icc (0 : ℝ) s.history.horizon) : ℝ) - τ₂ * (θ * r) ^ 2 ≤ v := by
        change s.time - τ₂ * (θ * r) ^ 2 ≤ v
        linarith only [hv, mul_le_mul_of_nonneg_right hκm2 hθr2.le]
      have hinputs := kl82_inputs_of_traced_family_O12 (hat := hat) X hK0 hr1ρ hKr1 hTF v hav hvt hwin
      have htopvol : ENNReal.ofReal (ϖ / 2 * (κ * (θ * r)) ^ 3) ≤ ballVolume
          (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time) y
          (κ * (θ * r)) := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans
          (hyvol y hyB (κ * (θ * r)) hr1 (by linarith only [hr1le, hθr]))
        have h3 : 0 ≤ (κ * (θ * r)) ^ 3 := by positivity
        linarith only [mul_le_mul_of_nonneg_right hhalf h3]
      obtain ⟨_, hvolv⟩ := hkl s.history (sliceTop_S8 s) y (κ * (θ * r))
        ((s.time - v) / (κ * (θ * r)) ^ 2) (K * ((θ * r) ^ 2)⁻¹) v hvt
        (X.restrictFirst (s.history.activeStage_mono hav) (s.history.activeStage_mono hvt))
        hPhi (hpin s) hr1 hτpos hτle (by
          change (v : ℝ) = s.time - _
          exact sub_div_mul_square_eq_O22 s.time v (κ * (θ * r)) hr1.ne')
        (fun u hvu hut q hq => (hinputs u hvu hut q hq).1)
        (fun u hvu hut q hq => (hinputs u hvu hut q hq).2) htopvol
      have hsecv : ∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage v) v)
          (X.point (s.history.activeStage v) (s.history.activeStage_mono hav)
            (s.history.activeStage_mono hvt)) (κ * (θ * r) / 4),
          SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage v) v) q
            (-((κ * (θ * r) / 4) ^ 2)⁻¹) := by
        intro q hq
        refine (sectional_of_traced_O12 hTFv hK0 q
          (riemannianBallOf_mono _ _ (by linarith only [hr1ρ, hr1]) hq)).mono ?_
        have h1 : ((κ * (θ * r)) ^ 2)⁻¹ ≤ ((κ * (θ * r) / 4) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (by rw [div_pow]; linarith only [sq_nonneg (κ * (θ * r))])
        linarith only [h1, hKr1]
      have har : σ * κ * θ * r ≤ κ * (θ * r) / 4 := by
        have := mul_le_mul_of_nonneg_right hσ4 hr1.le
        linarith only [this]
      obtain ⟨_, hvol'⟩ := hsd _ (s.history.stageMetric (s.history.activeStage v) v)
        (X.point (s.history.activeStage v) (s.history.activeStage_mono hav)
          (s.history.activeStage_mono hvt))
        (ϖ / 20) (κ * (θ * r) / 4) (σ * κ * θ * r) (by positivity) (by positivity)
        har hsecv (by
          rw [show ϖ / 20 * (κ * (θ * r) / 4) ^ 3 = ϖ / 2 * (κ * (θ * r) / 4) ^ 3 / 10 by ring]
          exact hvolv)
      refine (ENNReal.ofReal_le_ofReal ?_).trans hvol'
      have h3 : 0 ≤ (σ * κ * θ * r) ^ 3 := by positivity
      linarith only [mul_le_mul_of_nonneg_right hc₁sd h3]

/-- `hG2c v2` (radius `r0 / 40`, `[FROZEN v2] CH12-O22`) gives the `κ₀`-form with `κ₀ = 1/40`. -/
theorem hG2c_kappa_of_v2_O22 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hG2c : ∃ ε C₁ K τ₁ τ₂ b T : ℝ, 0 < ε ∧ 1 ≤ C₁ ∧ 0 < K ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ 0 < b ∧ 0 < T ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (x0 : (s.history.stageAt (sliceTop_S8 s)).Carrier) (r0 : ℝ), 0 < r0 →
        r0 ≤ b * Real.sqrt s.time →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, C₁ * (Hp.records n i).nominalRadius h ≤ r0) →
        (∀ q ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time) x0 r0,
          SectionalBoundedBelowAt
            (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time)
            q (-(r0 ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time) x0 r0,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              ballVolume (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time)
                z ρ) →
        ∃ (a : Icc (0 : ℝ) s.history.horizon) (hat : a ≤ sliceTop_S8 s)
          (X : BackwardPointTrace s.history (s.history.activeStage a)
            (s.history.activeStage (sliceTop_S8 s)) (s.history.activeStage_mono hat) x0),
          (a : ℝ) = s.time - τ₁ * r0 ^ 2 ∧
          ∀ (u : Icc (0 : ℝ) s.history.horizon) (hau : a ≤ u) (hut : u ≤ sliceTop_S8 s),
            s.history.isTracedRegion u
              (X.point (s.history.activeStage u) (s.history.activeStage_mono hau)
                (s.history.activeStage_mono hut))
              (r0 / 40) (τ₂ * r0 ^ 2) (K * (r0 ^ 2)⁻¹)) :
    ∃ ε C₁ K τ₁ τ₂ κ₀ b T : ℝ, 0 < ε ∧ 1 ≤ C₁ ∧ 0 < K ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ 0 < κ₀ ∧
      0 < b ∧ 0 < T ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (x0 : (s.history.stageAt (sliceTop_S8 s)).Carrier) (r0 : ℝ), 0 < r0 →
        r0 ≤ b * Real.sqrt s.time →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, C₁ * (Hp.records n i).nominalRadius h ≤ r0) →
        (∀ q ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time) x0 r0,
          SectionalBoundedBelowAt
            (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time)
            q (-(r0 ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time) x0 r0,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              ballVolume (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time)
                z ρ) →
        ∃ (a : Icc (0 : ℝ) s.history.horizon) (hat : a ≤ sliceTop_S8 s)
          (X : BackwardPointTrace s.history (s.history.activeStage a)
            (s.history.activeStage (sliceTop_S8 s)) (s.history.activeStage_mono hat) x0),
          (a : ℝ) = s.time - τ₁ * r0 ^ 2 ∧
          ∀ (u : Icc (0 : ℝ) s.history.horizon) (hau : a ≤ u) (hut : u ≤ sliceTop_S8 s),
            s.history.isTracedRegion u
              (X.point (s.history.activeStage u) (s.history.activeStage_mono hau)
                (s.history.activeStage_mono hut))
              (κ₀ * r0) (τ₂ * r0 ^ 2) (K * (r0 ^ 2)⁻¹) := by
  obtain ⟨ε, C₁, K, τ₁, τ₂, b, T, hε, hC₁, hK, hτ₁, hτ₂, hb, hT, hc⟩ := hG2c
  refine ⟨ε, C₁, K, τ₁, τ₂, 1 / 40, b, T, hε, hC₁, hK, hτ₁, hτ₂, by norm_num, hb, hT, ?_⟩
  intro s hs x0 r0 hr0 hrb hrec hsec hvol
  obtain ⟨a, hat, X, haeq, hTF⟩ := hc s hs x0 r0 hr0 hrb hrec hsec hvol
  refine ⟨a, hat, X, haeq, fun u hau hut => ?_⟩
  have e : (1 / 40 : ℝ) * r0 = r0 / 40 := by ring
  rw [e]
  exact hTF u hau hut

end GC.LongTime.Ch12
