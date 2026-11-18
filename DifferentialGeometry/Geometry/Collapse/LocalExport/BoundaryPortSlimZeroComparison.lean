module

public import DifferentialGeometry.Analysis.InnerProductSpace.FormSaturation
public import DifferentialGeometry.Analysis.Order.MonotoneBound
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortZeroMeeting
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortZeroRawAlignment
public import DifferentialGeometry.Geometry.Fibration.SlimZeroComparison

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
local notation "E1" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local instance instMetricN_BZC_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_BZC_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_BZC_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
      vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem exists_zero_raw_alignment {Δ β₂ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        ∀ i ∈ P.slim.centres, ∀ k (hk : k ∈ P.zero.centres),
          (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
            ((P.zero.zero k hk).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
          ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧ ∀ x ∈ ball i (30 * (1000000 * Δ) * ρ i),
            |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * slimRaw P.slim i x| < E := by
  set H : ℝ := 30 * (1000000 * Δ) with hH
  set τz : ℝ := min (E / 100) (1 / (2 * (H + 1))) with hτz
  obtain ⟨hτ0, hτ1, ha0, ha, ha2, hτE, hHτ⟩ :=
    zero_alignment_parameters (by rw [hH]; nlinarith) hE hτz
  obtain ⟨σ, η, hσ, hσ1, hη, hsupp⟩ :=
    exists_coisometry_of_no_splitting (k := 1) le_rfl (by norm_num) hτ0 hτ1 hβ₂ hβ₂1 ha0 ha ha2
  have hH1 : 0 < 1 / (2 * (H + 1)) := by positivity
  refine ⟨σ⁻¹, min η (min (σ / 3) (1 / (2 * (H + 1)))), inv_pos.mpr hσ,
    lt_min hη (lt_min (by positivity) hH1), ?_⟩
  intro X mX _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    U₁ U₂ Ue₁ Ue₂ P hβ2 hβ1 hLc hΛ hLΛ he hT i hi k hk hmeet
  have hri := hρ i
  have hβη : β 1 ≤ η := hβ1.trans (min_le_left _ _)
  have hβσ : 3 * β 1 ≤ σ := by
    have := hβ1.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [this]
  have hβH : β 1 ≤ 1 / (2 * (H + 1)) :=
    hβ1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hii : i ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i) :=
    mem_ball_self (by have := hρ i; positivity)
  obtain ⟨-, -, h1, h2, -⟩ :=
    ((zero_centres_unique_and_shell_of_large_ball P hΛ hΔ hLΛ he hT i).2 k hk hmeet).2.1 i hii
  have hstrat := (P.slim.centres_subset hi).2.1
  have hrank := (scaledSplittingRank_eq_iff.mp hstrat).2.2 2 (by norm_num) (by norm_num)
  rw [hβ2] at hrank
  let Si := P.slim.centre i hi
  let _ := Si.instZ
  let ψ := @KleinerLottApprox.mapTargetIsometryAt X (WithLp 2 (ℝ × Si.Z)) (WithLp 2 (E1 × Si.Z))
    (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ _ i (WithLp.toLp 2 ((0 : ℝ), Si.z)) (β 1) Si.split
    (realProdIso Si.Z) (WithLp.toLp 2 ((0 : E1), Si.z)) (realProdIso_zero Si.z)
  obtain ⟨A₀, hA₀, hal⟩ := hsupp X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P hLc hβη i k (P.slim.centres_subset hi).1 hk h1 h2 hrank Si.Z Si.z hβσ ψ
  obtain ⟨a₀, ha₀, hlin⟩ := coisometry_fin_one A₀ hA₀
  refine ⟨a₀, ha₀, fun x hx => ?_⟩
  have hxR : (ρ i)⁻¹ * dist x i < H := by
    rw [inv_mul_lt_iff₀ hri]
    have : dist x i < 30 * (1000000 * Δ) * ρ i := hx
    rw [hH]
    linarith only [this]
  have hb0 : 0 < β 1 := @KleinerLottApprox.error_pos X (WithLp 2 (ℝ × Si.Z))
    (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i _ (β 1) Si.split
  have hβinv : 2 * (H + 1) ≤ (β 1)⁻¹ := by
    rw [le_inv_comm₀ (by rw [hH]; linarith only [hΔ]) hb0]
    simpa only [one_div] using hβH
  have hui : |slimRaw P.slim i x| ≤ H + 1 := by
    rw [slim_raw_of_mem P.slim hi]
    have hdist := @KleinerLottApprox.distortion X (WithLp 2 (ℝ × Si.Z))
      (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i _ (β 1) Si.split x
      (show (ρ i)⁻¹ * dist x i < (β 1)⁻¹ by
        rw [hH] at hxR hβinv
        linarith only [hxR, hβinv, hΔ]) i
      (show (ρ i)⁻¹ * dist i i < (β 1)⁻¹ by rw [dist_self, mul_zero]; positivity)
    change |dist (splitMap Si x) (splitMap Si i) - (ρ i)⁻¹ * dist x i| ≤ β 1 at hdist
    rw [split_map_center] at hdist
    have hfst := WithLp.dist_fst_le (splitMap Si x) (WithLp.toLp 2 ((0 : ℝ), Si.z))
    rw [Real.dist_eq] at hfst
    change |(splitMap Si x).fst - 0| ≤ _ at hfst
    rw [sub_zero] at hfst
    have hb1 : β 1 ≤ 1 := by
      have : 1 / (2 * (H + 1)) ≤ 1 := by
        rw [div_le_one (by rw [hH]; linarith only [hΔ]), hH]
        linarith only [hΔ]
      linarith only [this, hβH]
    linarith only [hfst, hb1, hxR, (abs_le.mp hdist).2]
  have hψx : (@KleinerLottApprox.toFun X _ (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i _ (β 1)
      ψ x).fst = realFinOneIso (slimRaw P.slim i x) := by
    rw [slim_raw_of_mem P.slim hi]
    rfl
  have hnorm : ‖(@KleinerLottApprox.toFun X _ (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i _ (β 1)
      ψ x).fst‖ ≤ H + 1 := by
    rw [hψx, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    exact hui
  have hmain := hal x (hxR.trans hHτ) hnorm
  rw [hψx, hlin, toLp_const_eq_realFinOneIso, ← map_sub, LinearIsometryEquiv.norm_map,
    Real.norm_eq_abs] at hmain
  exact hmain.trans_lt hτE

theorem zero_radius_shell_and_ratio
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    (hΛ : 0 ≤ Λ) (he : e < 1 / 40) (hT : 0 < T) (hΛz : 20 * Λz ≤ T) (p : X) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hsmall : 2 * (ℓ / T) + 2 * (ℓ * Λ) ≤ 1 / 40) {k : X} (hk : k ∈ P.zero.centres)
    (hmeet : (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
      ((P.zero.zero k hk).radial y)) ∩ ball p (ℓ * ρ p)).Nonempty) :
    ∀ x ∈ ball p (ℓ * ρ p), (P.zero.zero k hk).radius / 10 ≤ dist k x ∧
      dist k x ≤ 10 * (P.zero.zero k hk).radius ∧ 0 < (P.zero.zero k hk).radius / ρ x ∧
      Λz ≤ (P.zero.zero k hk).radius / ρ x := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ :=
    zero_meeting_shell_inputs P hΛ he hT p hℓ hsmall hΛz hk hmeet x hx
  exact ⟨h1, h2, div_pos (P.zero.zero k hk).radius_pos (hρ x), h3⟩

theorem intrinsic_geodesic_zero_chain (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {R : ℝ}
    (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) {x y : X} {v : TangentSpace 𝓘(ℝ, E3) x}
    (hv : let hMc : CompleteSpace X := ‹CompleteSpace X›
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
      ∀ c t : ℝ, c * t = 1 → intrinsicGeodesic gR hnR x (c • v) t = y) :
    let mr := mX.rescale R⁻¹ (inv_pos.mpr hR)
    let gr := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
    let hmr := riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := mX) g hmetric hR
    let := mr.rescale lam hlam
    letI := (mr.rescale_completeSpace_iff lam hlam).mpr
      ((mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr
        ((‹_› : @CompleteSpace X mX.toUniformSpace)))
    letI := radialScaledBundle gr lam hlam
    letI  : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) := Bundle.instIsContinuousRiemannianBundle ((scaleMetric (lam ^ 2) (pow_pos hlam 2) gr).toContinuousRiemannianMetric)
    letI := radialScaledManifold (m := mr) gr hmr lam hlam
    let h := scaleMetric (lam ^ 2) (pow_pos hlam 2) gr
    ∀ (hEnorm : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) h) (c t : ℝ), c * t = 1 →
      intrinsicGeodesic h hEnorm x (c • v) t = y := by
  obtain ⟨μ, hμ, rfl⟩ : ∃ μ : ℝ, 0 < μ ∧ lam = μ⁻¹ := ⟨lam⁻¹, inv_pos.mpr hlam, (inv_inv lam).symm⟩
  intro mr gr hmr _ h hEnorm c t hct
  have hMc : @CompleteSpace X mX.toUniformSpace := (‹_› : @CompleteSpace X mX.toUniformSpace)
  let _ := mX.rescale R⁻¹ (inv_pos.mpr hR)
  let _ := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
  let _ : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
  let _ : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
  let _ : SigmaCompactSpace X := ‹SigmaCompactSpace X›
  have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gr := isMetricNorm_of_riemannianBundle gr
  have key := intrinsicGeodesic_radialScaled_eq (m := mr) gr hnR hμ x (c • v)
  exact (congrFun key t).trans (hv c t hct)

theorem LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.zero_adapted_phys
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    {k : X} (hk : k ∈ P.zero.centres) {x : X} (h1 : (P.zero.zero k hk).radius / 10 ≤ dist k x)
    (h2 : dist k x ≤ 10 * (P.zero.zero k hk).radius)
    (hΛz : Λz ≤ (P.zero.zero k hk).radius / ρ x)
    (hdiff : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (P.zero.zero k hk).radial x) :
    (∀ a ∈ ball x (ρ x), ∀ b ∈ ball x (ρ x),
      |(P.zero.zero k hk).radial a - (P.zero.zero k hk).radial b| ≤
        (1 + ζ) * (P.zero.zero k hk).radius⁻¹ * dist a b) ∧
    ∀ y : X, ρ x < dist x y → dist x y < ζ⁻¹ * ρ x → ∀ v : TangentSpace 𝓘(ℝ, E3) x,
      g.inner x v v = dist x y ^ 2 →
      (∀ (R : ℝ) (hR : 0 < R),
        let hMc : CompleteSpace X := ‹CompleteSpace X›
        letI := mX.rescale R⁻¹ (inv_pos.mpr hR)
        letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
        letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
          Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
        letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
          radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
        letI : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
          scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
        have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR :=
          isMetricNorm_of_riemannianBundle gR
        ∀ c t : ℝ, c * t = 1 → intrinsicGeodesic gR hnR x (c • v) t = y) →
      |(P.zero.zero k hk).radius / dist x y *
          mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x v -
        (dist k y - dist k x) / dist x y| < ζ := by
  have hR : 0 < (P.zero.zero k hk).radius := (P.zero.zero k hk).radius_pos
  have hrx := hρ x
  have hlam0 : 0 < (P.zero.zero k hk).radius / ρ x := div_pos hR hrx
  obtain ⟨hEnorm, Zf, mZ, z, κ, hκ, -, -, hlip, -, -, htest⟩ :=
    P.zero_adapted k hk x h1 h2 _ hlam0 hΛz
  refine ⟨fun a ha b hb => ?_, fun y hy1 hy2 v hvv hgeo => ?_⟩
  · have ha' : (P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist a x) < 1 := by
      have : dist a x < ρ x := ha
      have he : (P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist a x) =
          dist a x / ρ x := by field_simp
      rw [he, div_lt_one hrx]
      exact this
    have hb' : (P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist b x) < 1 := by
      have : dist b x < ρ x := hb
      have he : (P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist b x) =
          dist b x / ρ x := by field_simp
      rw [he, div_lt_one hrx]
      exact this
    have hl : |(P.zero.zero k hk).radius / ρ x *
        ((P.zero.zero k hk).radial a - (P.zero.zero k hk).radial x) -
        (P.zero.zero k hk).radius / ρ x *
        ((P.zero.zero k hk).radial b - (P.zero.zero k hk).radial x)| ≤
        (1 + ζ) * ((P.zero.zero k hk).radius / ρ x *
          ((P.zero.zero k hk).radius⁻¹ * dist a b)) := hlip a ha' b hb'
    obtain ⟨R, hRe⟩ : ∃ R, (P.zero.zero k hk).radius = R := ⟨_, rfl⟩
    obtain ⟨η, hηe⟩ : ∃ η, (P.zero.zero k hk).radial = η := ⟨_, rfl⟩
    rw [hRe, hηe] at hl ⊢
    rw [hRe] at hR
    have he : R / ρ x * (η a - η x) - R / ρ x * (η b - η x) = R / ρ x * (η a - η b) := by ring
    rw [he, abs_mul, abs_of_pos (div_pos hR hrx)] at hl
    have he2 : (1 + ζ) * (R / ρ x * (R⁻¹ * dist a b)) = R / ρ x * ((1 + ζ) * R⁻¹ * dist a b) := by
      ring
    rw [he2] at hl
    exact le_of_mul_le_mul_left hl (div_pos hR hrx)
  · have hd : 0 < dist x y := hrx.trans hy1
    have hlamd : 0 < (P.zero.zero k hk).radius / ρ x *
        ((P.zero.zero k hk).radius⁻¹ * dist x y) := by positivity
    have hct : ((P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist x y))⁻¹ *
        ((P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist x y)) = 1 :=
      inv_mul_cancel₀ hlamd.ne'
    have hg2 := intrinsic_geodesic_zero_chain g hmetric hR hlam0 (hgeo _ hR) hEnorm _ _ hct
    have hu : ((P.zero.zero k hk).radius / ρ x) ^ 2 *
        ((P.zero.zero k hk).radius⁻¹ ^ 2 * g.inner x
          (((P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist x y))⁻¹ • v)
          (((P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist x y))⁻¹ • v)) =
        1 := by
      rw [SmoothRiemannianMetric.metric_inner_smul_self, hvv]
      field_simp
    have hyb : (P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist y x) <
        ζ⁻¹ := by
      have he : (P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist y x) =
          dist x y / ρ x := by rw [dist_comm]; field_simp
      rw [he, div_lt_iff₀ hrx]
      exact hy2
    have hxy : 1 < (P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist x y) := by
      have he : (P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist x y) =
          dist x y / ρ x := by field_simp
      rw [he, one_lt_div hrx]
      exact hy1
    have hxx : (P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist x x) < 1 := by
      rw [dist_self, mul_zero, mul_zero]
      exact one_pos
    have ht := htest x hxx y hyb hxy _ hu hg2
    rw [hκ y, hκ x] at ht
    have hφ : HasDerivAt (fun t => (P.zero.zero k hk).radius / ρ x *
        (t - (P.zero.zero k hk).radial x)) ((P.zero.zero k hk).radius / ρ x)
        ((P.zero.zero k hk).radial x) := by
      simpa using ((hasDerivAt_id ((P.zero.zero k hk).radial x)).sub_const
        ((P.zero.zero k hk).radial x)).const_mul ((P.zero.zero k hk).radius / ρ x)
    have hψd : mvfderiv 𝓘(ℝ, E3) (fun a => (P.zero.zero k hk).radius / ρ x *
        ((P.zero.zero k hk).radial a - (P.zero.zero k hk).radial x)) x
        (((P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist x y))⁻¹ • v) =
        (P.zero.zero k hk).radius / ρ x * mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x
        (((P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist x y))⁻¹ • v) :=
      mvfderiv_comp_hasDerivAt hdiff hφ _
    have ht' : |(P.zero.zero k hk).radius / ρ x * mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x
        (((P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist x y))⁻¹ • v) -
        ((P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist k y -
          (P.zero.zero k hk).radius⁻¹ * dist k x) -
          (P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist k x -
          (P.zero.zero k hk).radius⁻¹ * dist k x)) /
        ((P.zero.zero k hk).radius / ρ x * ((P.zero.zero k hk).radius⁻¹ * dist x y))| < ζ := by
      rw [← hψd]
      exact ht
    obtain ⟨R, hRe⟩ : ∃ R, (P.zero.zero k hk).radius = R := ⟨_, rfl⟩
    obtain ⟨η, hηe⟩ : ∃ η, (P.zero.zero k hk).radial = η := ⟨_, rfl⟩
    rw [hRe, hηe] at ht' ⊢
    rw [hRe] at hR
    have hsm : mvfderiv 𝓘(ℝ, E3) η x ((R / ρ x * (R⁻¹ * dist x y))⁻¹ • v) =
        (R / ρ x * (R⁻¹ * dist x y))⁻¹ * mvfderiv 𝓘(ℝ, E3) η x v := by
      rw [map_smul, smul_eq_mul]
    rw [hsm] at ht'
    have he : R / ρ x * ((R / ρ x * (R⁻¹ * dist x y))⁻¹ * mvfderiv 𝓘(ℝ, E3) η x v) -
        (R / ρ x * (R⁻¹ * dist k y - R⁻¹ * dist k x) -
          R / ρ x * (R⁻¹ * dist k x - R⁻¹ * dist k x)) / (R / ρ x * (R⁻¹ * dist x y)) =
        R / dist x y * mvfderiv 𝓘(ℝ, E3) η x v - (dist k y - dist k x) / dist x y := by
      field_simp
      ring
    rw [he] at ht'
    exact ht'

private theorem sgp03_zero_saturation_bound_BAUGP
    (G : E3 →L[ℝ] E3 →L[ℝ] ℝ) (hGsymm : ∀ z z', G z z' = G z' z)
    (hGpos : ∀ z, 0 ≤ G z z) (F H : E3 →L[ℝ] ℝ)
    {q R d r a σ ζ ε θ : ℝ} (hq : 0 < q) (hR : 0 < R) (hd : 0 < d)
    (hr : r = q⁻¹ * d) (ha : |a| = 1) (hσε : σ ≤ ε) (hζε : ζ ≤ ε)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hεθ : 2 * ε + 12 * Real.sqrt ε ≤ θ)
    (hF : ∀ z, |F z| ≤ (1 + ζ) * R⁻¹ * Real.sqrt (G z z))
    (hH : ∀ z, |H z| ≤ (1 + σ) * q⁻¹ * Real.sqrt (G z z))
    (v : E3) (hvv : G v v = d ^ 2)
    (hFw : 1 - ε ≤ R / d * F v) (hHw : 1 - ε ≤ a * (r⁻¹ * H v)) (w : E3) :
    |R / q * F w - a * H w| ≤ θ * Real.sqrt (q⁻¹ ^ 2 * G w w) := by
  let B : E3 →L[ℝ] E3 →L[ℝ] ℝ := (q⁻¹ ^ 2) • G
  have hB : ∀ z z' : E3, B z z' = q⁻¹ ^ 2 * G z z' := fun _ _ => rfl
  have hsqrt : ∀ z : E3, Real.sqrt (B z z) = q⁻¹ * Real.sqrt (G z z) := by
    intro z
    rw [hB, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hq.le)]
  have hsymm : ∀ z z' : E3, B z z' = B z' z := by
    intro z z'
    rw [hB, hB, hGsymm]
  have hpos : ∀ z : E3, 0 ≤ B z z := fun z => by
    rw [hB]
    exact mul_nonneg (sq_nonneg _) (hGpos z)
  let f : E3 →L[ℝ] ℝ := (R / q) • F
  let h : E3 →L[ℝ] ℝ := a • H
  have hfapp : ∀ z : E3, f z = R / q * F z := fun _ => rfl
  have happ : ∀ z : E3, h z = a * H z := fun _ => rfl
  have hs0 : 0 < R / q := div_pos hR hq
  have hf : ∀ z, |f z| ≤ (1 + ε) * Real.sqrt (B z z) := by
    intro z
    rw [hfapp, abs_mul, abs_of_pos hs0, hsqrt]
    calc R / q * |F z| ≤ R / q * ((1 + ζ) * R⁻¹ * Real.sqrt (G z z)) :=
        mul_le_mul_of_nonneg_left (hF z) hs0.le
      _ = (R * R⁻¹) * ((1 + ζ) * (q⁻¹ * Real.sqrt (G z z))) := by ring
      _ = (1 + ζ) * (q⁻¹ * Real.sqrt (G z z)) := by
        rw [mul_inv_cancel₀ hR.ne', one_mul]
      _ ≤ (1 + ε) * (q⁻¹ * Real.sqrt (G z z)) :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl hζε)
          (mul_nonneg (inv_nonneg.mpr hq.le) (Real.sqrt_nonneg _))
  have hh : ∀ z, |h z| ≤ (1 + ε) * Real.sqrt (B z z) := by
    intro z
    rw [happ, abs_mul, ha, one_mul, hsqrt]
    exact (hH z).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hσε)
        (mul_nonneg (inv_nonneg.mpr hq.le) (Real.sqrt_nonneg _)))
  have hcr : q / d = r⁻¹ := by
    rw [hr, mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm]
  have hw : B ((q / d) • v) ((q / d) • v) = 1 := by
    change q⁻¹ ^ 2 * G ((q / d) • v) ((q / d) • v) = 1
    simp only [map_smul, smul_apply, smul_eq_mul, hvv]
    field_simp [hq.ne', hd.ne']
  have hfw : 1 - ε ≤ f ((q / d) • v) := by
    rw [hfapp, map_smul, smul_eq_mul]
    have he : R / q * (q / d * F v) = R / d * F v := by
      calc R / q * (q / d * F v) = (q⁻¹ * q) * (R / d * F v) := by ring
           _ = R / d * F v := by rw [inv_mul_cancel₀ hq.ne', one_mul]
    rw [he]
    exact hFw
  have hhw : 1 - ε ≤ h ((q / d) • v) := by
    rw [happ, map_smul, smul_eq_mul, hcr]
    exact hHw
  have key := DifferentialGeometry.Analysis.abs_sub_le_of_form_saturation B hsymm hpos f h hε0 hε1 hf hh _ hw hfw hhw w
  have key' : |R / q * F w - a * H w| ≤
      (2 * ε + 12 * Real.sqrt ε) * Real.sqrt (q⁻¹ ^ 2 * G w w) := key
  exact key'.trans (mul_le_mul_of_nonneg_right hεθ (Real.sqrt_nonneg _))

theorem zero_radial_mvfderiv_close_slim_coord
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    {θ E δr : ℝ} (hΔ : 1 ≤ Δ) (hθ : 0 < θ) (hθ1 : θ < 1) (hE : 0 ≤ E)
    (hEθ : E < θ ^ 2 / 10 ^ 6) (hδ : 0 < δr) (hδθ : δr < θ ^ 2 / 10 ^ 6) (hσs : 0 < σs)
    (hσθ : σs < θ ^ 2 / 10 ^ 6) (hζ : 0 < ζ) (hζθ : ζ < θ ^ 2 / 10 ^ 6)
    (hζL : ζ < 1 / (100 * (1000000 * Δ)))
    (hβ : β 1 ≤ min (1 / (1000 * (1000000 * Δ))) (δr / 100)) {i : X} (hi : i ∈ P.slim.centres)
    {k : X} (hk : k ∈ P.zero.centres) {a₀ : ℝ} (ha₀ : a₀ = 1 ∨ a₀ = -1)
    (hal : ∀ x ∈ ball i (30 * (1000000 * Δ) * ρ i),
      |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * slimRaw P.slim i x| < E)
    {x : X} (hxi : x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i))
    (h1 : (P.zero.zero k hk).radius / 10 ≤ dist k x)
    (h2 : dist k x ≤ 10 * (P.zero.zero k hk).radius)
    (hΛz : Λz ≤ (P.zero.zero k hk).radius / ρ x)
    (hdiff : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (P.zero.zero k hk).radial x)
    (hρx1 : 99 / 100 * ρ i < ρ x) (hρx2 : ρ x < 101 / 100 * ρ i) (w : TangentSpace 𝓘(ℝ, E3) x) :
    |(P.zero.zero k hk).radius / ρ i * mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w -
        a₀ * mvfderiv 𝓘(ℝ, E3) (P.slim.centre i hi).coord x w| ≤
      θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hri := hρ i
  have hrx := hρ x
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hθ2 : θ ^ 2 < 1 := by nlinarith only [hθ, hθ1]
  have hδ1 : δr < 1 := by nlinarith only [hδθ, hθ2]
  have h106 : (10 : ℝ) ^ 6 * Δ = 1000000 * Δ := by norm_num
  have hLpos : 0 < 1000000 * Δ := by positivity
  have hL6 : (1000000 : ℝ) ≤ 1000000 * Δ := by linarith only [hΔ]
  obtain ⟨hZlip, hZtest⟩ := P.zero_adapted_phys hk h1 h2 hΛz hdiff
  obtain ⟨y, hy21, hdxy, hay⟩ := exists_slimRawCoord_displacement P.slim hΔ hδ1 hβ hi hxi ha₀
  obtain ⟨v, hvv, hgeo⟩ := exists_rescaled_minimizing_geodesic g hmetric x y
  obtain ⟨d, hd⟩ : ∃ d, d = dist x y := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (ρ i)⁻¹ * d := ⟨_, rfl⟩
  have hr1 : 10 * (1000000 * Δ) - 2 * δr < r := by
    rw [hr, hd]; linarith only [(abs_lt.mp hdxy).1]
  have hr2 : r < 10 * (1000000 * Δ) - 2 * δr + 4 * δr := by
    rw [hr, hd]; linarith only [(abs_lt.mp hdxy).2]
  have hD : 0 < 10 * (1000000 * Δ) - 2 * δr := by
    nlinarith only [hL6, hδ1]
  have hrpos : 0 < r := hD.trans hr1
  have hdeq : d = ρ i * r := by rw [hr]; field_simp
  have hxLi : x ∈ ball i (10 ^ 6 * Δ * ρ i) := by
    rw [h106]
    refine _root_.Metric.ball_subset_ball ?_ hxi
    have := Order.mul_mul_le_mul_mul (k := 95 / 100) (k' := 1) (by norm_num) hLpos.le hri.le
    linarith only [this]
  have hσ24 : σs * 24 ≤ 1 := by nlinarith only [hσθ, hθ2]
  have hyLi : y ∈ ball i (10 ^ 6 * Δ / σs * ρ i) := by
    rw [h106]
    refine _root_.Metric.ball_subset_ball ?_ hy21
    exact mul_le_mul_of_nonneg_right
      (Order.mul_le_div_of_mul_le_one hLpos.le hσs (by linarith only [hσ24])) hri.le
  have hxyi : 10 ^ 6 * Δ * ρ i < dist x y := by
    rw [h106, ← hd, hdeq]
    exact num_far hL6 hδ1 hri (by linarith only [hri]) hr1
  have Ti := (P.slim.centre i hi).test_phys hxLi hyLi hxyi hvv (hgeo (ρ i) hri)
  rw [← hd, ← hr] at Ti
  obtain ⟨hy1, hy2⟩ := zero_range hL6 hδ1 hζ hζL hri hρx1 hρx2 hr1 hr2 hdeq
  rw [hd] at hy1 hy2
  have Tz := hZtest y hy1 hy2 v hvv hgeo
  rw [← hd] at Tz
  clear hZtest hgeo
  have hRx := hal x (_root_.Metric.ball_subset_ball
    (Order.mul_mul_le_mul_mul (by norm_num) hLpos.le hri.le) hxi)
  have hRy := hal y (_root_.Metric.ball_subset_ball
    (Order.mul_mul_le_mul_mul (by norm_num) hLpos.le hri.le) hy21)
  simp only [slim_raw_of_mem P.slim hi] at hRx hRy hay
  obtain ⟨uix, huix⟩ : ∃ u, u = (splitMap (P.slim.centre i hi) x).fst := ⟨_, rfl⟩
  obtain ⟨uiy, huiy⟩ : ∃ u, u = (splitMap (P.slim.centre i hi) y).fst := ⟨_, rfl⟩
  rw [← huix] at hRx Ti
  rw [← huiy] at hRy Ti
  rw [← huix, ← huiy] at hay
  have hinc : |(ρ i)⁻¹ * (dist k y - dist k x) - a₀ * (uiy - uix)| < 2 * E := by
    have he : (ρ i)⁻¹ * (dist k y - dist k x) - a₀ * (uiy - uix) =
        ((ρ i)⁻¹ * (dist k y - dist k i) - a₀ * uiy) -
          ((ρ i)⁻¹ * (dist k x - dist k i) - a₀ * uix) := by ring
    rw [he]
    calc _ ≤ |(ρ i)⁻¹ * (dist k y - dist k i) - a₀ * uiy| +
          |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * uix| := abs_sub _ _
      _ < E + E := add_lt_add hRy hRx
      _ = 2 * E := by ring
  obtain ⟨ε, hεdef, hε0, hσε, hε1, hεθ⟩ : ∃ ε : ℝ,
      ε = max σs ζ + (3 * δr + 2 * E) / (10 * (1000000 * Δ) - 2 * δr) ∧ 0 ≤ ε ∧
        max σs ζ ≤ ε ∧ ε ≤ 1 / 2 ∧ 2 * ε + 12 * Real.sqrt ε ≤ θ :=
    ⟨_, rfl, budget hθ hθ1 (le_max_of_le_left hσs.le) (max_lt hσθ hζθ) hδ.le hδθ hE
      hEθ hL6⟩
  have hσε' : σs ≤ ε := (le_max_left _ _).trans hσε
  have hζε : ζ ≤ ε := (le_max_right _ _).trans hσε
  have hR0 : 0 < (P.zero.zero k hk).radius := (P.zero.zero k hk).radius_pos
  have hF : ∀ z : E3, |mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x z| ≤
      (1 + ζ) * (P.zero.zero k hk).radius⁻¹ * Real.sqrt (g.inner x z z) := by
    intro z
    exact abs_mvfderiv_le_of_lipschitzOn_riem g hmetric isOpen_ball (mem_ball_self hrx)
      hdiff hZlip z
  have hH : ∀ z : E3, |mvfderiv 𝓘(ℝ, E3) (P.slim.centre i hi).coord x z| ≤
      (1 + σs) * (ρ i)⁻¹ * Real.sqrt (g.inner x z z) :=
    fun z => (P.slim.centre i hi).abs_mvfderiv_le hσs.le hxLi z
  have haabs : |a₀| = 1 := by rcases ha₀ with rfl | rfl <;> norm_num
  have hV : 10 * (1000000 * Δ) - 2 * δr + δr < a₀ * (uiy - uix) := by
    linarith only [hay]
  have hfw : 1 - ε ≤ (P.zero.zero k hk).radius / d *
      mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x v := by
    have hl := lower_zero hri hD hr1 hr2 hdeq Tz hinc hV
    rw [hεdef]
    have := le_max_right σs ζ
    linarith only [hl, this]
  have hhw : 1 - ε ≤ a₀ * (r⁻¹ *
      mvfderiv 𝓘(ℝ, E3) (P.slim.centre i hi).coord x v) := by
    have hl := lower_i ha₀ hD hr1 hr2 hE Ti hV
    rw [hεdef]
    have := le_max_left σs ζ
    linarith only [hl, this]
  have hd0 : 0 < d := by rw [hdeq]; positivity
  rw [← hd] at hvv
  exact sgp03_zero_saturation_bound_BAUGP (g.inner x) (g.symm x)
    (fun z => gInner_self_nonneg g x z)
    (mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x)
    (mvfderiv 𝓘(ℝ, E3) (P.slim.centre i hi).coord x)
    hri hR0 hd0 hr haabs hσε' hζε hε0 hε1 hεθ hF hH v hvv hfw hhw w

theorem slim_zero_value
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂)
    {i : X} (hi : i ∈ P.slim.centres) {k : X} (hk : k ∈ P.zero.centres) {a₀ E vs : ℝ}
    (ha₀ : a₀ = 1 ∨ a₀ = -1)
    (hal : ∀ x ∈ ball i (30 * (1000000 * Δ) * ρ i),
      |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * slimRaw P.slim i x| < E)
    (hval : ∀ x ∈ ball i (10 ^ 6 * Δ * ρ i),
      |(P.slim.centre i hi).coord x - slimRaw P.slim i x| < vs)
    (hΔ : 0 ≤ Δ) {x : X} (hx : x ∈ ball i (10 ^ 6 * Δ * ρ i)) :
    |(P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial x -
        (a₀ * (P.slim.centre i hi).coord x +
          (P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial i)| <
      εr * ((ρ i)⁻¹ * dist x i) + E + vs := by
  have hri := hρ i
  have hR := (P.zero.zero k hk).radius_pos
  obtain ⟨-, -, -, -, hdl, -⟩ := (P.zero.zero k hk).radial_spec
  have hd1 := hdl x i
  rw [@Metric.infDist_singleton X (mX.rescale (P.zero.zero k hk).radius⁻¹
      (inv_pos.mpr (P.zero.zero k hk).radius_pos)).toPseudoMetricSpace x,
    @Metric.infDist_singleton X (mX.rescale (P.zero.zero k hk).radius⁻¹
      (inv_pos.mpr (P.zero.zero k hk).radius_pos)).toPseudoMetricSpace i] at hd1
  have hd2 : |((P.zero.zero k hk).radial x -
      (P.zero.zero k hk).radius⁻¹ * dist x (P.zero.zero k hk).center) -
      ((P.zero.zero k hk).radial i -
      (P.zero.zero k hk).radius⁻¹ * dist i (P.zero.zero k hk).center)| ≤
      εr * ((P.zero.zero k hk).radius⁻¹ * dist x i) := hd1
  rw [P.zero.zero_center k hk, dist_comm x k, dist_comm i k] at hd2
  have hx30 : x ∈ ball i (30 * (1000000 * Δ) * ρ i) := by
    refine _root_.Metric.ball_subset_ball ?_ hx
    have h := Order.mul_mul_le_mul_mul (k := 1) (k' := 30) (L := 1000000 * Δ) (by norm_num)
      (by positivity) hri.le
    norm_num at h ⊢
    linarith only [h]
  have h2 := hal x hx30
  have h3 := hval x hx
  have haabs : |a₀| = 1 := by rcases ha₀ with rfl | rfl <;> norm_num
  obtain ⟨R, hRe⟩ : ∃ R, (P.zero.zero k hk).radius = R := ⟨_, rfl⟩
  obtain ⟨η, hηe⟩ : ∃ η, (P.zero.zero k hk).radial = η := ⟨_, rfl⟩
  rw [hRe, hηe] at hd2 ⊢
  rw [hRe] at hR
  have hA : |R / ρ i * (η x - η i) - (ρ i)⁻¹ * (dist k x - dist k i)| ≤
      εr * ((ρ i)⁻¹ * dist x i) := by
    have he : R / ρ i * (η x - η i) - (ρ i)⁻¹ * (dist k x - dist k i) =
        R / ρ i * ((η x - R⁻¹ * dist k x) - (η i - R⁻¹ * dist k i)) := by
      field_simp
      ring
    have he2 : εr * ((ρ i)⁻¹ * dist x i) = R / ρ i * (εr * (R⁻¹ * dist x i)) := by field_simp
    rw [he, he2, abs_mul, abs_of_pos (div_pos hR hri)]
    exact mul_le_mul_of_nonneg_left hd2 (div_pos hR hri).le
  have hC : |a₀ * slimRaw P.slim i x - a₀ * (P.slim.centre i hi).coord x| < vs := by
    rw [← mul_sub, abs_mul, haabs, one_mul, abs_sub_comm]
    exact h3
  have he : R / ρ i * η x - (a₀ * (P.slim.centre i hi).coord x + R / ρ i * η i) =
      (R / ρ i * (η x - η i) - (ρ i)⁻¹ * (dist k x - dist k i)) +
        ((ρ i)⁻¹ * (dist k x - dist k i) - a₀ * slimRaw P.slim i x) +
        (a₀ * slimRaw P.slim i x - a₀ * (P.slim.centre i hi).coord x) := by ring
  rw [he]
  calc _ ≤ |R / ρ i * (η x - η i) - (ρ i)⁻¹ * (dist k x - dist k i)| +
        |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * slimRaw P.slim i x| +
        |a₀ * slimRaw P.slim i x - a₀ * (P.slim.centre i hi).coord x| := abs_add_three _ _ _
    _ < εr * ((ρ i)⁻¹ * dist x i) + E + vs := by
        have := add_lt_add_of_le_of_lt hA h2
        linarith only [this, hC]

theorem exists_zero_coordinate_comparison {Δ β₂ θ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) (hθ : 0 < θ)
    (hθ1 : θ < 1) (hE : 0 < E) (hEθ : E < θ ^ 2 / 10 ^ 6) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
        0 < σs → σs < θ ^ 2 / 10 ^ 6 → vs < θ / 100 →
        0 < ζ → ζ < θ ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θ / (100 * (1000000 * Δ)) →
        ∀ i (hi : i ∈ P.slim.centres), ∀ k (hk : k ∈ P.zero.centres),
          (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
            ((P.zero.zero k hk).radial y)) ∩ ball i (95 / 100 * (1000000 * Δ) * ρ i)).Nonempty →
          ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧
            (∀ x ∈ ball i (30 * (1000000 * Δ) * ρ i),
              |(ρ i)⁻¹ * (dist k x - dist k i) - a₀ * slimRaw P.slim i x| < E) ∧
            (∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i), ∀ w : TangentSpace 𝓘(ℝ, E3) x,
              |(P.zero.zero k hk).radius / ρ i *
                  mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w -
                a₀ * mvfderiv 𝓘(ℝ, E3) (P.slim.centre i hi).coord x w| ≤
                θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) ∧
            ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * ρ i),
              |(P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial x -
                (a₀ * (P.slim.centre i hi).coord x +
                  (P.zero.zero k hk).radius / ρ i * (P.zero.zero k hk).radial i)| < θ := by
  obtain ⟨Lc, η₀, hLc, hη₀, hR0⟩ := exists_zero_raw_alignment hΔ hβ₂ hβ₂1 hE
  have hθ2 : θ ^ 2 < 1 := by nlinarith only [hθ, hθ1]
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hδr0 : (0 : ℝ) < θ ^ 2 / (2 * 10 ^ 6) := by positivity
  have hδrθ : θ ^ 2 / (2 * 10 ^ 6) < θ ^ 2 / 10 ^ 6 := by
    apply div_lt_div_of_pos_left (by positivity) (by positivity) (by norm_num)
  have hEθ' : E < θ / 100 := by nlinarith only [hθ, hθ1, hEθ]
  refine ⟨Lc, min η₀ (min (1 / (1000 * (1000000 * Δ))) (θ ^ 2 / (2 * 10 ^ 6) / 100)), hLc,
    lt_min hη₀ (lt_min (by positivity) (by positivity)), ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂
    Ue₁ Ue₂ P hβ2 hβ1 hLmax hΛ hLΛ he hT hΛzT hσs hσθ hvθ hζ hζθ hζL hεr i hi k hk hmeet
  have hβη : β 1 ≤ η₀ := hβ1.trans (min_le_left _ _)
  have hβref : β 1 ≤ min (1 / (1000 * (1000000 * Δ))) (θ ^ 2 / (2 * 10 ^ 6) / 100) :=
    hβ1.trans (min_le_right _ _)
  obtain ⟨a₀, ha₀, hal⟩ := hR0 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz U₁ U₂ Ue₁ Ue₂ P hβ2 hβη hLmax hΛ hLΛ he hT i hi k hk hmeet
  obtain ⟨hT0, hℓ, hsmall⟩ := zero_smallness hΔ hLΛ hT
  obtain ⟨-, O, hOo, hOsub, hOc⟩ :=
    (zero_centres_unique_and_shell_of_meeting_ball P hΛ he hT0 i hℓ hsmall).2 k hk hmeet
  have hri := hρ i
  refine ⟨a₀, ha₀, hal, fun x hx w => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2, -, h4⟩ :=
      zero_radius_shell_and_ratio P hΛ he hT0 hΛzT i hℓ hsmall hk hmeet x hx
    have hdiff : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (P.zero.zero k hk).radial x :=
      (hOc.contMDiffAt (hOo.mem_nhds (hOsub hx))).mdifferentiableAt (by simp)
    have hlipρ : |ρ x - ρ i| ≤ Λ * dist x i := by
      have h := P.lipschitz_scale.dist_le_mul x i
      rwa [Real.coe_toNNReal _ hΛ, Real.dist_eq] at h
    obtain ⟨hρ1, hρ2⟩ := rho_ratio hri hΛ hlipρ hx hLΛ
    exact zero_radial_mvfderiv_close_slim_coord P hΔ hθ hθ1 hE.le hEθ hδr0 hδrθ hσs
      hσθ hζ hζθ hζL hβref hi hk ha₀ hal hx h1 h2 h4 hdiff hρ1 hρ2 w
  · have hxL : x ∈ ball i (10 ^ 6 * Δ * ρ i) := by
      refine _root_.Metric.ball_subset_ball ?_ hx
      have := Order.mul_mul_le_mul_mul (k := 95 / 100) (k' := 1) (L := 1000000 * Δ) (by norm_num)
        (by positivity) hri.le
      norm_num at this ⊢
      linarith only [this]
    have hv := slim_zero_value P hi hk ha₀ hal
      (fun x hx => P.slim_value_sgpRaw hi hx) hΔ0.le hxL
    have ht : (ρ i)⁻¹ * dist x i < 95 / 100 * (1000000 * Δ) :=
      inv_mul_dist_lt_of_mem_ball hri hx
    have hb := zero_budget (L := 1000000 * Δ) hθ (by positivity)
      (by positivity) (ht.trans_le (by nlinarith only [hΔ0])) hεr hEθ' hvθ
    exact hv.trans hb

end DifferentialGeometry.Geometry.Collapse
