module

public import DifferentialGeometry.Geometry.Boundary.InteriorCompletion
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalBinding
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundaryRegionalFamily
public import DifferentialGeometry.Analysis.Calculus.RealInequalities

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold Bundle Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

section Binding

variable (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
  (g : SmoothRiemannianMetric W.model W.Carrier)
  (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))

theorem exists_interior_chartFamily_withCircleAdaptedCentres
    {σs : ℝ} (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (K : ℕ) (hK : 5 ≤ K) (A : ℝ → ℝ) :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧
      ∀ βc γc : ℝ, 0 < βc → βc < γc / 1000 → 0 < γc → γc < 1 / 100 →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
      ∀ β₂ Δ : ℝ, 0 < β₂ → β₂ ≤ β₀ → β₂ < 1 / 100 → 100 / β₂ < Δ → Δ₀ ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ bc₀ : ℝ, 0 < bc₀ ∧
      ∀ σc ε μ τ : ℝ, 0 < σc → σc ≤ σ₀ → 0 < ε → ε < 1 / 100 → 0 < μ → μ ≤ 1 / 1000000 →
        0 < τ → τ ≤ τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 →
      ∀ s b' s' : ℝ, 0 < s → s < 1 / 100 → s < b' / 100000 → s < s' / 100000 →
        b' < 1 / (1000000 * Δ) → s' < 1 / (1000000 * Δ) →
        b' < τ * Δ / 1000000000 → s' < τ * Δ / 1000000000 → ∃ a₀ b₁ : ℝ, 0 < a₀ ∧ 0 < b₁ ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ a₂ → σ ≤ Collapse.threeSplittingExclusionThreshold.{0, 0} → σ ≤ a₀ →
      ∀ Λ : ℝ, 0 < Λ → Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * Δ) →
        100 * Δ * Λ ≤ 1 / 1000000 →
        2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 →
        Λ < s' / (100000000 * Δ ^ 2) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ →
      ∀ b : ℝ, 0 < b → b < s / 100000 → b < bc₀ → b < b₁ → 100 * Δ < b⁻¹ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ β : ℕ → ℝ, β 2 = β₂ → 0 < β 1 → β 1 < b₀ →
        β 3 ≤ Collapse.threeSplittingExclusionThreshold.{0, 0} →
      ∀ Lmax : ℝ, ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ Lbig : ℝ, L₀ ≤ Lbig → Lmax ≤ Lbig →
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier)
        (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤)),
        DifferentialGeometry.RiemannianMetricComplete (I := 𝓡 3) ĝ →
        (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ Collapse.distanceToBoundary W g x →
          ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) →
        (∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
          (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v) →
      ∀ (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p), ContMDiff W.model 𝓘(ℝ, ℝ) ∞ ρ →
        (∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y) →
        (∀ p, Volume.firstVolumeScale g p w / 2 < ρ p) →
      ∀ n : ℝ, 8 * Lbig ≤ n → 13 * Δ ≤ 10 * n → 16 ≤ n →
        (∀ p : W.Carrier,
          w / (2 * (1 + 2 / Λ) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
              (DifferentialGeometry.Geometry.Measure.ballVolume g p (ρ p)).toReal / ρ p ^ 3 ∧
          (∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ p) (hρ p)) p (n / 4),
            SectionalBoundedBelowAt (Collapse.normalizedCenterMetric g (ρ p) (hρ p)) y
              (-((n / 4) ^ 2)⁻¹)) ∧
          (∀ R : ℝ, 0 < R → 2 * R + 2 < n → ∀ k ≤ K,
            ∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ p) (hρ p)) p R,
              curvatureDerivativeNorm (Collapse.normalizedCenterMetric g (ρ p) (hρ p)) k y ≤
                (2 : ℝ) ^ (K + 2) * Collapse.boundaryDerivativeConstant A K (2 * R + 2)
                  (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
          (0 < Collapse.distanceToBoundary W g p →
            n * (Collapse.distanceToBoundary W g p).toReal / ((Collapse.distanceToBoundary W g p).toReal + 3) <
              (Collapse.distanceToBoundary W g p).toReal / ρ p)) →
      letI := inducedMetricSpace ĝ
      ∃ _ : CompleteSpace (W.pieceInterior ⊤),
      ∃ L : Collapse.ChartFamilyEOn (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ) (fun x => ρ x)
          (fun x => hρ x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ
          {x | ENNReal.ofReal 10 < Collapse.distanceToBoundary W g x}
          {x | ENNReal.ofReal 20 ≤ Collapse.distanceToBoundary W g x},
        Nonempty (∀ j (hj : j ∈ L.circle.centres),
          Collapse.CircleAdaptedCentreOn (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
            (fun x => ρ x) (fun x => hρ x) β γ
            {x | ENNReal.ofReal 10 < Collapse.distanceToBoundary W g x} L.circle j hj) := by
  obtain ⟨a₂, ha₂, hRegional⟩ := exists_regional_chartFamily_withCircleAdaptedCentres hσs hσs1 K hK
  refine ⟨a₂, ha₂, fun γ hγ hγ1 => ?_⟩
  obtain ⟨β₀, hβ₀, hβ₀a, hGamma⟩ := hRegional γ hγ hγ1
  clear hRegional
  refine ⟨β₀, hβ₀, hβ₀a, fun βc γc hβc hβγ hγc hγc1 => ?_⟩
  obtain ⟨σ₀, hσ₀, Δ₀, hΔ₀, hCentres⟩ := hGamma βc γc hβc hβγ hγc hγc1
  clear hGamma
  refine ⟨σ₀, hσ₀, Δ₀, hΔ₀, fun β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ => ?_⟩
  have hΔpos : 0 < Δ := lt_trans (div_pos (by norm_num) hβ₂) hΔ
  obtain ⟨τ₀, hτ₀, bc₀, hbc₀, hScales⟩ := hCentres β₂ Δ hβ₂ hβ₂β₀ hβ₂small hΔ hΔ₀Δ
  clear hCentres
  refine ⟨τ₀, hτ₀, bc₀, hbc₀, fun σc ε μ τ hσc hσcσ₀ hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs
    hssmall hsb' hss' hb'd hs'd hb'e hs'e => ?_⟩
  obtain ⟨a₀, b₁, ha₀, hb₁, hSmall⟩ := hScales σc ε μ τ hσc hσcσ₀ hε hε1 hμ hμ1 hτ hττ₀ hθ s b' s' hs
    hssmall hsb' hss' hb'd hs'd hb'e hs'e
  clear hScales
  refine ⟨a₀, b₁, ha₀, hb₁, fun σ hσ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend => ?_⟩
  have hσ1 : σ < 1 := hση.trans_lt (Collapse.threeSplittingExclusionThreshold_lt.trans (by norm_num))
  obtain ⟨w₀, hw₀, -, Lm, hLm, hmodel⟩ := Collapse.model_completion.{0} hσ hσ1
  refine ⟨w₀, hw₀, fun w hw hww b hb hbs hbc hbb₁ hsource => ?_⟩
  have hw' : 0 < w / (2 * (1 + 2 / Λ) ^ 3) :=
    div_pos hw (mul_pos (by norm_num)
      (pow_pos (add_pos zero_lt_one (div_pos (by norm_num) hΛ)) 3))
  let v : ℝ := w / (2 * (1 + 2 / Λ) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2)
  let Aprof : ℝ → ℝ := fun R => (2 : ℝ) ^ (K + 2) * Collapse.boundaryDerivativeConstant A K (2 * R + 2)
    (w / (2 * (1 + 2 / Λ) ^ 3))
  have hv : 0 < v :=
    div_pos hw' (lt_of_lt_of_le (by norm_num) Analysis.Calculus.eight_le_twentyFour_mul_integral_sinh_sq)
  obtain ⟨b₀, hb₀, hBeta⟩ := hSmall σ hσa hση hσa₀ Λ hΛ hΛΔ hΛ44 hlam hbudget hend v hv
    Aprof b hb hbs hbc hbb₁ hsource
  clear hSmall
  refine ⟨b₀, hb₀, fun β hβ2 hβ1 hβ1b hβ3 Lmax => ?_⟩
  obtain ⟨L₀, hL₀, hRadius⟩ := hBeta β hβ2 hβ1 hβ1b hβ3 Lmax
  clear hBeta
  refine ⟨max L₀ Lm, lt_max_of_lt_left hL₀, fun Lbig hLbig hLmax W _ g ĝ hcomp heq hle ρ hρ hρsm
    hlip hfirst n hn8 hΔn hn16 hdata => ?_⟩
  as_aux_lemma =>
    let mX : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
    have hcN : CompleteSpace (W.pieceInterior ⊤) := Collapse.completeSpace_completion W ĝ hcomp
    have hpN : ProperSpace (W.pieceInterior ⊤) :=
      inducedMetricSpace_properSpace_of_riemannianMetricComplete hcomp
    obtain ⟨o⟩ := Boundary.nonempty_interiorOrientation W
    have hL₀b : L₀ ≤ Lbig := (le_max_left _ _).trans hLbig
    have hLmb : Lm ≤ Lbig := (le_max_right _ _).trans hLbig
    have hnLm : 8 * Lm ≤ n :=
      (mul_le_mul_of_nonneg_left hLmb (by norm_num : (0 : ℝ) ≤ 8)).trans hn8
    have hn8' : (8 : ℝ) ≤ n := (by norm_num : (8 : ℝ) ≤ 16).trans hn16
    have hbcp : ∀ p, 0 < Collapse.distanceToBoundary W g p →
        n * (Collapse.distanceToBoundary W g p).toReal / ((Collapse.distanceToBoundary W g p).toReal + 3) <
          (Collapse.distanceToBoundary W g p).toReal / ρ p := fun p => (hdata p).2.2.2
    have hpos5 : ∀ q : W.pieceInterior ⊤, ENNReal.ofReal 10 < Collapse.distanceToBoundary W g q →
        ENNReal.ofReal 5 < Collapse.distanceToBoundary W g q := fun q hq =>
      lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 10)).mpr
        (by norm_num : (5 : ℝ) < 10)) hq
    have hpt : ∀ q : W.pieceInterior ⊤, ENNReal.ofReal 10 < Collapse.distanceToBoundary W g q →
        (∀ L, 0 < L → L ≤ Lbig →
          ∀ y ∈ @Metric.ball _ (inducedMetricSpace ĝ).toPseudoMetricSpace q (L * ρ q),
            SectionalBoundedBelowAt ĝ y (-((L * ρ q) ^ 2)⁻¹)) ∧
        v ≤ (DifferentialGeometry.Geometry.Measure.ballVolume (Collapse.normalizedCenterMetric ĝ (ρ q) (hρ q)) q 1).toReal ∧
        (∀ R, 0 < R → R ≤ Lbig → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric ĝ (ρ q) (hρ q)) q R,
            curvatureDerivativeNorm (Collapse.normalizedCenterMetric ĝ (ρ q) (hρ q)) k y ≤ Aprof R) := by
      intro q hq
      exact Collapse.regional_point_data W g ĝ heq q (hpos5 q hq) (hρ q) (Aprof := Aprof)
        (hbcp q ((zero_le).trans_lt (hpos5 q hq))) (hdata q).1 (hdata q).2.1 (hdata q).2.2.1 hn8 hn8'
    refine ⟨hcN, ?_⟩
    exact hRadius Lbig hL₀b hLmax (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ) o
      (fun x => ρ x) (fun x => hρ x) (Collapse.contMDiff_comp_val W hρsm)
      (Collapse.lipschitzWith_comp_val_completion W g ĝ hle hlip)
      {x | ENNReal.ofReal 10 < Collapse.distanceToBoundary W g x}
      {x | ENNReal.ofReal 20 ≤ Collapse.distanceToBoundary W g x}
      {x | ENNReal.ofReal 10 ≤ Collapse.distanceToBoundary W g x}
      (DifferentialGeometry.Geometry.Boundary.isCompact_le_distanceToBoundary W g (by norm_num))
      (fun x (hx : ENNReal.ofReal 10 < Collapse.distanceToBoundary W g x) => show
        ENNReal.ofReal 10 ≤ Collapse.distanceToBoundary W g x from le_of_lt hx)
      (fun x (hx : ENNReal.ofReal 20 ≤ Collapse.distanceToBoundary W g x) => show
        ENNReal.ofReal 10 < Collapse.distanceToBoundary W g x from lt_of_lt_of_le
          ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 20)).mpr
            (by norm_num : (10 : ℝ) < 20)) hx)
      (Collapse.margin_completion W g ĝ hle ρ hρ hΔpos.le hΔn hbcp)
      (fun p hp => hmodel W g ĝ hcomp heq ρ hρ hbcp hnLm hn16 hw hww hfirst
        (fun q => (hdata q).2.1) p (hpos5 p hp))
      (fun p hp => (hpt p hp).1) (fun p hp => (hpt p hp).2.1) (fun p hp => (hpt p hp).2.2)

end Binding

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport
