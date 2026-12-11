module

public import DifferentialGeometry.Geometry.Boundary.InteriorCompletion
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.FirstScaleInterior
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCut
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryHeightBudget
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.UniformMetricModel
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankLocality
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PlanarModels

public section

set_option autoImplicit false

noncomputable section

open Set Metric Manifold Bundle
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Collapse

universe u v

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

theorem exists_uniform_metric_model_boundary {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 4 * Real.pi / 3 ∧ ∃ L₀ : ℝ, 4 ≤ L₀ ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier)
        (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤)),
        DifferentialGeometry.RiemannianMetricComplete (I := 𝓡 3) ĝ →
        (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
          ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) →
        ∀ (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ},
        (∀ p, 0 < distanceToBoundary W g p →
          n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
            (distanceToBoundary W g p).toReal / ρ p) →
        8 * L₀ ≤ n → 32 * σ⁻¹ ≤ n →
        ∀ (q : W.pieceInterior ⊤), ENNReal.ofReal 5 < distanceToBoundary W g q →
        ∀ {w r : ℝ}, 0 < w → w < w₀ → 0 < r → r ≤ 2 * ρ q →
        DifferentialGeometry.Geometry.Measure.ballVolume g q.val r = ENNReal.ofReal (w * r ^ 3) →
        (∀ y ∈ riemannianBallOf g q.val (L₀ * ρ q),
          SectionalBoundedBelowAt g y (-((L₀ * ρ q) ^ 2)⁻¹)) →
        ∃ (Y : Type) (mY : MetricSpace Y),
          letI := mY
          ∃ y : Y, CompleteSpace Y ∧ ProperSpace Y ∧ dimH (univ : Set Y) ≤ 2 ∧
            fourPointComparison 0 (univ : Set Y) ∧
            (∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
              f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
              ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
            Nonempty (@KleinerLottApprox W.Carrier Y
              ((inducedMetricSpace g).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) mY q.val y σ) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨w₀, hw₀, hw₀c, L₀, hL₀, hmodel⟩ :=
    exists_uniform_metric_model (I := 𝓡 3) hdim hσ hσ1
  refine ⟨w₀, hw₀, hw₀c, L₀, hL₀, ?_⟩
  intro W _ g ĝ hcomplete heq ρ hρ n hbcp hnL hnσ q hq w r hw hww hr hr2 hvol hsec
  have hconn := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
  let mN := inducedMetricSpace ĝ
  have hmN := inducedMetricSpace_hmetric ĝ
  have hcN : @CompleteSpace (W.pieceInterior ⊤) mN.toUniformSpace := by
    let : RiemannianBundle (fun x : W.pieceInterior ⊤ => TangentSpace (𝓡 3) x) :=
      ⟨ĝ.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
        (fun x : W.pieceInterior ⊤ => TangentSpace (𝓡 3) x) :=
      ⟨ĝ.inner, ĝ.contMDiff.continuous, fun _ _ _ => rfl⟩
    exact hcomplete.complete
  have hdata := completion_cut_local_data W g ĝ (by norm_num) heq (ρ := 1) one_pos
  obtain ⟨hsrc, hiso⟩ := completion_isometric_cut W g ĝ heq (a := 4)
  have hbudget : ∀ {C : ℝ}, 0 ≤ C → 24 * C ≤ n →
      ENNReal.ofReal (3 * C * ρ q + 4) < distanceToBoundary W g q :=
    fun hC hn => ofReal_buffer_lt_distanceToBoundary W g ρ hρ hbcp hC hn q hq
  have hvolN : DifferentialGeometry.Geometry.Measure.ballVolume ĝ q r = ENNReal.ofReal (w * r ^ 3) := by
    have hb := hbudget (C := 2 / 3) (by norm_num) (by linarith)
    have hrq : ENNReal.ofReal (r * 1 + 4) ≤ distanceToBoundary W g q :=
      (ENNReal.ofReal_le_ofReal (by nlinarith [hρ q])).trans hb.le
    have h := (hdata.2.2 q hr.le hrq).1
    rw [mul_one] at h
    rw [h, hvol]
  have hsecN : ∀ y ∈ riemannianBallOf ĝ q (L₀ * ρ q),
      SectionalBoundedBelowAt ĝ y (-((L₀ * ρ q) ^ 2)⁻¹) := by
    have hb := hbudget (C := L₀ / 3) (by positivity) (by linarith)
    have hr' : 3 * (L₀ / 3) * ρ q = L₀ * ρ q := by ring
    rw [hr'] at hb
    have hball := image_val_riemannianBallOf_cut W g ĝ (by norm_num) heq q
      (mul_nonneg (by linarith) (hρ q).le) hb.le
    have hsub := riemannianBallOf_subset_lt_distanceToBoundary W g
      (mul_nonneg (by linarith) (hρ q).le) (by norm_num) hb.le
    intro y hy
    have hy' : y.val ∈ riemannianBallOf g q.val (L₀ * ρ q) := hball ▸ ⟨y, hy, rfl⟩
    exact ((hdata.1 y (hsub hy') _).1).mpr (hsec _ hy')
  obtain ⟨Y, mY, y, hYc, hYp, hYd, hYf, hYs, ⟨f⟩⟩ :=
    @hmodel (W.pieceInterior ⊤) mN _ _ _ hcN ĝ hmN q (ρ q) w r (hρ q) hw hww hr hr2 hvolN hsecN
  refine ⟨Y, mY, y, hYc, hYp, hYd, hYf, hYs, ⟨?_⟩⟩
  set Φ := (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm with hΦ
  have hb4 := hbudget (C := 4 * σ⁻¹ / 3) (by positivity) (by linarith)
  have hr4 : 3 * (4 * σ⁻¹ / 3) * ρ q = 4 * (σ⁻¹ * ρ q) := by ring
  rw [hr4] at hb4
  have hsub4 : riemannianBallOf g q.val (4 * (σ⁻¹ * ρ q)) ⊆
      ((regionCut W g 4 : TopologicalSpace.Opens W.Carrier) : Set W.Carrier) :=
    riemannianBallOf_subset_lt_distanceToBoundary W g
      (by have := inv_pos.mpr hσ; have := hρ q; positivity) (by norm_num) hb4.le
  have hsub1 : riemannianBallOf g q.val (σ⁻¹ * ρ q) ⊆
      ((regionCut W g 4 : TopologicalSpace.Opens W.Carrier) : Set W.Carrier) :=
    (DifferentialGeometry.riemannianBallOf_mono g q.val (by nlinarith [hρ q, inv_pos.mpr hσ])).trans hsub4
  have hΦq : Φ q.val = q := DifferentialGeometry.Geometry.Boundary.interiorInclusion_symm_val W q
  have himage := image_riemannianBallOf_of_isometricOnOpen g ĝ Φ hsrc hiso hsub1
  rw [hΦq] at himage
  have hballW : @Metric.ball W.Carrier
      ((inducedMetricSpace g).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))).toPseudoMetricSpace q.val σ⁻¹ =
      riemannianBallOf g q.val (σ⁻¹ * ρ q) := by
    rw [DifferentialGeometry.Geometry.Metric.Scaling.rescale_inv_ball _ (hρ q), inducedMetricSpace_ball]
  have hballN : @Metric.ball (W.pieceInterior ⊤)
      (mN.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))).toPseudoMetricSpace q σ⁻¹ =
      riemannianBallOf ĝ q (σ⁻¹ * ρ q) := by
    rw [DifferentialGeometry.Geometry.Metric.Scaling.rescale_inv_ball _ (hρ q), inducedMetricSpace_ball]
  refine @KleinerLottApprox.pullback (W.pieceInterior ⊤) W.Carrier Y
    (mN.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q)))
    ((inducedMetricSpace g).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) mY q y σ f Φ q.val hΦq ?_ ?_
  · intro a ha b hb
    rw [hballW] at ha hb
    have h4 : σ⁻¹ * ρ q = 4 * (σ⁻¹ * ρ q) / 4 := by ring
    rw [h4] at ha hb
    have h := riemannianEDistOf_of_isometricOnOpen g ĝ Φ hsrc hiso hsub4 ha hb
    change (ρ q)⁻¹ * (riemannianEDistOf ĝ (Φ a) (Φ b)).toReal =
      (ρ q)⁻¹ * (riemannianEDistOf g a b).toReal
    rw [h]
  · rw [hballN, hballW, himage]

theorem exists_uniform_metric_model_firstScale {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 4 * Real.pi / 3 ∧ ∃ L₀ : ℝ, 4 ≤ L₀ ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier)
        (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤)),
        DifferentialGeometry.RiemannianMetricComplete (I := 𝓡 3) ĝ →
        (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
          ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) →
        ∀ (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ},
        (∀ p, 0 < distanceToBoundary W g p →
          n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
            (distanceToBoundary W g p).toReal / ρ p) →
        8 * L₀ ≤ n → 32 * σ⁻¹ ≤ n →
        ∀ (q : W.pieceInterior ⊤), ENNReal.ofReal 5 < distanceToBoundary W g q →
        ∀ {w : ℝ}, 0 < w → w < w₀ → Volume.firstVolumeScale g q.val w / 2 < ρ q →
        (∀ y ∈ riemannianBallOf g q.val (L₀ * ρ q),
          SectionalBoundedBelowAt g y (-((L₀ * ρ q) ^ 2)⁻¹)) →
        ∃ (Y : Type) (mY : MetricSpace Y),
          letI := mY
          ∃ y : Y, CompleteSpace Y ∧ ProperSpace Y ∧ dimH (univ : Set Y) ≤ 2 ∧
            fourPointComparison 0 (univ : Set Y) ∧
            (∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
              f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
              ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
            Nonempty (@KleinerLottApprox W.Carrier Y
              ((inducedMetricSpace g).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) mY q.val y σ) := by
  obtain ⟨w₀, hw₀, hw₀c, L₀, hL₀, hmain⟩ :=
    exists_uniform_metric_model_boundary.{u} hσ hσ1
  refine ⟨w₀, hw₀, hw₀c, L₀, hL₀, ?_⟩
  intro W _ g ĝ hcomplete heq ρ hρ n hbcp hnL hnσ q hq w hw hww hfirst hsec
  have hd : 0 < distanceToBoundary W g q.val := (zero_le).trans_lt hq
  obtain ⟨hpos, hhit, -⟩ :=
    firstVolumeScale_spec_of_distanceToBoundary_pos W g q.val hd hw (hww.trans hw₀c)
  have hvol : DifferentialGeometry.Geometry.Measure.ballVolume g q.val (Volume.firstVolumeScale g q.val w) =
      ENNReal.ofReal (w * Volume.firstVolumeScale g q.val w ^ 3) := by
    rw [← hhit, ENNReal.ofReal_toReal (Volume.ballVolume_ne_top g _ _)]
  exact hmain W g ĝ hcomplete heq ρ hρ hbcp hnL hnσ q hq hw hww hpos (by linarith) hvol hsec

section

variable (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
  (g : SmoothRiemannianMetric W.model W.Carrier)

theorem scaledSplittingRank_completion_eq
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (ρ : W.Carrier → ℝ) (hρ : ∀ x, 0 < ρ x) (β : ℕ → ℝ) {R : ℝ} (hR : 0 < R)
    (hβR : ∀ k ≤ 3, (β k)⁻¹ ≤ R) (q : W.pieceInterior ⊤)
    (hq : ENNReal.ofReal (4 * (R * ρ q) + 5) ≤ distanceToBoundary W g q) :
    have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
    @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingRank.{u, v} (W.pieceInterior ⊤) (inducedMetricSpace ĝ)
        (fun x => ρ x) (fun x => hρ x) β q =
      @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingRank.{u, v} W.Carrier (inducedMetricSpace g) ρ hρ β q.val := by
  have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
  have hRρ : 0 ≤ R * ρ q := (mul_pos hR (hρ q)).le
  have hq1 : ENNReal.ofReal (R * ρ q + 5) ≤ distanceToBoundary W g q :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hq
  have hball := DifferentialGeometry.Geometry.Boundary.image_val_riemannianBallOf_completion W g ĝ heq q hRρ hq1
  have hballN : @ball (W.pieceInterior ⊤) (inducedMetricSpace ĝ).toPseudoMetricSpace q
      (R * ρ q) = riemannianBallOf ĝ q (R * ρ q) := inducedMetricSpace_ball ĝ q _
  have hballW : @ball W.Carrier (inducedMetricSpace g).toPseudoMetricSpace q.val (R * ρ q) =
      riemannianBallOf g q.val (R * ρ q) := inducedMetricSpace_ball g q.val _
  refine DifferentialGeometry.Geometry.Metric.Approximation.scaledSplittingRank_eq_of_ballIsometry (inducedMetricSpace g) (inducedMetricSpace ĝ)
    Subtype.val rfl ρ hρ (fun x => ρ x) (fun x => hρ x) rfl β hR hβR ?_ ?_
  · intro x hx y hy
    rw [hballN] at hx hy
    have h4 : R * ρ q = 4 * (R * ρ q) / 4 := by ring
    rw [h4] at hx hy
    have h := DifferentialGeometry.Geometry.Boundary.riemannianEDistOf_completion_eq W g ĝ heq q (by linarith) hq hx hy
    rw [inducedMetricSpace_dist g, inducedMetricSpace_dist ĝ, h]
  · rw [hballN, hballW, hball]

end

end DifferentialGeometry.Geometry.Collapse
