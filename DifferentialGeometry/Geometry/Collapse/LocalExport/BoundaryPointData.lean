module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.RankExclusion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold Bundle
open scoped ENNReal Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

theorem completion_attained_data (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ}
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    (q : W.pieceInterior ⊤) (hq : ENNReal.ofReal 5 < distanceToBoundary W g q)
    {w r L : ℝ} (hr : 0 < r) (hr2 : r ≤ 2 * ρ q) (hL : 0 ≤ L) (hn16 : 16 ≤ n) (hnL : 8 * L ≤ n)
    (hvol : ballVolume g q.val r = ENNReal.ofReal (w * r ^ 3))
    (hsec : ∀ y ∈ riemannianBallOf g q.val (L * ρ q),
      SectionalBoundedBelowAt g y (-((L * ρ q) ^ 2)⁻¹)) :
    ballVolume ĝ q r = ENNReal.ofReal (w * r ^ 3) ∧
      ∀ y ∈ riemannianBallOf ĝ q (L * ρ q),
        SectionalBoundedBelowAt ĝ y (-((L * ρ q) ^ 2)⁻¹) := by
  have hdata_u := completion_cut_local_data (a := 4) W g (pieceInteriorMetric W g ⊤)
    (by norm_num) (fun _ _ => rfl) (ρ := 1) one_pos
  have hbudget : ∀ {C : ℝ}, 0 ≤ C → 24 * C ≤ n →
      ENNReal.ofReal (3 * C * ρ q + 4) < distanceToBoundary W g q :=
    fun hC hn => ofReal_buffer_lt_distanceToBoundary W g ρ hρ hbcp hC hn q hq
  have hU : IsOpen {x : W.pieceInterior ⊤ | ENNReal.ofReal 4 < distanceToBoundary W g x} :=
    (isOpen_lt_distanceToBoundary W g 4).preimage continuous_subtype_val
  have heqU : ∀ x ∈ {x : W.pieceInterior ⊤ |
      ENNReal.ofReal 4 < distanceToBoundary W g x},
      (pieceInteriorMetric W g ⊤).inner x = ĝ.inner x :=
    fun x hx => (heq x hx.le).symm
  have hb_r := hbudget (C := 2 / 3) (by norm_num) (by linarith)
  have hbud_r : ENNReal.ofReal (r + 4) ≤ distanceToBoundary W g q :=
    (ENNReal.ofReal_le_ofReal (by nlinarith [hρ q])).trans hb_r.le
  have himg_r : Subtype.val '' riemannianBallOf (pieceInteriorMetric W g ⊤) q r =
      riemannianBallOf g q.val r :=
    image_val_riemannianBallOf_cut W g (pieceInteriorMetric W g ⊤) (a := 4)
      (by norm_num) (fun _ _ => rfl) q hr.le hbud_r
  have hsub_r := riemannianBallOf_subset_lt_distanceToBoundary W g hr.le (by norm_num) hbud_r
  have hball_u_r : riemannianBallOf (pieceInteriorMetric W g ⊤) q r ⊆
      {x : W.pieceInterior ⊤ | ENNReal.ofReal 4 < distanceToBoundary W g x} := by
    intro y hy
    have hy' : y.val ∈ riemannianBallOf g q.val r := himg_r ▸ ⟨y, hy, rfl⟩
    exact hsub_r hy'
  have hgen_r := DifferentialGeometry.Geometry.Metric.ball_eq_and_bounds_transfer_of_eqOn_ball
    (g := pieceInteriorMetric W g ⊤) (g' := ĝ) hU heqU q hr.le hball_u_r
  have hvol_u : ballVolume (pieceInteriorMetric W g ⊤) q r = ballVolume g q.val r := by
    simpa using (hdata_u.2.2 q hr.le (by simpa using hbud_r)).1
  have hb_s := hbudget (C := L / 3) (by positivity) (by linarith)
  have hr' : 3 * (L / 3) * ρ q = L * ρ q := by ring
  rw [hr'] at hb_s
  have himg_s : Subtype.val '' riemannianBallOf (pieceInteriorMetric W g ⊤) q (L * ρ q) =
      riemannianBallOf g q.val (L * ρ q) :=
    image_val_riemannianBallOf_cut W g (pieceInteriorMetric W g ⊤) (a := 4)
      (by norm_num) (fun _ _ => rfl) q (mul_nonneg hL (hρ q).le) hb_s.le
  have hsub_s := riemannianBallOf_subset_lt_distanceToBoundary W g
    (mul_nonneg hL (hρ q).le) (by norm_num) hb_s.le
  have hball_u_s : riemannianBallOf (pieceInteriorMetric W g ⊤) q (L * ρ q) ⊆
      {x : W.pieceInterior ⊤ | ENNReal.ofReal 4 < distanceToBoundary W g x} := by
    intro y hy
    have hy' : y.val ∈ riemannianBallOf g q.val (L * ρ q) := himg_s ▸ ⟨y, hy, rfl⟩
    exact hsub_s hy'
  have hgen_s := DifferentialGeometry.Geometry.Metric.ball_eq_and_bounds_transfer_of_eqOn_ball
    (g := pieceInteriorMetric W g ⊤) (g' := ĝ) hU heqU q
    (mul_nonneg hL (hρ q).le) hball_u_s
  refine ⟨?_, ?_⟩
  · simpa only [ballVolume] using hgen_r.2.1.trans hvol_u |>.trans hvol
  · intro y hy
    let κ : ℝ := -((L * ρ q) ^ 2)⁻¹
    have hsec_u : ∀ z ∈ riemannianBallOf (pieceInteriorMetric W g ⊤) q (L * ρ q),
        SectionalBoundedBelowAt (pieceInteriorMetric W g ⊤) z κ := by
      intro z hz
      have hzU : z ∈ {x : W.pieceInterior ⊤ |
          ENNReal.ofReal 4 < distanceToBoundary W g x} := hball_u_s hz
      have hz' : z.val ∈ riemannianBallOf g q.val (L * ρ q) := himg_s ▸ ⟨z, hz, rfl⟩
      exact ((hdata_u.1 z hzU κ).1).mpr (hsec _ hz')
    exact hgen_s.2.2 κ hsec_u y hy

theorem exists_uniform_metric_model_completion {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 4 * Real.pi / 3 ∧ ∃ L₀ : ℝ, 4 ≤ L₀ ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier)
        (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤)),
        DifferentialGeometry.RiemannianMetricComplete (I := 𝓡 3) ĝ →
        (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
          ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x) →
        ∀ (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ},
        (∀ p, 0 < distanceToBoundary W g p →
          n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
            (distanceToBoundary W g p).toReal / ρ p) →
        8 * L₀ ≤ n → 16 ≤ n →
        ∀ (q : W.pieceInterior ⊤), ENNReal.ofReal 5 < distanceToBoundary W g q →
        ∀ {w r : ℝ}, 0 < w → w < w₀ → 0 < r → r ≤ 2 * ρ q →
        ballVolume g q.val r = ENNReal.ofReal (w * r ^ 3) →
        (∀ y ∈ riemannianBallOf g q.val (L₀ * ρ q),
          SectionalBoundedBelowAt g y (-((L₀ * ρ q) ^ 2)⁻¹)) →
        ∃ (Y : Type) (mY : MetricSpace Y),
          letI := mY
          ∃ y : Y, CompleteSpace Y ∧ ProperSpace Y ∧ dimH (univ : Set Y) ≤ 2 ∧
            fourPointComparison 0 (univ : Set Y) ∧
            (∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
              f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
              ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
            Nonempty (@KleinerLottApprox (W.pieceInterior ⊤) Y
              ((inducedMetricSpace ĝ).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) mY q y σ) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨w₀, hw₀, hw₀c, L₀, hL₀, hmodel⟩ :=
    exists_uniform_metric_model (I := 𝓡 3) hdim hσ hσ1
  refine ⟨w₀, hw₀, hw₀c, L₀, hL₀, ?_⟩
  intro W _ g ĝ hcomplete heq ρ hρ n hbcp hnL hn16 q hq w r hw hww hr hr2 hvol hsec
  have hcN := completeSpace_completion W ĝ hcomplete
  obtain ⟨hvolN, hsecN⟩ := completion_attained_data W g ĝ heq ρ hρ hbcp q hq hr hr2
    (by linarith) hn16 hnL hvol hsec
  exact @hmodel (W.pieceInterior ⊤) (inducedMetricSpace ĝ) _ _ _ hcN ĝ
    (inducedMetricSpace_hmetric ĝ) q (ρ q) w r (hρ q) hw hww hr hr2 hvolN hsecN

theorem completion_rank_le_two :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 4 * Real.pi / 3 ∧ ∃ L₀ : ℝ, 4 ≤ L₀ ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier)
        (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤)),
        DifferentialGeometry.RiemannianMetricComplete (I := 𝓡 3) ĝ →
        (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
          ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x) →
        ∀ (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ},
        (∀ p, 0 < distanceToBoundary W g p →
          n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
            (distanceToBoundary W g p).toReal / ρ p) →
        8 * L₀ ≤ n → 16 ≤ n →
        ∀ (q : W.pieceInterior ⊤), ENNReal.ofReal 5 < distanceToBoundary W g q →
        ∀ {w r : ℝ}, 0 < w → w < w₀ → 0 < r → r ≤ 2 * ρ q →
        ballVolume g q.val r = ENNReal.ofReal (w * r ^ 3) →
        (∀ y ∈ riemannianBallOf g q.val (L₀ * ρ q),
          SectionalBoundedBelowAt g y (-((L₀ * ρ q) ^ 2)⁻¹)) →
        (∀ ε : ℝ, ε ≤ threeSplittingExclusionThreshold.{u, 0} →
          ¬ @HasEuclideanSplitting.{u, 0} (W.pieceInterior ⊤)
            ((inducedMetricSpace ĝ).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q 3 ε) ∧
        ∀ β : ℕ → ℝ, β 3 ≤ threeSplittingExclusionThreshold.{u, 0} →
          @splittingRank.{u, 0} (W.pieceInterior ⊤)
            ((inducedMetricSpace ĝ).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q β 3 ≤ 2 := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨w₀, hw₀, hw₀c, L₀, hL₀, hrank⟩ :=
    exists_local_rank_exclusion_of_attained_volume.{u, 0} (I := 𝓡 3) hdim
  refine ⟨w₀, hw₀, hw₀c, L₀, hL₀, ?_⟩
  intro W _ g ĝ hcomplete heq ρ hρ n hbcp hnL hn16 q hq w r hw hww hr hr2 hvol hsec
  have hcN := completeSpace_completion W ĝ hcomplete
  obtain ⟨hvolN, hsecN⟩ := completion_attained_data W g ĝ heq ρ hρ hbcp q hq hr hr2
    (by linarith) hn16 hnL hvol hsec
  exact @hrank (W.pieceInterior ⊤) (inducedMetricSpace ĝ) _ _ _ hcN ĝ
    (inducedMetricSpace_hmetric ĝ) q (ρ q) w r (hρ q) hw hww hr hr2 hvolN hsecN

theorem scaledSplittingRank_completion_le_two :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 4 * Real.pi / 3 ∧ ∃ L₀ : ℝ, 4 ≤ L₀ ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier)
        (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤)),
        DifferentialGeometry.RiemannianMetricComplete (I := 𝓡 3) ĝ →
        (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
          ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x) →
        ∀ (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ},
        (∀ p, 0 < distanceToBoundary W g p →
          n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
            (distanceToBoundary W g p).toReal / ρ p) →
        8 * L₀ ≤ n → 16 ≤ n →
        ∀ {w : ℝ}, 0 < w → w < w₀ → ∀ (β : ℕ → ℝ),
        β 3 ≤ threeSplittingExclusionThreshold.{u, 0} →
        ∀ (q : W.pieceInterior ⊤), ENNReal.ofReal 5 < distanceToBoundary W g q →
        firstVolumeScale g q.val w / 2 < ρ q →
        (∀ y ∈ riemannianBallOf g q.val (L₀ * ρ q),
          SectionalBoundedBelowAt g y (-((L₀ * ρ q) ^ 2)⁻¹)) →
        @scaledSplittingRank.{u, 0} (W.pieceInterior ⊤) (inducedMetricSpace ĝ)
          (fun x => ρ x) (fun x => hρ x) β q ≤ 2 := by
  obtain ⟨w₀, hw₀, hw₀c, L₀, hL₀, hmain⟩ := completion_rank_le_two.{u}
  refine ⟨w₀, hw₀, hw₀c, L₀, hL₀, ?_⟩
  intro W _ g ĝ hcomplete heq ρ hρ n hbcp hnL hn16 w hw hww β hβ q hq hfirst hsec
  have hd : 0 < distanceToBoundary W g q.val := (zero_le).trans_lt hq
  obtain ⟨hpos, hhit, -⟩ :=
    firstVolumeScale_spec_of_distanceToBoundary_pos W g q.val hd hw (hww.trans hw₀c)
  have hvol : ballVolume g q.val (firstVolumeScale g q.val w) =
      ENNReal.ofReal (w * firstVolumeScale g q.val w ^ 3) := by
    rw [← hhit, ENNReal.ofReal_toReal (ballVolume_ne_top g _ _)]
  exact (hmain W g ĝ hcomplete heq ρ hρ hbcp hnL hn16 q hq hw hww hpos (by linarith) hvol
    hsec).2 β hβ

end DifferentialGeometry.Geometry.Collapse
