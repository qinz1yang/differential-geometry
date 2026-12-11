module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.RankExclusion
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCompletionCore
public import DifferentialGeometry.Geometry.Metric.DistanceToBoundary
public import DifferentialGeometry.Geometry.Collapse.StrongEdgeRiemannian

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold Bundle Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

section Binding

variable (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
  (g : SmoothRiemannianMetric W.model W.Carrier)
  (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))

omit [ConnectedSpace W.Carrier] in
theorem contMDiff_comp_val {ρ : W.Carrier → ℝ} (hρ : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ ρ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x : W.pieceInterior ⊤ => ρ x) :=
  hρ.comp (Volume.BishopGromovBoundaryBuffer.isLocalDiffeomorph_pieceInterior_val W ⊤).contMDiff

theorem lipschitzWith_comp_val_completion
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    {ρ : W.Carrier → ℝ} {Λ : ℝ}
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y) :
    @LipschitzWith (W.pieceInterior ⊤) ℝ (inducedMetricSpace ĝ).toPseudoEMetricSpace _
      (Real.toNNReal Λ) (fun x => ρ x) := by
  intro x y
  have : Nonempty (W.pieceInterior ⊤) := ⟨x⟩
  rw [edist_dist, Real.dist_eq]
  exact (hlip x y).trans (mul_le_mul' (le_of_eq rfl)
    (DifferentialGeometry.Geometry.Boundary.riemannianEDistOf_val_le_completion W g ĝ hle x y))

theorem ofReal_ten_lt_of_near
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    (v z : W.pieceInterior ⊤) {ρv V m n : ℝ} (hρv : 0 < ρv) (hV : 0 ≤ V) (hm : 0 < m)
    (hVn : 13 * V ≤ m * n)
    (hbcp : n * (distanceToBoundary W g v).toReal / ((distanceToBoundary W g v).toReal + 3) <
      (distanceToBoundary W g v).toReal / ρv)
    (hz : ENNReal.ofReal (10 + m) ≤ distanceToBoundary W g z)
    (hvz : riemannianEDistOf ĝ v z < ENNReal.ofReal (V * ρv)) :
    ENNReal.ofReal 10 < distanceToBoundary W g v := by
  by_contra h10
  have hD10 : distanceToBoundary W g v ≤ ENNReal.ofReal 10 := not_lt.mp h10
  have htop : distanceToBoundary W g v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD10
  set d := (distanceToBoundary W g v).toReal with hd
  have hd10 : d ≤ 10 := by
    rw [hd, ← ENNReal.ofReal_le_ofReal_iff (by norm_num), ENNReal.ofReal_toReal htop]
    exact hD10
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hnρ : n * ρv < 13 := by
    rw [div_lt_div_iff₀ (by linarith) hρv] at hbcp
    nlinarith
  have hVρ : V * ρv < m := by
    have hV0 : 0 ≤ V := hV
    have h1 : 13 * (V * ρv) ≤ m * (n * ρv) := by
      nlinarith [mul_le_mul_of_nonneg_right hVn hρv.le]
    have h2 : m * (n * ρv) < m * 13 := mul_lt_mul_of_pos_left hnρ hm
    nlinarith [hV0]
  have hdist := (DifferentialGeometry.Geometry.Boundary.riemannianEDistOf_val_le_completion W g ĝ hle v z).trans_lt hvz
  let em : PseudoEMetricSpace W.Carrier := (inducedEMetricSpace g).toPseudoEMetricSpace
  have hbd (x : W.Carrier) :
      @Metric.infEDist W.Carrier em x (W.model.boundary W.Carrier) =
        distanceToBoundary W g x := by
    rw [Metric.infEDist, distanceToBoundary]
    simp only [iInf_subtype]
    rfl
  have hz' : ENNReal.ofReal (10 + m) ≤
      @Metric.infEDist W.Carrier em z.val (W.model.boundary W.Carrier) := by
    rw [hbd]
    exact hz
  have hv' : @edist W.Carrier em.toEDist v.val z.val < ENNReal.ofReal m := by
    change riemannianEDistOf g v.val z.val < ENNReal.ofReal m
    exact hdist.trans_le (ENNReal.ofReal_le_ofReal hVρ.le)
  have hres := @DifferentialGeometry.Geometry.Metric.lt_infEDist_of_le_infEDist_of_edist_lt
    W.Carrier em (W.model.boundary W.Carrier) z.val v.val (10 + m) m
    hm (by linarith) hz' hv'
  have hres' : ENNReal.ofReal 10 < distanceToBoundary W g v.val := by
    rw [← hbd]
    have hc : 10 + m - m = (10 : ℝ) := by ring
    simpa only [hc] using hres
  exact h10 hres'

theorem margin_completion
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {Δ n : ℝ} (hΔ : 0 ≤ Δ) (hΔn : 13 * Δ ≤ 10 * n)
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p) :
    letI := inducedMetricSpace ĝ
    ∀ p ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}, ∀ a,
      dist a p < Δ * ρ a →
        a ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 10 < distanceToBoundary W g x} := by
  let _ := inducedMetricSpace ĝ
  intro p hp a hap
  obtain ⟨s, hs, hsD⟩ := DifferentialGeometry.Geometry.Boundary.exists_pos_ofReal_le_distanceToBoundary W g a
  have hDa : 0 < distanceToBoundary W g a := (ENNReal.ofReal_pos.mpr hs).trans_le hsD
  have hvz : riemannianEDistOf ĝ a p < ENNReal.ofReal (Δ * ρ a) := by
    rw [inducedMetricSpace_hmetric ĝ a p]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr hap
  refine ofReal_ten_lt_of_near W g ĝ hle a p (hρ a) hΔ (by norm_num : (0 : ℝ) < 10)
    (by linarith) (hbcp a hDa) ?_ hvz
  have h20 : (10 : ℝ) + 10 = 20 := by norm_num
  rw [h20]
  exact hp

omit [ConnectedSpace W.Carrier] in
theorem sectional_of_normalized_buffer {p : W.Carrier} {r n L : ℝ} (hr : 0 < r)
    (hsec : ∀ y ∈ riemannianBallOf (normalizedCenterMetric g r hr) p (n / 4),
      SectionalBoundedBelowAt (normalizedCenterMetric g r hr) y (-((n / 4) ^ 2)⁻¹))
    (hL : 0 < L) (hLn : L ≤ n / 4) :
    ∀ y ∈ riemannianBallOf g p (L * r), SectionalBoundedBelowAt g y (-((L * r) ^ 2)⁻¹) := by
  intro y hy
  have hy' : y ∈ riemannianBallOf (normalizedCenterMetric g r hr) p (n / 4) := by
    rw [normalizedCenterMetric_ball]
    exact riemannianBallOf_mono _ _ (mul_le_mul_of_nonneg_right hLn hr.le) hy
  have h := hsec y hy'
  rw [normalizedCenterMetric_eq_scaleMetric, SectionalBoundedBelowAt.scaleMetric_iff] at h
  refine h.mono ?_
  have hLr : 0 < L * r := mul_pos hL hr
  have hsq : ((n / 4) ^ 2)⁻¹ * r⁻¹ ^ 2 ≤ ((L * r) ^ 2)⁻¹ := by
    have he : ((n / 4) ^ 2)⁻¹ * r⁻¹ ^ 2 = ((n / 4 * r) ^ 2)⁻¹ := by
      rw [mul_pow, mul_inv, inv_pow]
    rw [he]
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ hLr.le
    exact mul_le_mul_of_nonneg_right hLn hr.le
  linarith

theorem regional_point_data
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (q : W.pieceInterior ⊤) (hq : ENNReal.ofReal 5 < distanceToBoundary W g q)
    {r n v Lbig : ℝ} (hr : 0 < r) {K : ℕ} {Aprof : ℝ → ℝ}
    (hbcp : n * (distanceToBoundary W g q).toReal / ((distanceToBoundary W g q).toReal + 3) <
      (distanceToBoundary W g q).toReal / r)
    (hvol : v ≤ (DifferentialGeometry.Geometry.Measure.ballVolume g q.val r).toReal / r ^ 3)
    (hsec : ∀ y ∈ riemannianBallOf (normalizedCenterMetric g r hr) q.val (n / 4),
      SectionalBoundedBelowAt (normalizedCenterMetric g r hr) y (-((n / 4) ^ 2)⁻¹))
    (hder : ∀ R, 0 < R → 2 * R + 2 < n → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (normalizedCenterMetric g r hr) q.val R,
        curvatureDerivativeNorm (normalizedCenterMetric g r hr) k y ≤ Aprof R)
    (hL8 : 8 * Lbig ≤ n) (hn8 : 8 ≤ n) :
    (∀ L, 0 < L → L ≤ Lbig →
      ∀ y ∈ @Metric.ball _ (inducedMetricSpace ĝ).toPseudoMetricSpace q (L * r),
        SectionalBoundedBelowAt ĝ y (-((L * r) ^ 2)⁻¹)) ∧
    v ≤ (DifferentialGeometry.Geometry.Measure.ballVolume (normalizedCenterMetric ĝ r hr) q 1).toReal ∧
    (∀ R, 0 < R → R ≤ Lbig → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (normalizedCenterMetric ĝ r hr) q R,
        curvatureDerivativeNorm (normalizedCenterMetric ĝ r hr) k y ≤ Aprof R) := by
  have hnpos : 0 < n := by linarith
  refine ⟨fun L hL hLL y hy => ?_, ?_, fun R hR hRL k hk y hy => ?_⟩
  · have hpd := completion_pair_data W g ĝ heq q hq hr hbcp (R := n / 8) (by positivity)
      (by linarith)
    have hsecN := hpd.2.1 (-((n / 4) ^ 2)⁻¹) (fun y' hy' => hsec y'
      (riemannianBallOf_mono _ _ (by linarith) hy'))
    rw [inducedMetricSpace_ball ĝ q _] at hy
    have hy' : y ∈ riemannianBallOf (normalizedCenterMetric ĝ r hr) q (n / 8) := by
      rw [normalizedCenterMetric_ball]
      exact riemannianBallOf_mono _ _ (mul_le_mul_of_nonneg_right (by linarith) hr.le) hy
    have h := hsecN y hy'
    rw [normalizedCenterMetric_eq_scaleMetric, SectionalBoundedBelowAt.scaleMetric_iff] at h
    refine h.mono ?_
    have hLr : 0 < L * r := mul_pos hL hr
    have hLn : L ≤ n / 4 := by linarith
    have hsq : ((n / 4) ^ 2)⁻¹ * r⁻¹ ^ 2 ≤ ((L * r) ^ 2)⁻¹ := by
      have he : ((n / 4) ^ 2)⁻¹ * r⁻¹ ^ 2 = ((n / 4 * r) ^ 2)⁻¹ := by
        rw [mul_pow, mul_inv, inv_pow]
      rw [he]
      apply inv_anti₀ (by positivity)
      apply pow_le_pow_left₀ hLr.le
      exact mul_le_mul_of_nonneg_right hLn hr.le
    linarith
  · have hpd := completion_pair_data W g ĝ heq q hq hr hbcp (R := 1) zero_le_one
      (by linarith)
    rw [hpd.2.2.2, ballVolume_normalizedCenterMetric_one finrank_euclideanSpace_fin g hr]
    exact hvol
  · have hpd := completion_pair_data W g ĝ heq q hq hr hbcp (R := R) hR.le (by linarith)
    exact hpd.2.2.1 K (Aprof R) (fun k' hk' y' hy' => hder R hR (by linarith) k' hk' y' hy')
      k hk y hy

theorem model_completion {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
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
        8 * L₀ ≤ n → 16 ≤ n → ∀ {w : ℝ}, 0 < w → w < w₀ →
        (∀ p, Volume.firstVolumeScale g p w / 2 < ρ p) →
        (∀ p : W.Carrier,
          ∀ y ∈ riemannianBallOf (normalizedCenterMetric g (ρ p) (hρ p)) p (n / 4),
            SectionalBoundedBelowAt (normalizedCenterMetric g (ρ p) (hρ p)) y
              (-((n / 4) ^ 2)⁻¹)) →
        ∀ (q : W.pieceInterior ⊤), ENNReal.ofReal 5 < distanceToBoundary W g q →
        ∃ (C : Type) (mC : MetricSpace C) (c : C), letI := mC
          CompleteSpace C ∧ ProperSpace C ∧ dimH (univ : Set C) ≤ 2 ∧
          fourPointComparison 0 (univ : Set C) ∧
          (∀ a b : C, ∃ f : Icc (0 : ℝ) 1 → C, Continuous f ∧
            f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
            ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
          Nonempty (@KleinerLottApprox (W.pieceInterior ⊤) C
            ((inducedMetricSpace ĝ).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) mC q c σ) := by
  obtain ⟨w₀, hw₀, hw₀c, L₀, hL₀, hmodel⟩ := exists_uniform_metric_model_completion.{u} hσ hσ1
  refine ⟨w₀, hw₀, hw₀c, L₀, hL₀, ?_⟩
  intro W _ g ĝ hcomp heq ρ hρ n hbcp hnL hn16 w hw hww hfirst hsecN q hq
  have hd : 0 < distanceToBoundary W g q.val := (zero_le).trans_lt hq
  obtain ⟨hpos, hhit, -⟩ :=
    firstVolumeScale_spec_of_distanceToBoundary_pos W g q.val hd hw (hww.trans hw₀c)
  have hvol : DifferentialGeometry.Geometry.Measure.ballVolume g q.val (Volume.firstVolumeScale g q.val w) =
      ENNReal.ofReal (w * Volume.firstVolumeScale g q.val w ^ 3) := by
    rw [← hhit, ENNReal.ofReal_toReal (Volume.ballVolume_ne_top g _ _)]
  have hsec := sectional_of_normalized_buffer W g (p := q.val) (hρ q) (hsecN q.val)
    (L := L₀) ((by norm_num : (0 : ℝ) < 4).trans_le hL₀)
    (by linarith only [hL₀, hnL])
  exact hmodel W g ĝ hcomp heq ρ hρ hbcp hnL hn16 q hq hw
    hww hpos (by linarith only [hfirst q.val]) hvol hsec

end Binding

theorem exists_strong_edge_density_boundary {Δ β₂ s : ℝ} (hβ₂ : 0 < β₂)
    (hβ₂small : β₂ < 1 / 100) (hΔ : 100 / β₂ < Δ) (hs : 0 < s) (hssmall : s < 1 / 100) :
    ∃ bD : ℝ → ℝ, (∀ βE : ℝ, 0 < βE → βE < 1 / 100 → 0 < bD βE) ∧
      ∃ wD : ℝ, 0 < wD ∧ ∃ LD : ℝ, 4 ≤ LD ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier)
        (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤)),
        DifferentialGeometry.RiemannianMetricComplete (I := 𝓡 3) ĝ →
        (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
          ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) →
        (∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
          (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v) →
        ∀ (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ},
        (∀ p, 0 < distanceToBoundary W g p →
          n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
            (distanceToBoundary W g p).toReal / ρ p) →
        8 * LD ≤ n → 16 ≤ n → ∀ {w : ℝ}, 0 < w → w < wD →
        (∀ p, Volume.firstVolumeScale g p w / 2 < ρ p) →
        (∀ p : W.Carrier,
          ∀ y ∈ riemannianBallOf (normalizedCenterMetric g (ρ p) (hρ p)) p (n / 4),
            SectionalBoundedBelowAt (normalizedCenterMetric g (ρ p) (hρ p)) y
              (-((n / 4) ^ 2)⁻¹)) →
        ∀ {Λ : ℝ}, (∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤
          ENNReal.ofReal Λ * riemannianEDistOf g x y) → Λ < 1 / (1000000 * Δ) →
        ∀ βE : ℝ, 0 < βE → βE < 1 / 100 → ∀ β : ℕ → ℝ, β 2 = β₂ → β 1 < bD βE →
        ∀ p : W.pieceInterior ⊤, ENNReal.ofReal 5 < distanceToBoundary W g p →
        p ∈ @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingStratum.{0, 0} (W.pieceInterior ⊤) (inducedMetricSpace ĝ)
          (fun x => ρ x) (fun x => hρ x) β 1 →
        ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
          Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
          Nonempty (@KleinerLottApprox (W.pieceInterior ⊤) (WithLp 2 (ℝ × Z))
            ((inducedMetricSpace ĝ).rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p
            (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) →
        ∀ (b' s' : ℝ) (q : W.pieceInterior ⊤), b' < 1 / 100000000 → s' < 1 / 100000000 →
          @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{0, 0} (W.pieceInterior ⊤)
            ((inducedMetricSpace ĝ).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q Δ b' s' →
          @dist (W.pieceInterior ⊤) (inducedMetricSpace ĝ).toDist q p < 10 * Δ * ρ p →
          ∃ a : W.pieceInterior ⊤, @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{0, 0} (W.pieceInterior ⊤)
              ((inducedMetricSpace ĝ).rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))) a Δ βE s ∧
            @dist (W.pieceInterior ⊤) (inducedMetricSpace ĝ).toDist q a < ρ a := by
  obtain ⟨a₀, ha₀, hpar⟩ := exists_strong_edge_density_riemannian.{0, 0, 0, 0}
    (I := 𝓘(ℝ, E3)) hβ₂ hβ₂small hΔ hs hssmall
  choose! bD hbD hdata using hpar
  obtain ⟨wD, hwD, -, LD, hLD, hmodel⟩ := model_completion.{0} (σ := min a₀ (1 / 2))
    (lt_min ha₀ (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨bD, hbD, wD, hwD, LD, hLD, ?_⟩
  intro W _ g ĝ hcomp heq hle ρ hρ n hbcp hnL hn16 w hw hww hfirst hsecN Λ hlip hΛ βE hβE hβE' β
    hβ2 hβ1 p hp5 hp hns b' s' q hb' hs' hq hqp
  let _ := inducedMetricSpace ĝ
  have _ : CompleteSpace (W.pieceInterior ⊤) := completeSpace_completion W ĝ hcomp
  have hΔpos : 0 < Δ := lt_trans (div_pos (by norm_num) hβ₂) hΔ
  have hΛc : ((Real.toNNReal Λ : NNReal) : ℝ) < 1 / (1000000 * Δ) := by
    rw [Real.coe_toNNReal']
    exact max_lt hΛ (by positivity)
  obtain ⟨C, mC, c, _hcC, -, hdimC, hcompC, hsegC, hf⟩ :=
    hmodel W g ĝ hcomp heq ρ hρ hbcp hnL hn16 hw hww hfirst hsecN p hp5
  let _ := mC
  exact (hdata βE hβE hβE' (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ) (Real.toNNReal Λ)
    (fun x => ρ x) (fun x => hρ x) (lipschitzWith_comp_val_completion W g ĝ hle hlip) hΛc β
    hβ2 hβ1 p hp (fun Z _ z hbdd hdiam hne => hns ⟨Z, _, z, hbdd, hdiam, hne⟩) C c
    (min a₀ (1 / 2)) hsegC hdimC hcompC (min_le_left _ _) hf).2 b' s' q hb' hs' hq hqp

end DifferentialGeometry.Geometry.Collapse
