module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollar
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSupport
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarSplittingContract
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottBallTransport
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarSplittingCore
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeight
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankLocality
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgePoint
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalBinding
public import DifferentialGeometry.Geometry.Metric.LocalIsometry
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupportTransport
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Geometry.Hyperbolic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

theorem circle_value {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
    ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier) {K : ℕ} {A : ℝ → ℝ} {w₀ εB : ℝ}
      (P : BoundaryCollar W g K A w₀ εB) (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p)
      {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {Kf : ℕ} {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V n : ℝ}
      (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)),
      1 ≤ K → 0 ≤ Λ →
      (∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y) →
      (∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        ρ ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000) →
      (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
        ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) →
      (∀ p, 0 < distanceToBoundary W g p →
        n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
          (distanceToBoundary W g p).toReal / ρ p) →
      32 * η⁻¹ ≤ n → 0 < β 1 → 2 * β 1 ≤ η → w₀ ≤ β 1 ^ 2 / 1000 → εB ≤ β 1 ^ 2 / 1000 →
      10 * Λ ≤ 1 / 2 → 3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → σ⁻¹ ≤ Lmax → γ ≤ θ / 4 →
      letI := inducedMetricSpace ĝ
      ∀ (_ : CompleteSpace (W.pieceInterior ⊤)) (U₁ U₂ : Set (W.pieceInterior ⊤)),
      (∀ x ∈ U₁, ENNReal.ofReal 5 < distanceToBoundary W g x) →
      ∀ (F : LocalChartFamilyWithZeroModelsOn (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ) (fun x => ρ x)
          (fun x => hρ x) Λ β Δ σs Kf σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V U₁ U₂)
        (j : W.pieceInterior ⊤) (hj : j ∈ F.circle.centres) (bb : Fin P.cusp.count),
        (∃ x ∈ tsupport (P.block bb), riemannianEDistOf g j.val x < ENNReal.ofReal (10 * ρ j)) →
      ∃ Ab : ℝ² →L[ℝ] EuclideanSpace ℝ (Fin 1),
        Ab.comp (ContinuousLinearMap.adjoint Ab) = ContinuousLinearMap.id ℝ _ ∧
        ∀ y : W.pieceInterior ⊤, dist y j < 10 * ρ j →
          ‖EuclideanSpace.single 0 ((P.height bb y - P.height bb j) / ρ j) -
            Ab ((let c := F.circle.chart j hj;
                letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)); c.coord y) -
              (let c := F.circle.chart j hj;
                letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j));
                c.coord j))‖ < θ := by
  obtain ⟨σ, hσ, hσ1, η₀, hη₀, habs⟩ := circle_value_of_split hθ hν hν1
  refine ⟨σ, hσ, hσ1, min η₀ (1 / 2), lt_min hη₀ (by norm_num), min_le_right _ _, ?_⟩
  intro W _ g K A w₀ εB P ρ hρ Λ β Δ σs Kf σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V n ĝ hK hΛ
    hlip hcol heq hbcp hn hβ1 hβη hwβ hεβ hΛ10 hν3 hβ3 hβ2 hσL hγ hcN U₁ U₂ hU₁ F j hj bb hmeet
  let instM_BCG1 : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  set η : ℝ := min η₀ (1 / 2) with hηdef
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hηη₀ : η ≤ η₀ := min_le_left _ _
  have hρj : 0 < ρ j := hρ j
  have hβ14 : β 1 ≤ 1 / 4 := by linarith only [hβη, hη2]
  have hβ13 : β 1 ^ 3 ≤ 1 / 64 := by
    have h := pow_le_pow_left₀ hβ1.le hβ14 3
    norm_num at h ⊢
    exact h
  have hβ3pos : 0 < β 1 ^ 3 := pow_pos hβ1 3
  have hβ12 : β 1 ^ 2 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ hβ1.le hβ14 2
    norm_num at h ⊢
    exact h
  have hεB4 : εB ≤ 1 / 4 := by linarith only [hεβ, hβ12]
  have hsmall : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) < β 1 ^ 3 / 1000 := fun i q hq => by
    have := hcol i q hq
    linarith only [this, hβ3pos]
  obtain ⟨hρ2, hband⟩ := P.reference_domain hεB4 hρ hΛ hlip hsmall (L := 11) (C := 10)
    (by norm_num) (by norm_num) (by linarith only [hΛ10] : Λ * 10 ≤ 1 / 2)
    (by linarith only [hβ13] : β 1 ^ 3 / 1000 * (1000 * 11) < 1) hmeet
  have hjD : riemannianEDistOf g j.val j.val < ENNReal.ofReal (10 * ρ j) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) hρj)
  obtain ⟨q₀, -, hq₀j, hz19, hz91, hη19, hη91⟩ := hband j.val hjD
  have hρη : ρ j ≤ η ^ 3 / 2000 := by
    have h8 : (2 * β 1) ^ 3 ≤ η ^ 3 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) hβ1.le) hβη 3
    norm_num [mul_pow] at h8
    linarith only [hρ2, h8, hβ3pos]
  have hβηmono : β 1 ≤ η := by linarith only [hβ1, hβη]
  have hβsqη : β 1 ^ 2 / 1000 ≤ η ^ 2 / 1000 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ1.le hβηmono 2) (by norm_num)
  have hwη : w₀ ≤ η ^ 2 / 1000 := hwβ.trans hβsqη
  have hεη : εB ≤ η ^ 2 / 1000 := hεβ.trans hβsqη
  have hε1000 : εB ≤ 1 / 1000 := by linarith only [hεβ, hβ12]
  have hηj5 : 5 ≤ P.height bb ((P.cusp.collar bb).toFun q₀) := by
    rw [hq₀j]
    linarith only [hη19]
  have hηj95 : P.height bb ((P.cusp.collar bb).toFun q₀) ≤ 95 := by
    rw [hq₀j]
    linarith only [hη91]
  have hKL := P.exists_kleinerLott_height hK hε1000 bb q₀ hρj hη
    (by linarith only [hη2]) hwη hεη hρη
    (by linarith only [hz19]) (by linarith only [hz91]) hηj5 hηj95
  let mT : MetricSpace Topology.Torus := (inducedMetricSpace (P.cusp.collar bb).cusp.torusMetric).rescale
    ((ρ j)⁻¹ * Real.exp (-(q₀.2.val 0) / 2)) (mul_pos (inv_pos.mpr hρj) (Real.exp_pos _))
  obtain ⟨t₀, f, hf⟩ := hKL
  have hj5 : ENNReal.ofReal 5 < distanceToBoundary W g j := hU₁ j (F.circle.centres_subset hj).1
  have hη0 : 0 ≤ η⁻¹ := (inv_pos.mpr hη).le
  obtain ⟨-, hdistC⟩ := subtype_image_ball_eq_riemannianBall_and_edist_eq W g ĝ heq ρ hρ hη0 hbcp hn j hj5
  obtain ⟨himgC, -⟩ := subtype_image_ball_eq_riemannianBall_and_edist_eq W g ĝ heq ρ hρ (C := η⁻¹ / 4)
    (div_nonneg hη0 (by norm_num)) hbcp (by linarith only [hn, hη0]) j hj5
  have h4 : 4 * (η⁻¹ / 4) * ρ j = η⁻¹ * ρ j := by ring
  rw [h4] at himgC
  let mN : MetricSpace (W.pieceInterior ⊤) :=
    (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr hρj)
  let mW : MetricSpace W.Carrier :=
    (inducedMetricSpace g).rescale (ρ j)⁻¹ (inv_pos.mpr hρj)
  have hballN : @ball (W.pieceInterior ⊤)
      mN.toPseudoMetricSpace j η⁻¹ =
      @ball (W.pieceInterior ⊤) (inducedMetricSpace ĝ).toPseudoMetricSpace j (η⁻¹ * ρ j) :=
    DifferentialGeometry.Geometry.Metric.Scaling.rescale_inv_ball (inducedMetricSpace ĝ) hρj j η⁻¹
  have hballW : @ball W.Carrier
      mW.toPseudoMetricSpace j.val η⁻¹ =
      riemannianBallOf g j.val (η⁻¹ * ρ j) :=
    (DifferentialGeometry.Geometry.Metric.Scaling.rescale_inv_ball (inducedMetricSpace g) hρj j.val η⁻¹).trans
      (inducedMetricSpace_ball g j.val (η⁻¹ * ρ j))
  have hiso : ∀ x ∈ @ball (W.pieceInterior ⊤)
      mN.toPseudoMetricSpace j η⁻¹,
      ∀ y ∈ @ball (W.pieceInterior ⊤)
      mN.toPseudoMetricSpace j η⁻¹,
      @dist W.Carrier mW.toDist x.val y.val =
        @dist (W.pieceInterior ⊤) mN.toDist x y := by
    intro x hx y hy
    rw [hballN] at hx hy
    have he := hdistC x hx y hy
    rw [MetricSpace.rescale_dist, MetricSpace.rescale_dist]
    exact congrArg (fun d : ℝ => (ρ j)⁻¹ * d) (congrArg ENNReal.toReal he)
  have himg : @ball W.Carrier
      mW.toPseudoMetricSpace j.val η⁻¹ ⊆
      Subtype.val '' @ball (W.pieceInterior ⊤)
        mN.toPseudoMetricSpace j η⁻¹ := by
    rw [hballW, hballN, ← himgC]
  have himg' : @ball W.Carrier
      mW.toPseudoMetricSpace
        ((P.cusp.collar bb).toFun q₀) η⁻¹ ⊆
      Subtype.val '' @ball (W.pieceInterior ⊤)
        mN.toPseudoMetricSpace j η⁻¹ := by
    rw [hq₀j]
    exact himg
  let φ := @KleinerLottApprox.transportBall (W.pieceInterior ⊤) W.Carrier
    (WithLp 2 (ℝ × Topology.Torus)) mN mW _ _ _ η f Subtype.val j
    hq₀j.symm hiso himg'
  obtain ⟨Ab, hAb, hval⟩ := @habs (W.pieceInterior ⊤) (inducedMetricSpace ĝ) _ _ hcN _ ĝ
    (inducedMetricSpace_hmetric ĝ) (fun x => ρ x) (fun x => hρ x) Λ β Δ σs Kf σc μ b s b' s' ε γc
    βc Lmax τ γ δ εr e T V U₁ U₂ F hν3 hβ3 hβ2 hσL hγ j hj Topology.Torus mT t₀ η hηη₀ φ
  refine ⟨Ab, hAb, fun y hy => ?_⟩
  have hfy : (@KleinerLottApprox.toFun (W.pieceInterior ⊤) _
      mN _ _ _ _ φ y).fst =
      (P.height bb y - P.height bb j) / ρ j := by
    change (@KleinerLottApprox.toFun W.Carrier _
      mW _ _ _ _ f y.val).fst = _
    rw [hf, hq₀j]
  have h := hval y hy
  rw [hfy] at h
  exact h

end DifferentialGeometry.Geometry.Collapse
