module

public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroModelFamilyAtSuccessor
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroModelFamilyExistence
public import DifferentialGeometry.Geometry.Metric.Scaling.RescaledBalls

public section

section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric Function Manifold
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

theorem zero_test_domains {X : Type*} (m : MetricSpace X) {c q : X} {R ρq b ζ T Λ' : ℝ}
    (hR : 0 < R) (hρq : 0 < ρq) (hq : @dist X m.toDist c q ≤ 10 * R) (hloc : T / 20 ≤ R / ρq)
    (hΛT : 20 * Λ' ≤ T)
    (hbΛ : b⁻¹ ≤ Λ') (hζΛ : ζ⁻¹ ≤ Λ') :
    (∀ x ∈ @ball X (m.rescale ρq⁻¹ (inv_pos.mpr hρq)).toPseudoMetricSpace q b⁻¹,
      x ∈ @ball X m.toPseudoMetricSpace c (11 * R)) ∧
    ∀ (lam : ℝ) (hlam : 0 < lam), Λ' ≤ lam →
      ∀ x ∈ @ball X ((m.rescale R⁻¹ (inv_pos.mpr hR)).rescale lam hlam).toPseudoMetricSpace q
        ζ⁻¹, x ∈ @ball X m.toPseudoMetricSpace c (11 * R) := by
  have h := DifferentialGeometry.Metric.ball_rescale_subset_ball_of_le m hR hρq hq hloc hΛT hbΛ hζΛ
  refine ⟨?_, ?_⟩
  · intro x hx
    change @dist X m.toDist x c < 11 * R
    apply h.1
    change @dist X (m.rescale ρq⁻¹ (inv_pos.mpr hρq)).toDist x q < b⁻¹ at hx
    exact hx
  · intro lam hlam hlamΛ x hx
    change @dist X m.toDist x c < 11 * R
    apply h.2 lam hlam hlamΛ
    change @dist X ((m.rescale R⁻¹ (inv_pos.mpr hR)).rescale lam hlam).toDist x q < ζ⁻¹ at hx
    exact hx

section Transport

variable (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
  (g : SmoothRiemannianMetric W.model W.Carrier)
  (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))

theorem zero_ball_transport
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n V : ℝ} (hV : 0 ≤ V)
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    (hn : 12800 * V ≤ n) (c : W.pieceInterior ⊤)
    (hc : ENNReal.ofReal 5 < distanceToBoundary W g c) {R : ℝ} (hR : 0 < R)
    (hRV : R ≤ V * ρ c) :
    letI := inducedMetricSpace ĝ
    Subtype.val '' Metric.ball c R = riemannianBallOf g c.val R ∧
      Subtype.val '' Metric.ball c (400 * R) = riemannianBallOf g c.val (400 * R) ∧
      (∀ y ∈ Metric.ball c (400 * R), ∀ z ∈ Metric.ball c (400 * R),
        riemannianEDistOf g y.val z.val = edist y z) ∧
      ∀ y ∈ riemannianBallOf g c.val (400 * R), ENNReal.ofReal 4 < distanceToBoundary W g y := by
  let _ := inducedMetricSpace ĝ
  have hb := ofReal_buffer_lt_distanceToBoundary W g ρ hρ hbcp (C := 1600 * V / 3)
    (by positivity) (by linarith) c hc
  have hbig : 1600 * R ≤ 3 * (1600 * V / 3) * ρ c := by
    have he : 3 * (1600 * V / 3) * ρ c = 1600 * (V * ρ c) := by ring
    rw [he]
    linarith
  have hq : ∀ r : ℝ, r ≤ 1600 * R → ENNReal.ofReal (r + 4) ≤ distanceToBoundary W g c :=
    fun r hr => le_trans (ENNReal.ofReal_le_ofReal (by linarith)) hb.le
  refine ⟨?_, ?_, fun y hy z hz => ?_, ?_⟩
  · rw [inducedMetricSpace_ball ĝ c R]
    exact image_val_riemannianBallOf_cut W g ĝ (by norm_num) heq c hR.le
      (hq R (by linarith))
  · rw [inducedMetricSpace_ball ĝ c (400 * R)]
    exact image_val_riemannianBallOf_cut W g ĝ (by norm_num) heq c (by positivity)
      (hq (400 * R) (by linarith))
  · rw [inducedMetricSpace_ball ĝ c _] at hy hz
    have h4 : 400 * R = 1600 * R / 4 := by ring
    rw [h4] at hy hz
    rw [inducedMetricSpace_edist ĝ y z]
    exact (riemannianEDistOf_cut_eq W g ĝ (by norm_num) heq c (by positivity)
      (hq (1600 * R) le_rfl) hy hz).symm
  · exact riemannianBallOf_subset_lt_distanceToBoundary W g (by positivity)
      (by norm_num) (hq (400 * R) (by linarith))

theorem zero_curvature_transport
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    {c : W.pieceInterior ⊤} {R κ : ℝ} (hR : 0 ≤ R)
    (hq : ENNReal.ofReal (400 * R + 4) ≤ distanceToBoundary W g c)
    (hsec : ∀ y ∈ @Metric.ball _ (inducedMetricSpace ĝ).toPseudoMetricSpace c (400 * R),
      Comparison.SectionalBoundedBelowAt ĝ y κ) :
    ∀ y ∈ riemannianBallOf g c.val (400 * R), Comparison.SectionalBoundedBelowAt g y κ := by
  intro y hy
  have hD := riemannianBallOf_subset_lt_distanceToBoundary W g (by positivity)
    (by norm_num) hq hy
  rw [← image_val_riemannianBallOf_cut W g ĝ (by norm_num) heq c (by positivity) hq] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  have hy'' : y' ∈ @Metric.ball _ (inducedMetricSpace ĝ).toPseudoMetricSpace c (400 * R) := by
    rw [inducedMetricSpace_ball ĝ c _]
    exact hy'
  exact ((completion_cut_local_data W g ĝ (a := 4) (by norm_num) heq one_pos).1 y' hD
    κ).1.mp (hsec y' hy'')

end Transport

theorem eventually_zeroModelFamilyOn_certified_gBalls_boundary :
    ∃ δStar > 0, ∀ (K : ℕ), 10 ≤ K → ∀ (A : ℝ → ℝ),
      (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ {β : ℕ → ℝ}, 0 < β 1 → β 1 < 1 → ∀ {ζ cap : ℝ}, β 1 < ζ → ζ < 1 → 0 < cap →
      ∃ εr δ' Λ' : ℝ, 0 < εr ∧ εr < 1 / 4 ∧ εr < cap ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ {T : ℝ}, 0 < T → 20 * Λ' ≤ T →
      ∀ {e : ℝ}, 0 < e → e < 1 / 40 →
      ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < 4 * Real.pi / 3 →
      ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ n)),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ n)) →
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ n)) →
      ∀ (ĝ : ∀ n, SmoothRiemannianMetric (𝓡 3) ((W n).pieceInterior ⊤))
        (hcomp : ∀ n, DifferentialGeometry.RiemannianMetricComplete (I := 𝓡 3) (ĝ n)),
        (∀ n (x : (W n).pieceInterior ⊤), ENNReal.ofReal 4 ≤ distanceToBoundary (W n) (g n) x →
          (ĝ n).inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric (W n) (g n) ⊤).inner x) →
        (∀ n (x : (W n).pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
          (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric (W n) (g n) ⊤).inner x v v ≤ (ĝ n).inner x v v) →
      ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ᶠ n in atTop,
        letI := inducedMetricSpace (ĝ n)
        ∀ (ρ : (W n).Carrier → ℝ) (hρ : ∀ p, 0 < ρ p), Continuous ρ →
        (∀ p, ρ p < 2 * Comparison.Volume.firstVolumeScale (g n) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) →
        (∀ (i : Fin (B n).count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
          ρ (((B n).collar i).toFun q) ≤ β 1 ^ 3 / 2000) →
        ∃ (N C : (W n).pieceInterior ⊤ → Type) (_ : ∀ a, MetricSpace (N a))
          (_ : ∀ a, ChartedSpace E3 (N a)) (_ : ∀ a, MetricSpace (C a)) (o : ∀ a, C a),
          ∃ F : ZeroModelFamilyOn I3 ((W n).pieceInterior ⊤) (ĝ n) (fun x => ρ x)
            (fun x => hρ x) β N C o δ εr e T V
            {x | ENNReal.ofReal 10 < distanceToBoundary (W n) (g n) x},
          (∀ z (hz : z ∈ F.centres),
            Subtype.val '' Metric.ball z (F.zero z hz).radius =
              riemannianBallOf (g n) z.val (F.zero z hz).radius) ∧
          (∀ c (hc : c ∈ F.centres), ∀ q, dist c q ≤ 10 * (F.zero c hc).radius →
            T / 20 ≤ (F.zero c hc).radius / ρ q) ∧
          (∀ c (hc : c ∈ F.centres), ∀ y ∈ ball c (400 * (F.zero c hc).radius),
            Comparison.SectionalBoundedBelowAt (ĝ n) y (-((1 / 60) ^ 2 * ((F.zero c hc).radius)⁻¹ ^ 2))) ∧
          (∀ c (hc : c ∈ F.centres), ∀ q, (F.zero c hc).radius / 10 ≤ dist c q →
            dist c q ≤ 10 * (F.zero c hc).radius →
            ∃ (Zf : Type) (mZ : MetricSpace Zf), letI := mZ
              ∃ (z : Zf) (Fk : @KleinerLottApprox ((W n).pieceInterior ⊤)
                (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Zf))
                ((inducedMetricSpace (ĝ n)).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) inferInstance
                q (WithLp.toLp 2 (0, z)) (β 1)),
                ∀ x : (W n).pieceInterior ⊤, (@KleinerLottApprox.toFun ((W n).pieceInterior ⊤)
                  (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Zf))
                  ((inducedMetricSpace (ĝ n)).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) inferInstance
                  q (WithLp.toLp 2 (0, z)) (β 1) Fk x).fst = WithLp.toLp 2
                  (Function.const (Fin 1) ((ρ q)⁻¹ * (dist c x - dist c q)))) ∧
          (∀ c (hc : c ∈ F.centres), ∀ q, (F.zero c hc).radius / 10 ≤ dist c q →
            dist c q ≤ 10 * (F.zero c hc).radius →
            ∀ (lam : ℝ) (hlam : 0 < lam), Λ' ≤ lam →
            let R := (F.zero c hc).radius
            let hR : 0 < R := (F.zero c hc).radius_pos
            let η := (F.zero c hc).radial
            let mr := (inducedMetricSpace (ĝ n)).rescale R⁻¹ (inv_pos.mpr hR)
            let gr := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (ĝ n)
            let hmr := DifferentialGeometry.Geometry.Metric.Approximation.riemannianEDistOf_scaleMetric_inv_sq_eq_rescale
              (m := inducedMetricSpace (ĝ n)) (ĝ n) (inducedMetricSpace_hmetric (ĝ n)) hR
            let := mr.rescale lam hlam
            letI := (mr.rescale_completeSpace_iff lam hlam).mpr
              (((inducedMetricSpace (ĝ n)).rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr
                (riemannianMetricComplete_iff_inducedMetricSpace.mp (hcomp n)))
            letI := radialScaledBundle gr lam hlam
            letI  : IsContinuousRiemannianBundle E3 (fun x : (W n).pieceInterior ⊤ => TangentSpace (𝓡 3) x) := Bundle.instIsContinuousRiemannianBundle ((scaleMetric (lam ^ 2) (pow_pos hlam 2) gr).toContinuousRiemannianMetric)
            letI := radialScaledManifold (m := mr) gr hmr lam hlam
            let h := scaleMetric (lam ^ 2) (pow_pos hlam 2) gr
            let ψ := fun x => lam * (η x - η q)
            ∃ hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm h,
              ∃ (Zf : Type) (mZ : MetricSpace Zf), letI := mZ
                ∃ (z : Zf) (κ : KleinerLottApprox q (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)),
                (∀ x, (κ.toFun x).fst = lam *
                  (@dist ((W n).pieceInterior ⊤) mr.toDist c x -
                    @dist ((W n).pieceInterior ⊤) mr.toDist c q)) ∧
                ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ ψ (ball q 1) ∧ ψ q = 0 ∧
                (∀ x ∈ ball q 1, ∀ y ∈ ball q 1, |ψ x - ψ y| ≤ (1 + ζ) * dist x y) ∧
                (∀ x ∈ ball q 1, infDist (ψ x) (Ioo (-1 : ℝ) 1) ≤ ζ) ∧
                (∀ t ∈ Ioo (-1 : ℝ) 1, infDist t (ψ '' ball q 1) ≤ ζ) ∧
                ∀ x ∈ ball q 1, ∀ y ∈ ball q ζ⁻¹, 1 < dist x y →
                  ∀ u : TangentSpace I3 x, h.inner x u u = 1 →
                  intrinsicGeodesic h hEnorm x u (dist x y) = y →
                  |mvfderiv (I := I3) ψ x u -
                    ((κ.toFun y).fst - (κ.toFun x).fst) / dist x y| < ζ) ∧
          (∀ c (hc : c ∈ F.centres),
            ∀ y ∈ riemannianBallOf (g n) c.val (400 * (F.zero c hc).radius),
            Comparison.SectionalBoundedBelowAt (g n) y (-((1 / 60) ^ 2 * ((F.zero c hc).radius)⁻¹ ^ 2))) ∧
          (∀ c (hc : c ∈ F.centres),
            Subtype.val '' Metric.ball c (400 * (F.zero c hc).radius) =
              riemannianBallOf (g n) c.val (400 * (F.zero c hc).radius) ∧
            ∀ y ∈ Metric.ball c (400 * (F.zero c hc).radius),
              ∀ z ∈ Metric.ball c (400 * (F.zero c hc).radius),
                riemannianEDistOf (g n) y.val z.val = edist y z) ∧
          (∀ c (hc : c ∈ F.centres), ∀ q, (F.zero c hc).radius / 10 ≤ dist c q →
            dist c q ≤ 10 * (F.zero c hc).radius →
            (∀ x ∈ @Metric.ball _ ((inducedMetricSpace (ĝ n)).rescale (ρ q)⁻¹
                (inv_pos.mpr (hρ q))).toPseudoMetricSpace q (β 1)⁻¹,
              x ∈ Metric.ball c (11 * (F.zero c hc).radius)) ∧
            ∀ (lam : ℝ) (hlam : 0 < lam), Λ' ≤ lam →
              ∀ x ∈ @Metric.ball _ (((inducedMetricSpace (ĝ n)).rescale
                  ((F.zero c hc).radius)⁻¹ (inv_pos.mpr (F.zero c hc).radius_pos)).rescale lam
                  hlam).toPseudoMetricSpace q ζ⁻¹,
                x ∈ Metric.ball c (11 * (F.zero c hc).radius)) ∧
          ∀ c (hc : c ∈ F.centres), ∀ q : (W n).Carrier,
            riemannianEDistOf (g n) c.val q ≤ ENNReal.ofReal (10 * (F.zero c hc).radius) →
            T / 20 ≤ (F.zero c hc).radius / ρ q := by
  obtain ⟨δ1, hδ1, hprod⟩ := eventually_zeroModelFamilyOn_certified_boundary
  obtain ⟨δ2, hδ2, hpair⟩ := volume_and_curvature_data_at_scale.{0}
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  intro K hK A hA β hβ hβ1 ζ cap hβζ hζone hcap
  obtain ⟨εr, δ', Λ', hεr, hεr4, hεrcap, hδ', hΛ', hζΛ, hβΛ, h⟩ :=
    hprod K hK A hA hβ hβ1 hβζ hζone hcap
  refine ⟨εr, δ', Λ', hεr, hεr4, hεrcap, hδ', hΛ', ?_⟩
  intro T hT hTΛ e he he1 Λ w hΛ hw hwc δ₀ hδ₀ hδ₀S W _ g B hcoll hder ĝ hcomp heq hle
  obtain ⟨V, hTV, δ, hδ0, hδδ', hev⟩ := h hT hTΛ he he1 hΛ hw hwc hδ₀
    (hδ₀S.trans (min_le_left _ _)) W g B hcoll hder ĝ hcomp heq hle
  refine ⟨V, hTV, δ, hδ0, hδδ', ?_⟩
  have hV0 : 0 ≤ V := hT.le.trans hTV
  have hw'0 : 0 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) := by positivity
  have hw'c : w / (2 * (1 + 2 * Λ⁻¹) ^ 3) < euclideanThreeUnitBallVolume := by
    have h1 : 1 ≤ 1 + 2 * Λ⁻¹ := by linarith only [inv_pos.mpr hΛ]
    have h2 : 1 ≤ 2 * (1 + 2 * Λ⁻¹) ^ 3 := by
      linarith only [one_le_pow₀ (n := 3) h1]
    calc w / (2 * (1 + 2 * Λ⁻¹) ^ 3) ≤ w := div_le_self hw.le h2
      _ < euclideanThreeUnitBallVolume := hwc
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hev, hnR.eventually_ge_atTop 3,
    hnR.eventually_ge_atTop (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))⁻¹,
    hnR.eventually_ge_atTop (12800 * V)] with n hn hn3 hnw hn8
  let instM_BZ1 : MetricSpace ((W n).pieceInterior ⊤) := inducedMetricSpace (ĝ n)
  intro ρ hρ hρc hρw hsmall
  obtain ⟨N, C, mN, cN, mC, o, F, hloc, hbuf, hsplit, hadapt⟩ := hn ρ hρ hρc hρw hsmall
  refine ⟨N, C, mN, cN, mC, o, F, ?_⟩
  have h1 : 1 ≤ n := by
    exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) from
      (by norm_num : (1 : ℝ) ≤ 3).trans hn3)
  have hn0 : (0 : ℝ) < n := (by norm_num : (0 : ℝ) < 3).trans_le hn3
  have hbcp : ∀ p : (W n).Carrier, 0 < distanceToBoundary (W n) (g n) p →
      n * (distanceToBoundary (W n) (g n) p).toReal /
          ((distanceToBoundary (W n) (g n) p).toReal + 3) <
        (distanceToBoundary (W n) (g n) p).toReal / ρ p := fun p hp =>
    (hpair (W n) (g n) K _ (by omega) (boundaryCounterexampleRatio_pos hδ₀ h1).le
      ((boundaryCounterexampleRatio_le δ₀ n).trans (hδ₀S.trans (min_le_right _ _))) (B n)
      (hcoll n) (hder n) hA hn3 (boundaryCounterexampleRatio_mul_le δ₀ h1)
      ((inv_le_comm₀ hn0 hw'0).mpr hnw) hw'c p (hρ p) (hρw p).le).2.2.2 hp
  have h510 : ENNReal.ofReal 5 < ENNReal.ofReal 10 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  let r := fun (c : (W n).pieceInterior ⊤) (hc : c ∈ F.centres) => (F.zero c hc).radius
  have hrpos : ∀ c (hc : c ∈ F.centres), 0 < r c hc :=
    fun c hc => (F.zero c hc).radius_pos
  have hrcap : ∀ c (hc : c ∈ F.centres), r c hc ≤ V * ρ c :=
    fun c hc => (F.radius_mem c hc).2
  have htr := fun (c : (W n).pieceInterior ⊤) (hc : c ∈ F.centres) =>
    zero_ball_transport (W n) (g n) (ĝ n) (heq n) ρ hρ hV0 hbcp hn8 c
      (h510.trans (F.centres_subset hc)) (hrpos c hc) (hrcap c hc)
  have hq400 : ∀ c (hc : c ∈ F.centres), ENNReal.ofReal (400 * r c hc + 4) ≤
      distanceToBoundary (W n) (g n) c := by
    intro c hc
    have hb := ofReal_buffer_lt_distanceToBoundary (W n) (g n) ρ hρ hbcp
      (C := 1600 * V / 3) (by positivity) (by linarith only [hn8]) c.val
      (h510.trans (F.centres_subset hc))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hb.le
    have hR := hrcap c hc
    have hR0 := hrpos c hc
    have he : 3 * (1600 * V / 3) * ρ c = 1600 * (V * ρ c) := by ring
    rw [he]
    linarith only [hR, hR0]
  refine ⟨?_, hloc, hbuf, hsplit, hadapt, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => (htr z hz).1
  · exact fun c hc => zero_curvature_transport (W n) (g n) (ĝ n) (heq n)
      (hrpos c hc).le (hq400 c hc) (hbuf c hc)
  · exact fun c hc => ⟨(htr c hc).2.1, (htr c hc).2.2.1⟩
  · intro c hc q hq1 hq2
    exact zero_test_domains (inducedMetricSpace (ĝ n)) (hrpos c hc) (hρ q) hq2
      (hloc c hc q hq2) hTΛ hβΛ hζΛ
  · intro c hc q hq
    have hR0 := hrpos c hc
    have hqb : q ∈ riemannianBallOf (g n) c.val (400 * r c hc) := by
      change riemannianEDistOf (g n) c.val q < ENNReal.ofReal (400 * r c hc)
      exact lt_of_le_of_lt hq
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hR0]))
    rw [← (htr c hc).2.1] at hqb
    obtain ⟨q', hq', rfl⟩ := hqb
    have hcc : c ∈ Metric.ball c (400 * r c hc) := mem_ball_self (by positivity)
    have hd := (htr c hc).2.2.1 c hcc q' hq'
    rw [hd] at hq
    exact hloc c hc q' ((ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by norm_num) hR0.le)).mp ((edist_dist c q') ▸ hq))

end DifferentialGeometry.Geometry.Collapse
end
end

section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric Function Manifold
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

theorem eventually_zeroModelFamilyOn_certified_gBalls_boundary_succ :
    ∃ δStar > 0, ∀ (K : ℕ), 10 ≤ K → ∀ (A : ℝ → ℝ),
      (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ {β : ℕ → ℝ}, 0 < β 1 → β 1 < 1 → ∀ {ζ cap : ℝ}, β 1 < ζ → ζ < 1 → 0 < cap →
      ∃ εr δ' Λ' : ℝ, 0 < εr ∧ εr < 1 / 4 ∧ εr < cap ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ {T : ℝ}, 0 < T → 20 * Λ' ≤ T →
      ∀ {e : ℝ}, 0 < e → e < 1 / 40 →
      ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < 4 * Real.pi / 3 →
      ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) →
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1))) →
      ∀ (ĝ : ∀ n, SmoothRiemannianMetric (𝓡 3) ((W n).pieceInterior ⊤))
        (hcomp : ∀ n, DifferentialGeometry.RiemannianMetricComplete (I := 𝓡 3) (ĝ n)),
        (∀ n (x : (W n).pieceInterior ⊤), ENNReal.ofReal 4 ≤ distanceToBoundary (W n) (g n) x →
          (ĝ n).inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric (W n) (g n) ⊤).inner x) →
        (∀ n (x : (W n).pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
          (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric (W n) (g n) ⊤).inner x v v ≤ (ĝ n).inner x v v) →
      ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ᶠ n in atTop,
        letI := inducedMetricSpace (ĝ n)
        ∀ (ρ : (W n).Carrier → ℝ) (hρ : ∀ p, 0 < ρ p), Continuous ρ →
        (∀ p, ρ p < 2 * Comparison.Volume.firstVolumeScale (g n) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) →
        (∀ (i : Fin (B n).count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
          ρ (((B n).collar i).toFun q) ≤ β 1 ^ 3 / 2000) →
        ∃ (N C : (W n).pieceInterior ⊤ → Type) (_ : ∀ a, MetricSpace (N a))
          (_ : ∀ a, ChartedSpace E3 (N a)) (_ : ∀ a, MetricSpace (C a)) (o : ∀ a, C a),
          ∃ F : ZeroModelFamilyOn I3 ((W n).pieceInterior ⊤) (ĝ n) (fun x => ρ x)
            (fun x => hρ x) β N C o δ εr e T V
            {x | ENNReal.ofReal 10 < distanceToBoundary (W n) (g n) x},
          (∀ z (hz : z ∈ F.centres),
            Subtype.val '' Metric.ball z (F.zero z hz).radius =
              riemannianBallOf (g n) z.val (F.zero z hz).radius) ∧
          (∀ c (hc : c ∈ F.centres), ∀ q, dist c q ≤ 10 * (F.zero c hc).radius →
            T / 20 ≤ (F.zero c hc).radius / ρ q) ∧
          (∀ c (hc : c ∈ F.centres), ∀ y ∈ ball c (400 * (F.zero c hc).radius),
            Comparison.SectionalBoundedBelowAt (ĝ n) y (-((1 / 60) ^ 2 * ((F.zero c hc).radius)⁻¹ ^ 2))) ∧
          (∀ c (hc : c ∈ F.centres), ∀ q, (F.zero c hc).radius / 10 ≤ dist c q →
            dist c q ≤ 10 * (F.zero c hc).radius →
            ∃ (Zf : Type) (mZ : MetricSpace Zf), letI := mZ
              ∃ (z : Zf) (Fk : @KleinerLottApprox ((W n).pieceInterior ⊤)
                (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Zf))
                ((inducedMetricSpace (ĝ n)).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) inferInstance
                q (WithLp.toLp 2 (0, z)) (β 1)),
                ∀ x : (W n).pieceInterior ⊤, (@KleinerLottApprox.toFun ((W n).pieceInterior ⊤)
                  (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Zf))
                  ((inducedMetricSpace (ĝ n)).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) inferInstance
                  q (WithLp.toLp 2 (0, z)) (β 1) Fk x).fst = WithLp.toLp 2
                  (Function.const (Fin 1) ((ρ q)⁻¹ * (dist c x - dist c q)))) ∧
          (∀ c (hc : c ∈ F.centres), ∀ q, (F.zero c hc).radius / 10 ≤ dist c q →
            dist c q ≤ 10 * (F.zero c hc).radius →
            ∀ (lam : ℝ) (hlam : 0 < lam), Λ' ≤ lam →
            let R := (F.zero c hc).radius
            let hR : 0 < R := (F.zero c hc).radius_pos
            let η := (F.zero c hc).radial
            let mr := (inducedMetricSpace (ĝ n)).rescale R⁻¹ (inv_pos.mpr hR)
            let gr := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (ĝ n)
            let hmr := DifferentialGeometry.Geometry.Metric.Approximation.riemannianEDistOf_scaleMetric_inv_sq_eq_rescale
              (m := inducedMetricSpace (ĝ n)) (ĝ n) (inducedMetricSpace_hmetric (ĝ n)) hR
            let := mr.rescale lam hlam
            letI := (mr.rescale_completeSpace_iff lam hlam).mpr
              (((inducedMetricSpace (ĝ n)).rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr
                (riemannianMetricComplete_iff_inducedMetricSpace.mp (hcomp n)))
            letI := radialScaledBundle gr lam hlam
            letI  : IsContinuousRiemannianBundle E3 (fun x : (W n).pieceInterior ⊤ => TangentSpace (𝓡 3) x) := Bundle.instIsContinuousRiemannianBundle ((scaleMetric (lam ^ 2) (pow_pos hlam 2) gr).toContinuousRiemannianMetric)
            letI := radialScaledManifold (m := mr) gr hmr lam hlam
            let h := scaleMetric (lam ^ 2) (pow_pos hlam 2) gr
            let ψ := fun x => lam * (η x - η q)
            ∃ hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm h,
              ∃ (Zf : Type) (mZ : MetricSpace Zf), letI := mZ
                ∃ (z : Zf) (κ : KleinerLottApprox q (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)),
                (∀ x, (κ.toFun x).fst = lam *
                  (@dist ((W n).pieceInterior ⊤) mr.toDist c x -
                    @dist ((W n).pieceInterior ⊤) mr.toDist c q)) ∧
                ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ ψ (ball q 1) ∧ ψ q = 0 ∧
                (∀ x ∈ ball q 1, ∀ y ∈ ball q 1, |ψ x - ψ y| ≤ (1 + ζ) * dist x y) ∧
                (∀ x ∈ ball q 1, infDist (ψ x) (Ioo (-1 : ℝ) 1) ≤ ζ) ∧
                (∀ t ∈ Ioo (-1 : ℝ) 1, infDist t (ψ '' ball q 1) ≤ ζ) ∧
                ∀ x ∈ ball q 1, ∀ y ∈ ball q ζ⁻¹, 1 < dist x y →
                  ∀ u : TangentSpace I3 x, h.inner x u u = 1 →
                  intrinsicGeodesic h hEnorm x u (dist x y) = y →
                  |mvfderiv (I := I3) ψ x u -
                    ((κ.toFun y).fst - (κ.toFun x).fst) / dist x y| < ζ) ∧
          (∀ c (hc : c ∈ F.centres),
            ∀ y ∈ riemannianBallOf (g n) c.val (400 * (F.zero c hc).radius),
            Comparison.SectionalBoundedBelowAt (g n) y (-((1 / 60) ^ 2 * ((F.zero c hc).radius)⁻¹ ^ 2))) ∧
          (∀ c (hc : c ∈ F.centres),
            Subtype.val '' Metric.ball c (400 * (F.zero c hc).radius) =
              riemannianBallOf (g n) c.val (400 * (F.zero c hc).radius) ∧
            ∀ y ∈ Metric.ball c (400 * (F.zero c hc).radius),
              ∀ z ∈ Metric.ball c (400 * (F.zero c hc).radius),
                riemannianEDistOf (g n) y.val z.val = edist y z) ∧
          (∀ c (hc : c ∈ F.centres), ∀ q, (F.zero c hc).radius / 10 ≤ dist c q →
            dist c q ≤ 10 * (F.zero c hc).radius →
            (∀ x ∈ @Metric.ball _ ((inducedMetricSpace (ĝ n)).rescale (ρ q)⁻¹
                (inv_pos.mpr (hρ q))).toPseudoMetricSpace q (β 1)⁻¹,
              x ∈ Metric.ball c (11 * (F.zero c hc).radius)) ∧
            ∀ (lam : ℝ) (hlam : 0 < lam), Λ' ≤ lam →
              ∀ x ∈ @Metric.ball _ (((inducedMetricSpace (ĝ n)).rescale
                  ((F.zero c hc).radius)⁻¹ (inv_pos.mpr (F.zero c hc).radius_pos)).rescale lam
                  hlam).toPseudoMetricSpace q ζ⁻¹,
                x ∈ Metric.ball c (11 * (F.zero c hc).radius)) ∧
          ∀ c (hc : c ∈ F.centres), ∀ q : (W n).Carrier,
            riemannianEDistOf (g n) c.val q ≤ ENNReal.ofReal (10 * (F.zero c hc).radius) →
            T / 20 ≤ (F.zero c hc).radius / ρ q := by
  obtain ⟨δ1, hδ1, hprod⟩ := eventually_zeroModelFamilyOn_certified_boundary_succ
  obtain ⟨δ2, hδ2, hpair⟩ := volume_and_curvature_data_at_scale.{0}
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  intro K hK A hA β hβ hβ1 ζ cap hβζ hζone hcap
  obtain ⟨εr, δ', Λ', hεr, hεr4, hεrcap, hδ', hΛ', hζΛ, hβΛ, h⟩ :=
    hprod K hK A hA hβ hβ1 hβζ hζone hcap
  refine ⟨εr, δ', Λ', hεr, hεr4, hεrcap, hδ', hΛ', ?_⟩
  intro T hT hTΛ e he he1 Λ w hΛ hw hwc δ₀ hδ₀ hδ₀S W _ g B hcoll hder ĝ hcomp heq hle
  obtain ⟨V, hTV, δ, hδ0, hδδ', hev⟩ := h hT hTΛ he he1 hΛ hw hwc hδ₀
    (hδ₀S.trans (min_le_left _ _)) W g B hcoll hder ĝ hcomp heq hle
  refine ⟨V, hTV, δ, hδ0, hδδ', ?_⟩
  have hV0 : 0 ≤ V := by linarith
  have hw'0 : 0 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) := by positivity
  have hw'c : w / (2 * (1 + 2 * Λ⁻¹) ^ 3) < euclideanThreeUnitBallVolume := by
    have h1 : 1 ≤ 1 + 2 * Λ⁻¹ := by have := inv_pos.mpr hΛ; linarith
    have h2 : 1 ≤ 2 * (1 + 2 * Λ⁻¹) ^ 3 := by nlinarith [one_le_pow₀ (n := 3) h1]
    calc w / (2 * (1 + 2 * Λ⁻¹) ^ 3) ≤ w := div_le_self hw.le h2
      _ < euclideanThreeUnitBallVolume := hwc
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hev, hnR.eventually_ge_atTop 3,
    hnR.eventually_ge_atTop (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))⁻¹,
    hnR.eventually_ge_atTop (12800 * V)] with n hn hn3 hnw hn8
  let instM_BZ1 : MetricSpace ((W n).pieceInterior ⊤) := inducedMetricSpace (ĝ n)
  intro ρ hρ hρc hρw hsmall
  obtain ⟨N, C, mN, cN, mC, o, F, hloc, hbuf, hsplit, hadapt⟩ := hn ρ hρ hρc hρw hsmall
  have hn0 : (0 : ℝ) < n := by linarith
  have hbcp : ∀ p : (W n).Carrier, 0 < distanceToBoundary (W n) (g n) p →
      n * (distanceToBoundary (W n) (g n) p).toReal /
          ((distanceToBoundary (W n) (g n) p).toReal + 3) <
        (distanceToBoundary (W n) (g n) p).toReal / ρ p := fun p hp =>
    (hpair (W n) (g n) K _ (by omega)
      (boundaryCounterexampleRatio_pos hδ₀ (Nat.le_add_left 1 n)).le
      ((boundaryCounterexampleRatio_le δ₀ (n + 1)).trans (hδ₀S.trans (min_le_right _ _)))
      (B n) (hcoll n) (hder n) hA hn3 (boundaryCounterexampleRatio_succ_mul_le δ₀ n)
      ((inv_le_comm₀ hn0 hw'0).mpr hnw) hw'c p (hρ p) (hρw p).le).2.2.2 hp
  have h510 : ENNReal.ofReal 5 < ENNReal.ofReal 10 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have htr : ∀ c (hc : c ∈ F.centres), _ := fun c hc =>
    zero_ball_transport (W n) (g n) (ĝ n) (heq n) ρ hρ hV0 hbcp hn8 c
      (h510.trans (F.centres_subset hc)) (F.zero c hc).radius_pos (F.radius_mem c hc).2
  have hq400 : ∀ c (hc : c ∈ F.centres), ENNReal.ofReal (400 * (F.zero c hc).radius + 4) ≤
      distanceToBoundary (W n) (g n) c := by
    intro c hc
    have hb := ofReal_buffer_lt_distanceToBoundary (W n) (g n) ρ hρ hbcp
      (C := 1600 * V / 3) (by positivity) (by linarith) c.val (h510.trans (F.centres_subset hc))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hb.le
    have hR := (F.radius_mem c hc).2
    have hR0 := (F.zero c hc).radius_pos
    have he : 3 * (1600 * V / 3) * ρ c = 1600 * (V * ρ c) := by ring
    rw [he]
    linarith
  refine ⟨N, C, mN, cN, mC, o, F, fun z hz => (htr z hz).1, hloc, hbuf, hsplit, hadapt,
    fun c hc => zero_curvature_transport (W n) (g n) (ĝ n) (heq n)
      (F.zero c hc).radius_pos.le (hq400 c hc) (hbuf c hc),
    fun c hc => ⟨(htr c hc).2.1, (htr c hc).2.2.1⟩, fun c hc q hq1 hq2 => ?_, ?_⟩
  · exact zero_test_domains (inducedMetricSpace (ĝ n)) (F.zero c hc).radius_pos (hρ q) hq2
      (hloc c hc q hq2) hTΛ hβΛ hζΛ
  · intro c hc q hq
    have hR0 := (F.zero c hc).radius_pos
    have hqb : q ∈ riemannianBallOf (g n) c.val (400 * (F.zero c hc).radius) := by
      change riemannianEDistOf (g n) c.val q < ENNReal.ofReal (400 * (F.zero c hc).radius)
      exact lt_of_le_of_lt hq ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    rw [← (htr c hc).2.1] at hqb
    obtain ⟨q', hq', rfl⟩ := hqb
    have hcc : c ∈ Metric.ball c (400 * (F.zero c hc).radius) := mem_ball_self (by positivity)
    have hd := (htr c hc).2.2.1 c hcc q' hq'
    rw [hd] at hq
    have hdist : dist c q' ≤ 10 * (F.zero c hc).radius := by
      rw [edist_dist] at hq
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hq
    exact hloc c hc q' hdist

end DifferentialGeometry.Geometry.Collapse
end
end

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric Function Manifold
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

theorem eventually_zero_shell_coordinate_original :
    ∃ δStar > 0, ∀ (K : ℕ), 10 ≤ K → ∀ (A : ℝ → ℝ),
      (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ {β : ℕ → ℝ}, 0 < β 1 → β 1 < 1 → ∀ {ζ cap : ℝ}, β 1 < ζ → ζ < 1 → 0 < cap →
      ∃ εr δ' Λ' : ℝ, 0 < εr ∧ εr < cap ∧ 0 < δ' ∧ 0 < Λ' ∧
      ∀ {T : ℝ}, 0 < T → 20 * Λ' ≤ T →
      ∀ {e : ℝ}, 0 < e → e < 1 / 40 →
      ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < 4 * Real.pi / 3 →
      ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) →
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1))) →
      ∀ (ĝ : ∀ n, SmoothRiemannianMetric (𝓡 3) ((W n).pieceInterior ⊤)),
        (∀ n, DifferentialGeometry.RiemannianMetricComplete (I := 𝓡 3) (ĝ n)) →
        (∀ n (x : (W n).pieceInterior ⊤), ENNReal.ofReal 4 ≤ distanceToBoundary (W n) (g n) x →
          (ĝ n).inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric (W n) (g n) ⊤).inner x) →
        (∀ n (x : (W n).pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
          (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric (W n) (g n) ⊤).inner x v v ≤ (ĝ n).inner x v v) →
      ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ᶠ n in atTop,
        letI := inducedMetricSpace (ĝ n)
        ∀ (ρ : (W n).Carrier → ℝ) (hρ : ∀ p, 0 < ρ p), Continuous ρ →
        (∀ p, ρ p < 2 * Comparison.Volume.firstVolumeScale (g n) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) →
        (∀ (i : Fin (B n).count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
          ρ (((B n).collar i).toFun q) ≤ β 1 ^ 3 / 2000) →
        ∃ (N C : (W n).pieceInterior ⊤ → Type) (_ : ∀ a, MetricSpace (N a))
          (_ : ∀ a, ChartedSpace E3 (N a)) (_ : ∀ a, MetricSpace (C a)) (o : ∀ a, C a),
          ∃ F : ZeroModelFamilyOn I3 ((W n).pieceInterior ⊤) (ĝ n) (fun x => ρ x)
            (fun x => hρ x) β N C o δ εr e T V
            {x | ENNReal.ofReal 10 < distanceToBoundary (W n) (g n) x},
          (∀ c (hc : c ∈ F.centres), ∀ q, (F.zero c hc).radius / 10 ≤ dist c q →
            dist c q ≤ 10 * (F.zero c hc).radius →
            ∃ (Zf : Type) (mZ : MetricSpace Zf), letI := mZ
              ∃ (z : Zf) (Fk : @KleinerLottApprox ((W n).pieceInterior ⊤)
                (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Zf))
                ((inducedMetricSpace (ĝ n)).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) inferInstance
                q (WithLp.toLp 2 (0, z)) (β 1)),
                ∀ x ∈ @Metric.ball _ ((inducedMetricSpace (ĝ n)).rescale (ρ q)⁻¹
                    (inv_pos.mpr (hρ q))).toPseudoMetricSpace q (β 1)⁻¹,
                  (@KleinerLottApprox.toFun ((W n).pieceInterior ⊤)
                    (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Zf))
                    ((inducedMetricSpace (ĝ n)).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q)))
                    inferInstance q (WithLp.toLp 2 (0, z)) (β 1) Fk x).fst = WithLp.toLp 2
                    (Function.const (Fin 1) ((ρ q)⁻¹ *
                      ((riemannianEDistOf (g n) c.val x.val).toReal -
                        (riemannianEDistOf (g n) c.val q.val).toReal)))) ∧
          ∀ c (hc : c ∈ F.centres),
            ∀ y ∈ riemannianBallOf (g n) c.val (400 * (F.zero c hc).radius),
              Comparison.SectionalBoundedBelowAt (g n) y
                (-((1 / 60) ^ 2 * ((F.zero c hc).radius)⁻¹ ^ 2)) := by
  obtain ⟨δStar, hδStar, h⟩ := eventually_zeroModelFamilyOn_certified_gBalls_boundary_succ
  refine ⟨δStar, hδStar, fun K hK A hA β hβ hβ1 ζ cap hβζ hζ1 hcap => ?_⟩
  obtain ⟨εr, δ', Λ', hεr, -, hεrcap, hδ', hΛ', h⟩ := h K hK A hA hβ hβ1 hβζ hζ1 hcap
  refine ⟨εr, δ', Λ', hεr, hεrcap, hδ', hΛ', ?_⟩
  intro T hT hTΛ e he he1 Λ w hΛ hw hwc δ₀ hδ₀ hδ₀S W _ g B hcoll hder ĝ hcomp heq hle
  obtain ⟨V, hTV, δ, hδ, hδδ', hev⟩ := h hT hTΛ he he1 hΛ hw hwc hδ₀ hδ₀S W g B hcoll hder ĝ
    hcomp heq hle
  refine ⟨V, hTV, δ, hδ, hδδ', ?_⟩
  filter_upwards [hev] with n hn
  let instM_BZ1 : MetricSpace ((W n).pieceInterior ⊤) := inducedMetricSpace (ĝ n)
  intro ρ hρ hρc hρw hsmall
  obtain ⟨N, C, mN, cN, mC, o, F, -, -, -, hsplit, -, hcurv, hid, htd, -⟩ :=
    hn ρ hρ hρc hρw hsmall
  refine ⟨N, C, mN, cN, mC, o, F, fun c hc q hq1 hq2 => ?_, hcurv⟩
  obtain ⟨Zf, mZ, z, Fk, hFk⟩ := hsplit c hc q hq1 hq2
  refine ⟨Zf, mZ, z, Fk, fun x hx => ?_⟩
  have hR0 := (F.zero c hc).radius_pos
  have hsub : Metric.ball c (11 * (F.zero c hc).radius) ⊆
      Metric.ball c (400 * (F.zero c hc).radius) := _root_.Metric.ball_subset_ball (by linarith)
  have hx400 := hsub ((htd c hc q hq1 hq2).1 x hx)
  have hq400 : q ∈ Metric.ball c (400 * (F.zero c hc).radius) := by
    rw [mem_ball, dist_comm]
    linarith
  have hc400 : c ∈ Metric.ball c (400 * (F.zero c hc).radius) := mem_ball_self (by positivity)
  have hdx := (hid c hc).2 c hc400 x hx400
  have hdq := (hid c hc).2 c hc400 q hq400
  rw [hFk x, hdx, hdq, ← dist_edist, ← dist_edist]

end DifferentialGeometry.Geometry.Collapse
