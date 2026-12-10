module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowSpatialCanonicalWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SpatialCanonicalContinuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SpatialCrossingContinuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingBirthGradientPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.UniformCapWindowSpatialCanonicalWitness
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.UniformCapWindowSpatialCanonicalWitness
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowPersistence
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedBufferedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosenessWindowedWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowFlowPushforward
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.WindowComparisonGeometry

public section

section SpatialCanonicalContinuationCasesSource

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage.IncomingSlab

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.derivativeBoundBefore_of_derivativeBoundOn {Ctime : ℝ≥0} {qcan t₀ η t : ℝ}
    (hB : G.DerivativeBoundBefore Ctime qcan t₀) (hO : G.DerivativeBoundOn Ctime qcan t₀ η)
    (htη : t ≤ t₀ + η) (hts : t ≤ s) : G.DerivativeBoundBefore Ctime qcan t := by
  intro y t' ht' hR
  rcases lt_or_ge t' t₀ with h | h
  · exact hB y t' ⟨ht'.1, h⟩ hR
  · exact hO y t' ht'.1 h (ht'.2.trans_le htη) (ht'.2.trans_le hts) hR

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_spatialCanonicalWitness_of_canonicalOn {ε C1 C2 C1s C2s qcan qs τmin t₀ η : ℝ}
    (h1 : C1 ≤ C1s) (h2 : C2 ≤ C2s) (hq : qcan ≤ qs)
    (hcan : G.CanonicalOn ε C1 C2 qcan τmin t₀ η) {y : P.Carrier} {t : ℝ} (hat : a < t)
    (ht₀ : t₀ ≤ t) (htη : t < t₀ + η) (hts : t < s) (hR : qs < G.flow.scalar t y)
    (hold : τmin ≤ G.flow.scalar t y * (t - a)) :
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (G.flow.metric t) ε C1s C2s y, W.capTubeHasNeckChart ε := by
  obtain ⟨W, hW⟩ := hcan y t hat ht₀ htη hts (hq.trans_lt hR) hold
  exact ⟨W.toSpatial.enlargeConstants h1 h2,
    (W.capTubeHasNeckChart_toSpatial hW).enlarge_constants h1 h2⟩

end OrientedThreeStage.IncomingSlab

theorem spatialCanonicalContinuation_of_spatialCrossing
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (hX : SpatialCrossingContinuation P₀ g₀) :
    SpatialCanonicalContinuation P₀ g₀ := by
  obtain ⟨εbar, hεbar, -, hX⟩ := hX
  refine ⟨εbar, hεbar, ?_⟩
  intro B ε hB hε hε' hεb C1 C2 τmin Ctime Cgrad hC1 hC2 hτ
  obtain ⟨Cx, hCx, hX⟩ := hX ε hε hε' hεb
  obtain ⟨Cw, hCw, hM5⟩ :=
    RetainedCoreHistory.exists_capWindowPoint_spatialCanonicalWitness P₀ g₀ hε hε'
  have hA1 : C1 ≤ max C1 (max Cw Cx) := le_max_left _ _
  have hA2 : C2 ≤ max C2 (max (max Cw (Cgrad : ℝ)) Cx) := le_max_left _ _
  have hB1 : Cw ≤ max C1 (max Cw Cx) := (le_max_left _ _).trans (le_max_right _ _)
  have hB2 : max Cw (Cgrad : ℝ) ≤ max C2 (max (max Cw (Cgrad : ℝ)) Cx) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hX1 : Cx ≤ max C1 (max Cw Cx) := (le_max_right _ _).trans (le_max_right _ _)
  have hX2 : Cx ≤ max C2 (max (max Cw (Cgrad : ℝ)) Cx) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max C1 (max Cw Cx), max C2 (max (max Cw (Cgrad : ℝ)) Cx), 1, hC1.trans hA1,
    hC2.trans hA2, le_rfl, ?_⟩
  intro κ phi hκ hphi
  obtain ⟨Dx, θcap, qx, mx, hDx, hθcap, hqx, hXq⟩ :=
    hX B hB C1 C2 τmin Ctime Cgrad hC1 hC2 hτ _ _ 1 (hC1.trans hA1) (hC2.trans hA2) le_rfl
      κ phi τmin hκ hphi hτ
  obtain ⟨Rcap, mw, hRcap, hM5q⟩ := hM5 Ctime Cgrad Dx θcap hDx hθcap
  refine ⟨qx, hqx, fun qcan hqcan => ?_⟩
  obtain ⟨δx, ρx, εx, hδx, hρx, hεx, hXs⟩ := hXq qcan hqcan
  obtain ⟨δw, ρw, εw, hδw, hρw, hεw, hM5s⟩ := hM5q qcan (hqx.trans_le hqcan)
  refine ⟨qcan, min δx δw, min ρx ρw, min εx εw, max Dx Rcap, max mx mw, le_rfl,
    (one_mul qcan).ge, lt_min hδx hδw, lt_min hρx hρw, lt_min hεx hεw, lt_max_of_lt_left hDx, ?_⟩
  intro p₀ δbound ρbound hacc hD hm hδ hρ H hH hpinch
  obtain ⟨p, records, hrec⟩ :=
    (H.hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily p₀ δbound ρbound).mp
      hH.2.2.2.1
  have hXH := hXs qcan le_rfl (one_mul qcan).ge p₀ δbound ρbound (hacc.trans (min_le_left _ _))
    ((le_max_left _ _).trans hD) ((le_max_left _ _).trans hm) (hδ.trans (min_le_left _ _))
    (hρ.trans (min_le_left _ _)) H hH p records hrec hpinch
  have hW := hM5s p₀ δbound ρbound (hacc.trans (min_le_right _ _)) ((le_max_right _ _).trans hD)
    ((le_max_right _ _).trans hm) (hδ.trans (min_le_right _ _)) (hρ.trans (min_le_right _ _))
    H hH.1 hH.2.2.2.2 p records hrec
  refine ⟨fun j hcanP hderP hgradP hspatP t₀ ht₀ hc hd hg hs hn hC3 => ?_,
    fun s G hG hpinchG hcanL hderL hgradL hspatL hncL t₀ ht₀ hc hd hg hsp hn hC3 => ?_⟩
  · obtain ⟨η₃, hη₃, hdOn, hgOn, hcOn⟩ := hC3
    obtain ⟨η, hη, hηη₃, -, hYoung⟩ :=
      hXH.1 j hcanP hderP hgradP hspatP t₀ ht₀ hc hd hg hs hn η₃ hη₃ hdOn hgOn hcOn
    refine ⟨η, hη, fun y t hat ht₀' htη hts hR => ?_⟩
    have htη₃ : t < t₀ + η₃ := htη.trans_le (by linarith)
    rcases le_or_gt τmin
        ((H.toHistory.event j).incoming.flow.scalar t y * (t - H.time j.castSucc)) with
      hold | hyoung
    · exact (H.toHistory.event j).incoming.exists_spatialCanonicalWitness_of_canonicalOn hA1 hA2
        le_rfl hcOn hat ht₀' htη₃ hts hR hold
    by_cases hcw : H.CapWindowPoint records j.castSucc y t Dx θcap
    · obtain ⟨W, hW'⟩ := hW j.castSucc (H.time j.succ) (H.toHistory.event j).incoming
        (H.event_initial j) hderP t hat hts
        ((H.toHistory.event j).incoming.derivativeBoundBefore_of_derivativeBoundOn hd hdOn
          htη₃.le hts.le) y hcw hR (hgOn y t hat ht₀' htη₃ hts hR)
      exact ⟨W.enlargeConstants hB1 hB2, hW'.enlarge_constants hB1 hB2⟩
    · obtain ⟨W, hW'⟩ := hYoung y t hat ht₀' htη hts hR hyoung hcw
      exact ⟨W.enlargeConstants hX1 hX2, hW'.enlarge_constants hX1 hX2⟩
  · obtain ⟨η₃, hη₃, hdOn, hgOn, hcOn⟩ := hC3
    obtain ⟨η, hη, hηη₃, -, hYoung⟩ :=
      hXH.2 s G hG hpinchG hcanL hderL hgradL hspatL hncL t₀ ht₀ hc hd hg hsp hn η₃ hη₃ hdOn hgOn
        hcOn
    refine ⟨η, hη, fun y t hat ht₀' htη hts hR => ?_⟩
    have htη₃ : t < t₀ + η₃ := htη.trans_le (by linarith)
    rcases le_or_gt τmin (G.flow.scalar t y * (t - H.time (Fin.last H.eventCount))) with
      hold | hyoung
    · exact G.exists_spatialCanonicalWitness_of_canonicalOn hA1 hA2 le_rfl hcOn hat ht₀' htη₃ hts
        hR hold
    by_cases hcw : H.CapWindowPoint records (Fin.last H.eventCount) y t Dx θcap
    · obtain ⟨W, hW'⟩ := hW (Fin.last H.eventCount) s G hG.2 hderL t hat hts
        (G.derivativeBoundBefore_of_derivativeBoundOn hd hdOn htη₃.le hts.le) y hcw hR
        (hgOn y t hat ht₀' htη₃ hts hR)
      exact ⟨W.enlargeConstants hB1 hB2, hW'.enlarge_constants hB1 hB2⟩
    · obtain ⟨W, hW'⟩ := hYoung y t hat ht₀' htη hts hR hyoung hcw
      exact ⟨W.enlargeConstants hX1 hX2, hW'.enlarge_constants hX1 hX2⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end SpatialCanonicalContinuationCasesSource

section UniformCapWindowBirthSpatialCanonicalWitnessPortSource

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.RicciRestriction
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace RetainedCoreHistory

theorem exists_uniform_capWindowPoint_spatialCanonicalWitness_at_birth
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric),
    ∀ (Ctime Cgrad : ℝ≥0) (Dw θcap : ℝ), 0 < Dw → θcap < 1 →
    ∃ (Rcap : ℝ) (mcap : ℕ), Dw + 1 < Rcap ∧
    ∀ qcan : ℝ, 0 < qcan →
    ∃ (δmax ρmax εcap : ℝ), 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧
    ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
      p₀.modelAccuracy ≤ εcap → Rcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
      δbound ≤ δmax → ρbound ≤ ρmax →
    ∀ H : RetainedCoreHistory.{u}, Nonempty (InitialIdentification P₀ g₀ H.toHistory) →
      p₀.recenterConstant * δbound ≤ 1 / 2 →
    ∀ (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
      Gk.flow.metric (H.time k) = H.initialMetric k →
      H.EventSlabsDerivative Ctime qcan k →
      Gk.DerivativeBoundBefore Ctime qcan s → Gk.GradientBoundBefore Cgrad qcan s →
    ∀ y : (H.stage k).Carrier, H.CapWindowPoint records k y (H.time k) Dw θcap →
      qcan < metricScalarAt (H.initialMetric k) y →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.initialMetric k) ε Cs (max Cs (Cgrad : ℝ)) y,
        W.capTubeHasNeckChart ε := by
  obtain ⟨Cw, hCw, hM4⟩ := exists_window_spatialCanonicalWitness_of_standard_close hε hε'
  refine ⟨Cw, hCw, ?_⟩
  intro P₀ g₀
  obtain ⟨a₀, ha₀, hHI⟩ := exists_pos_fixedHamiltonIveyRegion_for_identified_histories P₀ g₀
  intro Ctime Cgrad Dw θcap hDw hθcap
  set Θ : ℝ := (max θcap (1 / 2) + 1) / 2 with hΘdef
  have hm : max θcap (1 / 2) < 1 := max_lt hθcap (by norm_num)
  have hΘ1 : Θ < 1 := by dsimp [Θ]; linarith
  have hΘ0 : 0 < Θ := by
    have := le_max_right θcap (1 / 2 : ℝ)
    dsimp [Θ]
    linarith
  have hθΘlt : θcap < Θ := by
    have := le_max_left θcap (1 / 2 : ℝ)
    dsimp [Θ]
    linarith
  obtain ⟨eta, heta, hlower⟩ :=
    exists_uniform_standard_metric_scalar_lower_comparison Θ hΘ0.le hΘ1
  obtain ⟨Λ, hΛ, hplace⟩ := StandardSolution.exists_window_ball_placement hΘ1
  set L := 4 * Cw + 1 with hLdef
  have hL0 : 0 ≤ L := by positivity
  have hΛL : 0 ≤ Λ * (L + 1) := by positivity
  obtain ⟨D, N, e, hrD, he, hwin⟩ := hM4 Θ (Dw + 1 + Λ * (L + 1)) hΘ1
  have hD : 0 < D := by linarith
  obtain ⟨Pb, Creset, Cb, -, -, hCb, hbridge⟩ :=
    exists_standard_comparison_of_cap_window_trace.{u} Θ Ctime hΘ0 hΘ1
  obtain ⟨R, hR, m, -, ζ, δ₀, hζ, -, hδ₀, hbr⟩ := hbridge D e eta hD he heta N
  refine ⟨R, m, by linarith, ?_⟩
  intro qcan hqcan
  set ρmax := min (Real.sqrt (Cb / (4 * qcan))) (Real.sqrt (a₀ / 2)) with hρdef
  have hρmax : 0 < ρmax := lt_min (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr (by positivity))
  have hρ₁ : ρmax ^ 2 ≤ Cb / (4 * qcan) := by
    have h := pow_le_pow_left₀ hρmax.le (min_le_left _ _) 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hρ₂ : ρmax ^ 2 ≤ a₀ / 2 := by
    have h := pow_le_pow_left₀ hρmax.le (min_le_right _ _) 2
    rwa [Real.sq_sqrt (by positivity)] at h
  refine ⟨δ₀, ρmax, ζ, hδ₀, hρmax, hζ, ?_⟩
  intro p₀ δbound ρbound hacc hrad hord hδb hρb H hId hΛδ p records hrec k s Gk hGk hderiv
    hcur hgrad y hcap hRy
  rw [← hGk] at hRy ⊢
  change qcan < Gk.flow.scalar (H.time k) y at hRy
  have hgradBirth := Gk.abs_scalarDifferential_le_at_birth_of_gradientBoundBefore
    hqcan hgrad y hRy
  obtain ⟨j, hl, A, b, x, hanchor, hxD, hage⟩ := hcap
  obtain ⟨hHI1, hHI2⟩ := hHI H.toHistory hId.some
  set q := ((records j).static b).neck.scale with hqdef
  have hq : 0 < q := ((records j).static b).neck.scale_pos
  obtain ⟨hbirth, haq⟩ := hrec.birth_scale_bounds hΛδ j b hqcan hCb ha₀ hρb hρ₁ hρ₂
  have hbirth1 : qcan ≤ Cb * q := by linarith
  have hba : H.time j.succ ≤ H.time k := H.time_strictMono.monotone hl
  have hθΘ : θcap ≤ Θ := hθΘlt.le
  have hxD' : ‖x.val‖ < D + 1 := by linarith
  have hslack : H.time k < H.time k + (Θ - θcap) / q :=
    lt_add_of_pos_right _ (div_pos (sub_pos.mpr hθΘlt) hq)
  obtain ⟨t', hkt', ht'⟩ := exists_between (lt_min Gk.lt hslack)
  have hts : t' < s := ht'.trans_le (min_le_left _ _)
  have hprobe : t' - H.time k ≤ (Θ - θcap) * q⁻¹ := by
    rw [← div_eq_mul_inv]
    linarith [ht'.trans_le (min_le_right _ _)]
  have hage' : t' - H.time j.succ ≤ Θ * q⁻¹ := by
    calc t' - H.time j.succ = (H.time k - H.time j.succ) + (t' - H.time k) := by ring
      _ ≤ θcap * q⁻¹ + (Θ - θcap) * q⁻¹ := add_le_add hage hprobe
      _ = Θ * q⁻¹ := by ring
  obtain ⟨G, L', hG, -, hL, -, -, -, -, -, -, -, z, hzx, hy, Ξ, hΞs, -, hΞmark, hΞ, gflow, S,
      -, hS2, hS3, -, hS5, -, -, Q, -, hclose⟩ :=
    hbr H p₀ δbound ρbound records hrec hδb hrad hord hacc qcan a₀ Θ hqcan le_rfl hHI1 hHI2 k s
      Gk hGk hderiv t' hkt' hts (Gk.derivativeBoundBefore_mono hts.le hcur)
      j hl y A b x hanchor hage' hxD' hbirth1 haq
  have hyz : (Ξ z).val.val = y := congrArg Subtype.val hΞmark
  set T := q * (H.time k - H.time j.succ) with hTdef
  have hT0 : 0 ≤ T := mul_nonneg hq.le (sub_nonneg.mpr hba)
  have hTθ : T ≤ θcap := by
    have h1 := mul_le_mul_of_nonneg_left hage hq.le
    rwa [mul_comm θcap, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at h1
  have hTΘ : T ∈ Icc 0 Θ := ⟨hT0, hTθ.trans hθΘ⟩
  have hTmem : T ∈ Icc 0 (q * (t' - H.time j.succ)) :=
    ⟨hT0, mul_le_mul_of_nonneg_left (sub_le_sub_right hkt'.le _) hq.le⟩
  have htT : H.time j.succ + T / q = H.time k := by
    rw [hTdef, mul_div_cancel_left₀ _ hq.ne']
    ring
  have hST := H.capWindow_flow_metric_eq Gk hl hΞ hq hG hL hS2 hS5 T hTmem (by rw [htT])
  rw [htT] at hST
  have hΦ := H.toHistory.isLocalDiffeomorph_backwardSurvivorIncomingDomain_val_val j.succ k hl G hΞ
  have hinj := H.toHistory.injective_backwardSurvivorIncomingDomain_val_val j.succ k hl G
    hΞs.isEmbedding.injective
  have hgradBirthZ := hyz.symm ▸ hgradBirth
  have hRyZ := hyz.symm ▸ hRy
  clear hgradBirth hRy
  set C2 := max Cw (Cgrad : ℝ) with hC2def
  have hgradY : ∀ w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Ξ z).val.val,
      |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt (Gk.flow.metric (H.time k)))
        (Ξ z).val.val w)| ≤
        C2 * metricScalarAt (Gk.flow.metric (H.time k)) (Ξ z).val.val *
          Real.sqrt (metricScalarAt (Gk.flow.metric (H.time k)) (Ξ z).val.val) *
          Real.sqrt ((Gk.flow.metric (H.time k)).inner (Ξ z).val.val w w) := by
    intro w
    refine (hgradBirthZ w).trans ?_
    have hRpos : 0 ≤ Gk.flow.scalar (H.time k) (Ξ z).val.val := (hqcan.trans hRyZ).le
    gcongr
    all_goals first
      | exact le_max_right _ _
      | exact le_rfl
      | exact mul_nonneg ((NNReal.coe_nonneg Cgrad).trans (le_max_right Cw _)) hRpos
  have hgS := abs_mfderiv_metricScalarAt_localPullMetric_scaleMetric_le
    (Gk.flow.metric (H.time k)) (fun w => (Ξ w).val.val) hΦ hq z hgradY
  have hinner : ∀ (v : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) (w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel v),
      (1 / 2) * ((Q.val.metric T).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)).inner v w w ≤
        (S.metric T).inner v w w := fun v w =>
    (hlower Q (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) (S.metric T) T hTΘ v
      (fun i hi => ((hclose T hTmem).2 i hi v).le)).1 w
  have hlow := (hlower Q (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) (S.metric T) T hTΘ z
    (fun i hi => ((hclose T hTmem).2 i hi z).le)).2
  rw [metricScalarAt_restrictOpen] at hlow
  have hQ1 : 1 ≤ metricScalarAt (Q.val.metric T) z.val :=
    Q.val.one_le_scalar T (Q.mem_domain_of_mem_Icc hΘ1 hTΘ) z.val
  have hzr : ‖(z : EuclideanSpace ℝ (Fin 3))‖ + Λ * (L + 1) < D + 1 := by
    rw [hzx]
    linarith only [hxD, hrD]
  obtain ⟨hcpt, -⟩ := hplace D L z hL0 hzr Q T hTΘ (S.metric T) hinner
  let Sshort := S
  have hSshort : IsSolutionOn Sshort (Analysis.TimeInterval.RealTimeInterval.closed 0 T hT0) := by
    apply isSolutionOn_timeRestrict hS3
    · intro τ hτ
      exact ⟨hτ.1, hτ.2.trans hTmem.2⟩
    · intro τ hτ
      exact ⟨hτ.1, hτ.2.trans_le hTmem.2⟩
  have key : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (localPullMetric (scaleMetric q hq
      (Gk.flow.metric (H.time k))) (fun w => (Ξ w).val.val) hΦ) ε Cw C2 z,
      W.capTubeHasNeckChart ε ∧ 2 * W.radius < L := by
    rw [← hST]
    have hgS' : ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
        |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt (S.metric T)) z v)| ≤
          C2 * S.scalar T z * Real.sqrt (S.scalar T z) *
            Real.sqrt ((S.metric T).inner z v v) := by
      change ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
        |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt (S.metric T)) z v)| ≤
          C2 * metricScalarAt (S.metric T) z *
            Real.sqrt (metricScalarAt (S.metric T) z) *
            Real.sqrt ((S.metric T).inner z v v)
      rw [hST]
      exact hgS
    obtain ⟨W, hW⟩ := hwin Q T hT0 (hTθ.trans hθΘ) Sshort hSshort
      (fun τ hτ i hi v => (hclose τ ⟨hτ.1, hτ.2.trans hTmem.2⟩).1 i hi v)
      z (by rw [hzx]; linarith only [hxD, hΛL]) C2
      (le_max_left _ _) hgS'
    refine ⟨W, hW, ?_⟩
    have hRS : 1 / 2 ≤ metricScalarAt (S.metric T) z := by linarith only [hlow, hQ1]
    have hs : 1 / 2 ≤ Real.sqrt (metricScalarAt (S.metric T) z) := by
      have h := Real.sqrt_le_sqrt (show (1 / 2 : ℝ) ^ 2 ≤ metricScalarAt (S.metric T) z by
        linarith only [hRS])
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hr0 : 0 ≤ W.radius :=
      (inv_nonneg.mpr (Real.sqrt_nonneg _)).trans W.radius_lower
    have hup := W.radius_upper
    have hSS : metricScalarAt (Sshort.metric T) z = metricScalarAt (S.metric T) z := rfl
    rw [hSS, le_div_iff₀ (Real.sqrt_pos.mpr (by linarith only [hRS]))] at hup
    linarith only [mul_le_mul_of_nonneg_left hs hr0, hup, hLdef]
  obtain ⟨W, hW, hWr⟩ := key
  rw [hST] at hcpt
  have hscale : scaleMetric q⁻¹ (inv_pos.mpr hq)
      (scaleMetric q hq (Gk.flow.metric (H.time k))) =
      Gk.flow.metric (H.time k) :=
    SmoothRiemannianMetric.ext_inner fun v w₁ w₂ => by
      simp only [scaleMetric_inner]
      field_simp
  have outputScaled : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (scaleMetric q⁻¹ (inv_pos.mpr hq)
      (scaleMetric q hq (Gk.flow.metric (H.time k))))
      ε Cw C2 (Ξ z).val.val, W.capTubeHasNeckChart ε := by
    exact ⟨((W.pushforwardOfInjectiveULift hΦ hinj hWr hcpt).scaleMetric q⁻¹ (inv_pos.mpr hq)),
      DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart.scaleMetric q⁻¹ (inv_pos.mpr hq)
        (hW.pushforwardOfInjectiveULift hΦ hinj hWr hcpt)⟩
  have output : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (Gk.flow.metric (H.time k))
      ε Cw C2 (Ξ z).val.val, W.capTubeHasNeckChart ε :=
    Eq.mp (congrArg (fun g => ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε Cw C2 (Ξ z).val.val,
      W.capTubeHasNeckChart ε) hscale) outputScaled
  exact hyz ▸ output

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
end

end UniformCapWindowBirthSpatialCanonicalWitnessPortSource
