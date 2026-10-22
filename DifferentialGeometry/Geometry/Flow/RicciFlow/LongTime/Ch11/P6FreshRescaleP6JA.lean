import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6KappaRescaleP6CK
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6VolumeRescaleCXSP
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6PickedBallKappaC11PK
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Kappa.KappaWireConstsP6M6

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

variable (K : RetainedCoreHistory.{u}) {c : ℝ} (hc : 0 < c)

theorem hasSmallParabolicCurvature_of_rescale_P6JA (t : Icc (0 : ℝ) K.toHistory.horizon)
    (p : (K.toHistory.stageAt t).Carrier) {r : ℝ}
    (h : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K.rescale_P6N c hc).toHistory
      (K.rescaleTime_P6X hc t) (K.castRescale_P6X hc t p) r) :
    DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory t p (r * Real.sqrt c) := by
  obtain ⟨hr, a', hat', ha', htr⟩ := h
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  obtain ⟨a, rfl⟩ : ∃ a, K.rescaleTime_P6X hc a = a' :=
    ⟨K.unscaleTime_P6X hc a', K.rescale_unscaleTime_P6X hc a'⟩
  have hat : a ≤ t := (div_le_div_iff_of_pos_right hc).mp
    (show (a : ℝ) / c ≤ (t : ℝ) / c from hat')
  refine ⟨mul_pos hr hs, a, hat, ?_, fun x hx => ?_⟩
  · have ha'' : (a : ℝ) / c = (t : ℝ) / c - r ^ 2 := ha'
    rw [div_eq_iff hc.ne'] at ha''
    rw [ha'', sub_mul, div_mul_cancel₀ _ hc.ne', mul_pow, Real.sq_sqrt hc.le]
  · have hx' : K.castRescale_P6X hc t x ∈ riemannianBallOf
        ((K.rescale_P6N c hc).toHistory.stageMetric
          ((K.rescale_P6N c hc).toHistory.activeStage (K.rescaleTime_P6X hc t))
          (K.rescaleTime_P6X hc t)) (K.castRescale_P6X hc t p) r := by
      have h := K.ball_castRescale_P6X hc t p x hx
      rwa [mul_div_cancel_right₀ _ hs.ne'] at h
    obtain ⟨B, hB⟩ := htr _ hx'
    refine ⟨K.traceOfRescaleAt_P6CK hc hat B, ?_⟩
    have hctl := K.isRmControlled_of_rescale_P6CK hc hat B hB
    rwa [mul_assoc] at hctl

theorem kappaSeedWindowFwd_rescale_P6JA {nr : ℝ → ℝ} {A κ T : ℝ}
    (h : KappaSeedWindowFwd_C11PK nr A κ T K.toHistory) :
    KappaSeedWindowFwd_C11PK (fun w => nr (c * w) / Real.sqrt c) A κ (T / c)
      (K.rescale_P6N c hc).toHistory := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  intro t' p' r' hT ht hsm hvol hnr aSeed' haT' hclock seedTrace' v' hav' hvt' hv' x' hx' ρ' hρ0
    hρr hball
  obtain ⟨t, rfl⟩ : ∃ t, K.rescaleTime_P6X hc t = t' :=
    ⟨K.unscaleTime_P6X hc t', K.rescale_unscaleTime_P6X hc t'⟩
  obtain ⟨p, rfl⟩ := K.castRescale_surj_P6CK hc t p'
  obtain ⟨a, rfl⟩ : ∃ a, K.rescaleTime_P6X hc a = aSeed' :=
    ⟨K.unscaleTime_P6X hc aSeed', K.rescale_unscaleTime_P6X hc aSeed'⟩
  obtain ⟨v, rfl⟩ : ∃ v, K.rescaleTime_P6X hc v = v' :=
    ⟨K.unscaleTime_P6X hc v', K.rescale_unscaleTime_P6X hc v'⟩
  obtain ⟨x, rfl⟩ := K.castRescale_surj_P6CK hc v x'
  have hr2 : (r' * Real.sqrt c) ^ 2 = r' ^ 2 * c := by rw [mul_pow, Real.sq_sqrt hc.le]
  have hat : a ≤ t := (div_le_div_iff_of_pos_right hc).mp
    (show (a : ℝ) / c ≤ (t : ℝ) / c from haT')
  have hav : a ≤ v := (div_le_div_iff_of_pos_right hc).mp
    (show (a : ℝ) / c ≤ (v : ℝ) / c from hav')
  have hvt : v ≤ t := (div_le_div_iff_of_pos_right hc).mp
    (show (v : ℝ) / c ≤ (t : ℝ) / c from hvt')
  have hT0 : T ≤ (t : ℝ) := (div_le_div_iff_of_pos_right hc).mp
    (show T / c ≤ (t : ℝ) / c from hT)
  have ht0 : 2 * (r' * Real.sqrt c) ^ 2 < (t : ℝ) := by
    have h1 := (lt_div_iff₀ hc).mp (show 2 * r' ^ 2 < (t : ℝ) / c from ht)
    rw [hr2]
    linarith
  have hsm0 := K.hasSmallParabolicCurvature_of_rescale_P6JA hc t p hsm
  have hvol0 : ENNReal.ofReal (A⁻¹ * (r' * Real.sqrt c) ^ 3) ≤
      ballVolume (K.toHistory.stageMetric (K.toHistory.activeStage t) t) p (r' * Real.sqrt c) := by
    refine (le_ballVolume_castRescale_iff_CXSP hc (v := t) (p := p) (κ := A⁻¹)
      (r := r' * Real.sqrt c)).mp ?_
    rw [mul_div_cancel_right₀ _ hs.ne']
    exact hvol
  have hnr0 : ∀ w : ℝ, (t : ℝ) - (r' * Real.sqrt c) ^ 2 / 2 ≤ w → w ≤ (t : ℝ) →
      nr w ≤ r' * Real.sqrt c := by
    intro w hw1 hw2
    rw [hr2] at hw1
    have hlo : (t : ℝ) / c - r' ^ 2 / 2 ≤ w / c := by
      rw [le_div_iff₀ hc, sub_mul, div_mul_cancel₀ _ hc.ne']
      linarith
    have hhi : w / c ≤ (t : ℝ) / c := div_le_div_of_nonneg_right hw2 hc.le
    have h3 : nr (c * (w / c)) / Real.sqrt c ≤ r' := hnr (w / c) hlo hhi
    rw [mul_div_cancel₀ w hc.ne'] at h3
    exact (div_le_iff₀ hs).mp h3
  have hclock0 : (a : ℝ) = (t : ℝ) - (r' * Real.sqrt c) ^ 2 := by
    have h1 : (a : ℝ) / c = (t : ℝ) / c - r' ^ 2 := hclock
    rw [div_eq_iff hc.ne'] at h1
    rw [h1, sub_mul, div_mul_cancel₀ _ hc.ne', hr2]
  have hv0 : (t : ℝ) - (r' * Real.sqrt c) ^ 2 / 2 ≤ (v : ℝ) := by
    have h1 : (t : ℝ) / c - r' ^ 2 / 2 ≤ (v : ℝ) / c := hv'
    have h2 := mul_le_mul_of_nonneg_right h1 hc.le
    rw [sub_mul, div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ hc.ne'] at h2
    rw [hr2]
    linarith
  have h1' : (K.rescale_P6N c hc).toHistory.activeStage (K.rescaleTime_P6X hc a) ≤
      K.toHistory.activeStage v :=
    (K.activeStage_rescaleTime_P6X hc a).le.trans (K.toHistory.activeStage_mono hav)
  have h2' : K.toHistory.activeStage v ≤
      (K.rescale_P6N c hc).toHistory.activeStage (K.rescaleTime_P6X hc t) :=
    (K.toHistory.activeStage_mono hvt).trans (K.activeStage_rescaleTime_P6X hc t).ge
  have hpt : seedTrace'.point ((K.rescale_P6N c hc).toHistory.activeStage (K.rescaleTime_P6X hc v))
      ((K.rescale_P6N c hc).toHistory.activeStage_mono hav')
      ((K.rescale_P6N c hc).toHistory.activeStage_mono hvt') =
      K.castRescale_P6X hc v ((K.traceOfRescaleAt_P6CK hc hat seedTrace').point
        (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
        (K.toHistory.activeStage_mono hvt)) := by
    have hh : HEq ((K.traceOfRescaleAt_P6CK hc hat seedTrace').point (K.toHistory.activeStage v)
        (K.toHistory.activeStage_mono hav) (K.toHistory.activeStage_mono hvt))
        (seedTrace'.point ((K.rescale_P6N c hc).toHistory.activeStage (K.rescaleTime_P6X hc v))
          ((K.rescale_P6N c hc).toHistory.activeStage_mono hav')
          ((K.rescale_P6N c hc).toHistory.activeStage_mono hvt')) := by
      rw [K.traceOfRescaleAt_point_P6CK hc hat seedTrace' _ _ _ h1' h2']
      exact point_heq_P6CK seedTrace' (K.activeStage_rescaleTime_P6X hc v).symm _ _ _ _
    exact eq_of_heq (hh.symm.trans (K.heq_castRescale_P6X hc v _).symm)
  rw [hpt] at hx'
  have hx0 : x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
      ((K.traceOfRescaleAt_P6CK hc hat seedTrace').point (K.toHistory.activeStage v)
        (K.toHistory.activeStage_mono hav) (K.toHistory.activeStage_mono hvt))
      (A * (r' * Real.sqrt c)) := by
    refine K.ball_of_castRescale_P6CK hc v _ x ?_
    rw [mul_div_assoc, mul_div_cancel_right₀ _ hs.ne']
    exact hx'
  have hctrl := K.ctrl_of_rescale_P6CK hc v x hball
  have hρ0' : 0 ≤ ρ' * Real.sqrt c := mul_nonneg hρ0 hs.le
  have hρr' : ρ' * Real.sqrt c < r' * Real.sqrt c / 100 := by
    have h1 := mul_lt_mul_of_pos_right hρr hs
    linarith
  have hres := h t p (r' * Real.sqrt c) hT0 ht0 hsm0 hvol0 hnr0 a hat hclock0
    (K.traceOfRescaleAt_P6CK hc hat seedTrace') v hav hvt hv0 x hx0 (ρ' * Real.sqrt c) hρ0' hρr'
    hctrl
  have hfin := (le_ballVolume_castRescale_iff_CXSP hc (v := v) (p := x) (κ := κ)
    (r := ρ' * Real.sqrt c)).mpr hres
  rwa [mul_div_cancel_right₀ _ hs.ne'] at hfin

end RetainedCoreHistory

theorem KappaSeedWindowFwd_C11PK.congr_nr_P6JA {nr nr' : ℝ → ℝ} {A κ T : ℝ}
    {H : ObservedHistory.{u}} (hnr : ∀ s : ℝ, 0 ≤ s → nr s = nr' s)
    (h : KappaSeedWindowFwd_C11PK nr A κ T H) : KappaSeedWindowFwd_C11PK nr' A κ T H := by
  intro t p r hT ht hsm hvol hw
  refine h t p r hT ht hsm hvol (fun w hw1 hw2 => ?_)
  have hw0 : 0 ≤ w := by nlinarith [sq_nonneg r]
  rw [hnr w hw0]
  exact hw w hw1 hw2

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery

theorem fresh_rescale_adapter_P6JA {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {nr : ℝ → ℝ} {A κ T : ℝ}
    (hsup : ∀ n, KappaSeedWindowFwd_C11PK nr A κ T (F.tower.history n).toHistory) :
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) (k : ℕ),
      KappaSeedWindowFwd_C11PK (fun w => nr (c k * w) / Real.sqrt (c k)) A κ
        (T / c k) ((F.tower.history (ind k)).rescale_P6N (c k) (hc k)).toHistory :=
  fun ind _ hc k => (F.tower.history (ind k)).kappaSeedWindowFwd_rescale_P6JA (hc k) (hsup (ind k))

theorem params_eq_q_P6JA {N q d : CutoffParameters}
    (hN : ∀ t : ℝ, 0 ≤ t → N.delta t = d.delta t ∧ N.neckRadius t = d.neckRadius t)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = d.delta t ∧ q.neckRadius t = d.neckRadius t) :
    ∀ t : ℝ, 0 ≤ t → N.delta t = q.delta t ∧ N.neckRadius t = q.neckRadius t :=
  fun t ht => ⟨(hN t ht).1.trans (hq t ht).1.symm, (hN t ht).2.trans (hq t ht).2.symm⟩

theorem freshSupply_q_of_certifiedTower_P6JA {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {εReserve : ℝ}
    (T : BlockTower_C11W pB Γ P g Cdist 1 (capWindowRadius_C11E + 1) εReserve)
    (hcert : ∀ j, BudgetCertificate_C11GT2 pB.recenterConstant Γ.Ctime j (T.block j)
      (T.lookahead j) (T.request j))
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hF : F.tower = T.toChain.tower) (q : CutoffParameters)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t)
    (hP3 : CollarWindowSupply_C11E.{u} pB) (hprof : ModelConstraintsSupply_C11E pB εProf_C11E.{u})
    (hacc₀ : pB.modelAccuracy ≤
      epsilon0_C11FR Γ.epsilon (chainC1_C11KD Γ) (chainC2_C11KD Γ) P)
    {A : ℝ} (hA : 0 < A) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, 0 < Tf ∧ ∀ n,
      KappaSeedWindowFwd_C11PK (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory := by
  obtain ⟨F', hF', N, rad, Df, εf, cap, mf, hconst, hdiagN, hrad, hnr1, hev, hdomK3, hdomE,
    hdomU⟩ := blockData_consts_of_certifiedTower_P6M6 T hcert
  obtain rfl : F' = F := rawSurgery_eq_of_tower_eq_C11KW (hF'.trans hF.symm)
  obtain ⟨hε, hC1, hC2, -, hfix, hmrad, hmord, hmacc, -⟩ := hconst
  have hP3N : CollarWindowSupply_C11E.{u} N.params := by
    refine ⟨?_, hP3.2.trans_eq hmrad.symm⟩
    have key : ∀ (A A' : ℝ) (_ : A = A') (h1 : 0 < A) (h2 : 0 < A'),
        collarAdmitsAllOrders_C11E.{u} A h1 → collarAdmitsAllOrders_C11E.{u} A' h2 := by
      intro A A' e h1 h2 h
      subst e
      exact h
    exact key _ _ (by rw [hfix]) _ _ hP3.1
  have hprofN : ModelConstraintsSupply_C11E N.params εProf_C11E.{u} := by
    unfold ModelConstraintsSupply_C11E
    rw [hmacc, hmord, hmrad]
    exact hprof
  have hacc₀N := gap2_of_consts_P6M6 N hε hC1 hC2 hmacc hacc₀
  obtain ⟨κ, hκ, Tf, hTf, hsup⟩ := kappaSeedWindowFwd_of_retention_C11PK N rad Df εf cap mf hrad
    hnr1 hev hdomK3 hdomE hdomU hA hP3N hprofN hacc₀N
  have hNq := params_eq_q_P6JA hdiagN hq
  refine ⟨κ, hκ, Tf, hTf, fun n => (hsup n).congr_nr_P6JA (fun s hs => ?_)⟩
  exact (hNq (4 * s / 3) (by positivity)).2

theorem hsupA_of_certifiedTower_P6JA {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {εReserve : ℝ}
    (T : BlockTower_C11W pB Γ P g Cdist 1 (capWindowRadius_C11E + 1) εReserve)
    (hcert : ∀ j, BudgetCertificate_C11GT2 pB.recenterConstant Γ.Ctime j (T.block j)
      (T.lookahead j) (T.request j))
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hF : F.tower = T.toChain.tower) (q : CutoffParameters)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t)
    (hP3 : CollarWindowSupply_C11E.{u} pB) (hprof : ModelConstraintsSupply_C11E pB εProf_C11E.{u})
    (hacc₀ : pB.modelAccuracy ≤
      epsilon0_C11FR Γ.epsilon (chainC1_C11KD Γ) (chainC2_C11KD Γ) P) :
    ∀ Aseed : ℝ, 1 < Aseed → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ,
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) (k : ℕ),
        KappaSeedWindowFwd_C11PK
          (fun w => q.neckRadius (4 * (c k * w) / 3) / Real.sqrt (c k)) (Aseed + 7) κ
          (Tf / c k) ((F.tower.history (ind k)).rescale_P6N (c k) (hc k)).toHistory := by
  intro Aseed hA
  obtain ⟨κ, hκ, Tf, -, hsup⟩ := freshSupply_q_of_certifiedTower_P6JA T hcert F hF q hq hP3 hprof
    hacc₀ (A := Aseed + 7) (by linarith)
  exact ⟨κ, hκ, Tf, fresh_rescale_adapter_P6JA hsup⟩

theorem hprof_hacc_of_epsP6_P6JA {P : OrientedThreeStage.{u}} {pB : CutoffParameters}
    {Γ : ClosedBirthConstants} {εP6 : ℝ}
    (hεP6 : εP6 ≤ min εProf_C11E.{u}
      (epsilon0_C11FR Γ.epsilon (chainC1_C11KD Γ) (chainC2_C11KD Γ) P))
    (hacc : pB.modelAccuracy ≤ εP6) (hrad : capWindowRadius_C11E + 1 ≤ pB.modelRadius)
    (hord : 2 ≤ pB.modelOrder) :
    ModelConstraintsSupply_C11E pB εProf_C11E.{u} ∧
      pB.modelAccuracy ≤ epsilon0_C11FR Γ.epsilon (chainC1_C11KD Γ) (chainC2_C11KD Γ) P := by
  have h1 := hacc.trans hεP6
  refine ⟨⟨h1.trans (min_le_left _ _), hord, ?_⟩, h1.trans (min_le_right _ _)⟩
  have hte := DifferentialGeometry.RicciFlow.StandardCap.transitionEnd_pos
  unfold capWindowRadius_C11E at hrad
  linarith

theorem hsupA_of_hP6bEnv_P6JA {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {εReserve : ℝ} {εP6 : ℝ}
    (hεP6 : εP6 ≤ min εProf_C11E.{u}
      (epsilon0_C11FR Γ.epsilon (chainC1_C11KD Γ) (chainC2_C11KD Γ) P))
    (hcollar : collarAdmitsAllOrders_C11E.{u} pB.fixed.collarLength pB.fixed.collar_pos)
    (T : BlockTower_C11W pB Γ P g Cdist 1 (capWindowRadius_C11E + 1) εReserve)
    (hcert : ∀ j, BudgetCertificate_C11GT2 pB.recenterConstant Γ.Ctime j (T.block j)
      (T.lookahead j) (T.request j))
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (hF : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t)
    (hacc : pB.modelAccuracy ≤ εP6) (hrad : capWindowRadius_C11E + 1 ≤ pB.modelRadius)
    (hord : 2 ≤ pB.modelOrder) :
    ∀ Aseed : ℝ, 1 < Aseed → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ,
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) (k : ℕ),
        KappaSeedWindowFwd_C11PK
          (fun w => q.neckRadius (4 * (c k * w) / 3) / Real.sqrt (c k)) (Aseed + 7) κ
          (Tf / c k) ((F.tower.history (ind k)).rescale_P6N (c k) (hc k)).toHistory := by
  obtain ⟨hprof, hacc₀⟩ := hprof_hacc_of_epsP6_P6JA hεP6 hacc hrad hord
  exact hsupA_of_certifiedTower_P6JA T hcert F hF q hq ⟨hcollar, hrad⟩ hprof hacc₀

end DifferentialGeometry.RicciFlow.LongTime
