module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FirstExit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceSurvivalFromCapBounds
public import DifferentialGeometry.Analysis.Calculus.SeedSurvivalBudget
public import DifferentialGeometry.Analysis.Calculus.UniformSeedWindowConstants

public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_prepared_trace_survival
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {pBase : CutoffParameters} {Γ : ClosedBirthConstants}
        (S : History.PreparedSpatialChain pBase Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder →
        LargerBallCanonicalLateSupply F Γ.epsilon
          (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ)
          (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) →
      ∀ Afac : ℝ, 1 < Afac → ∃ Kwin : ℝ, 4 ≤ Kwin ∧
        ∀ L : ℝ, ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ n : ℕ,
        let H := (F.tower.history n).toHistory
        let C1 := firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ
        let C2 := secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        T₀ ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (Afac⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        q.neckRadius t ≤ r →
        ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
          (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono haT) p,
        ∀ (a : Icc (0 : ℝ) H.horizon) (haa : aSeed ≤ a) (hat : a ≤ t),
          (t : ℝ) - r ^ 2 / 2 ≤ (a : ℝ) →
        ∀ {x : (H.stageAt t).Carrier},
        ∀ {M qcan Q K ℓ D : ℝ}, M * r ^ 2 ≤ L →
          Kwin * (r ^ 2)⁻¹ ≤ qcan → qcan ≤ M →
          metricScalarAt (H.stageMetric (H.activeStage t) t) x ≤ M →
          Γ.Ctime * M * ((t : ℝ) - a) ≤ 1 / 2 →
          0 < ℓ → 0 < Q → 1 ≤ Q * (a : ℝ) →
          (C2.toNNReal : ℝ) * ℓ * Real.sqrt (2 * M) ≤ 1 / 4 → K * ℓ ^ 2 ≤ 1 →
          2 * Real.sqrt 3 * (4 * M / Q + max (8 * M / Q) (2 * Real.exp 4)) * Q ≤ K →
          D + 2 * ℓ ≤ Afac * r →
          riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x +
            ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - a)) < ENNReal.ofReal D →
          (∀ (u : Icc (0 : ℝ) H.horizon) (hau : a ≤ u) (hut : u ≤ t),
            ∀ B : BackwardPointTrace H (H.activeStage u) (H.activeStage t)
              (H.activeStage_mono hut) x,
            let A := seedTrace.restrictFirst (H.activeStage_mono (haa.trans hau))
              (H.activeStage_mono hut)
            ∀ (v : Icc (0 : ℝ) H.horizon) (_huv : u ≤ v) (_hvt : v ≤ t),
              (∀ (w : Icc (0 : ℝ) H.horizon) (huw : u ≤ w) (hwt : w ≤ t),
                v < w → w < t →
                A.pairEDist (hat := hut) B w huw hwt < ENNReal.ofReal D) →
              ∀ (w : Icc (0 : ℝ) H.horizon) (huw : u ≤ w) (hwt : w ≤ t),
                v < w → w < t →
                qcan ≤ metricScalarAt (H.stageMetric (H.activeStage w) w)
                  (B.point (H.activeStage w) (H.activeStage_mono huw)
                    (H.activeStage_mono hwt)) →
                H.HasSpatialCanonicalTimeControl Γ.epsilon C1 C2 Γ.Ctime w
                  (B.point (H.activeStage w) (H.activeStage_mono huw)
                    (H.activeStage_mono hwt))) →
          ∃ B : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
            (H.activeStage_mono hat) x,
          let A := seedTrace.restrictFirst (H.activeStage_mono haa) (H.activeStage_mono hat)
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
            A.pairEDist (hat := hat) B v hav hvt < ENNReal.ofReal D ∧
              A.pairEDist (hat := hat) B v hav hvt ≤
                A.pairEDist (hat := hat) B t hat le_rfl +
                  ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - v)) := by
  obtain ⟨εF, hεF, hfirst⟩ := exists_prepared_firstExit_of_regular_supply P g
  obtain ⟨εS, hεS, hsurvive⟩ := exists_trace_of_cap_scale_and_birth_bounds.{u}
  refine ⟨min εF εS, lt_min hεF hεS, ?_⟩
  intro pBase Γ S F q hTower hdiag hacc hrad hord hb Afac hA
  obtain ⟨Kwin, hKwin, hfirstL⟩ := hfirst S F q hTower hdiag
    (hacc.trans (min_le_left _ _)) hrad hord hb Afac hA
  obtain ⟨params, records, hmodelR, hmodelO, hmodelA, hparams, hcan, _hOld,
    hdecay, hrecent⟩ := exists_records_of_prepared_chain S F hTower q hdiag
  have haccS : params.modelAccuracy ≤ εS := by
    rw [hmodelA]
    exact hacc.trans (min_le_right _ _)
  have hordS : 2 ≤ params.modelOrder := by rwa [hmodelO]
  have hradS : DifferentialGeometry.Geometry.Neck.transitionEnd < params.modelRadius := by
    rw [hmodelR]
    unfold capWindowRadius at hrad
    linarith [DifferentialGeometry.Geometry.Neck.transitionEnd_pos]
  refine ⟨Kwin, hKwin, ?_⟩
  intro L
  obtain ⟨TF, hTF, hfirstN⟩ := hfirstL L
  obtain ⟨TS, hTS, hscale⟩ := exists_late_seed_record_scale
    (fun n => (F.tower.history n).toHistory) params records hdecay hrecent L
  refine ⟨max TF TS, hTF.trans_le (le_max_left _ _), ?_⟩
  intro n H C1 C2 t p r ht htime hsmall hvol hguard aSeed haT hclock seedTrace a haa hat
    hhalf x M qcan Q K ℓ D hML hqlo hqM hscalar hbudget hℓ hQ hlate hspace hKℓ hK
    hregion hmargin hgood
  have hr : 0 < r := hsmall.1
  have hi : 0 < (r ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hr)
  have hM : 0 < M :=
    ((mul_pos (by linarith : 0 < Kwin) hi).trans_le hqlo).trans_le hqM
  have hfirstU (u : Icc (0 : ℝ) H.horizon) (hau : a ≤ u) (hut : u ≤ t)
      (B : BackwardPointTrace H (H.activeStage u) (H.activeStage t)
        (H.activeStage_mono hut) x) :
      let A := seedTrace.restrictFirst (H.activeStage_mono (haa.trans hau))
        (H.activeStage_mono hut)
      ∀ (v : Icc (0 : ℝ) H.horizon) (huv : u ≤ v) (hvt : v ≤ t),
        A.pairEDist (hat := hut) B v huv hvt < ENNReal.ofReal D ∧
          A.pairEDist (hat := hut) B v huv hvt ≤
            A.pairEDist (hat := hut) B t hut le_rfl +
              ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - v)) := by
    let A := seedTrace.restrictFirst (H.activeStage_mono (haa.trans hau))
      (H.activeStage_mono hut)
    have hbudgetU : Γ.Ctime * M * ((t : ℝ) - u) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (show (a : ℝ) ≤ u from hau) (t : ℝ))
        (mul_nonneg Γ.Ctime.coe_nonneg hM.le)).trans hbudget
    have hlateU : 1 ≤ Q * (u : ℝ) :=
      hlate.trans (mul_le_mul_of_nonneg_left hau hQ.le)
    have hdist : A.pairEDist (hat := hut) B t hut le_rfl =
        riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x := by
      unfold BackwardPointTrace.pairEDist
      rw [A.endpoint_eq, B.endpoint_eq]
    have hmarginU : A.pairEDist (hat := hut) B t hut le_rfl +
        ENNReal.ofReal ((8 / ℓ) * ((t : ℝ) - u)) < ENNReal.ofReal D := by
      rw [hdist]
      exact (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (show (a : ℝ) ≤ u from hau) (t : ℝ))
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hℓ.le)))).trans_lt hmargin
    exact hfirstN n t p r ((le_max_left _ _).trans ht) htime hsmall hvol hguard
      aSeed haT hclock seedTrace u (haa.trans hau) hut (hhalf.trans hau) B
      hML hqlo hqM hscalar hbudgetU hℓ hQ hlateU hspace hKℓ hK hregion hmarginU
      (hgood u hau hut B)
  have hex : Nonempty (BackwardPointTrace H (H.activeStage a) (H.activeStage t)
      (H.activeStage_mono hat) x) := by
    refine hsurvive (records n) haccS hordS (hcan n) hradS
      (H.activeStage_mono hat) x M ?_ ?_
    · intro j hf hl b
      have hguardS : params.neckRadius t ≤ r := by
        rw [(hparams t t.2.1).2]
        exact hguard
      exact hscale t ((le_max_right _ _).trans ht) n j
        (crossed_event_mem_half_window H (by nlinarith) j hf hl)
        r M hr hguardS hML b
    · intro j hf hl B
      let u := H.stageTime j.succ
      have hau : a ≤ u := by
        change (a : ℝ) ≤ H.time j.succ
        by_contra h
        have hj := H.le_activeStage a j.succ (le_of_not_ge h)
        exact (not_le_of_gt j.castSucc_lt_succ) (hj.trans hf)
      have hut : u ≤ t :=
        (H.time_strictMono.monotone hl).trans (H.activeStage_time_le t)
      have hact : H.activeStage u = j.succ := H.activeStage_stageTime _
      let B' := B.restrictFirst (le_of_eq hact.symm) (H.activeStage_mono hut)
      have hstay := hfirstU u hau hut B'
      have hbound := B'.scalar_at_stage_time_le_two_mul (s := (u : ℝ)) hut hM hqM
        (fun w huw hwt huwl hwtl hR =>
          hgood u hau hut B' u le_rfl hut
            (fun v huv hvt _huvlt _hvtlt => (hstay v huv hvt).1)
            w huw hwt huwl hwtl hR) hscalar
        ((mul_le_mul_of_nonneg_left (sub_le_sub_left (show (a : ℝ) ≤ u from hau) (t : ℝ))
          (mul_nonneg Γ.Ctime.coe_nonneg hM.le)).trans hbudget)
        j.succ hact.le hl le_rfl le_rfl
      exact hbound
  obtain ⟨B⟩ := hex
  exact ⟨B, hfirstU a le_rfl hat B⟩

theorem exists_prepared_uniform_trace_window
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {pBase : CutoffParameters} {Γ : ClosedBirthConstants}
        (S : History.PreparedSpatialChain pBase Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder →
        LargerBallCanonicalLateSupply F Γ.epsilon
          (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ)
          (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) →
      ∀ Afac : ℝ, 1 < Afac → ∃ H0 : ℝ, 4 ≤ H0 ∧
        ∀ d0 Δ γ : ℝ, 0 ≤ d0 → 0 < Δ → 0 < γ → d0 + Δ + γ ≤ Afac →
        ∃ lam0 β0 : ℝ, 0 < lam0 ∧ 0 < β0 ∧
        ∀ m : ℝ, 1 / 2 ≤ m → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ n : ℕ,
        let H := (F.tower.history n).toHistory
        let C1 := firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ
        let C2 := secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        let Q := H0 * (r ^ 2)⁻¹
        let ell := (lam0 / (m + 1)) / Real.sqrt Q
        let β := β0 / (m + 1)
        T₀ ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (Afac⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        q.neckRadius t ≤ r →
        ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
          (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono haT) p,
        ∀ x : (H.stageAt t).Carrier,
          metricScalarAt (H.stageMetric (H.activeStage t) t) x ≤ m * Q →
          riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x ≤ ENNReal.ofReal (d0 * r) →
        ∃ (a : Icc (0 : ℝ) H.horizon) (haa : aSeed ≤ a) (hat : a ≤ t),
          (a : ℝ) = (t : ℝ) - β / Q ∧ Q * ((t : ℝ) - a) = β ∧
          ((∀ (u : Icc (0 : ℝ) H.horizon) (hau : a ≤ u) (hut : u ≤ t),
            ∀ B : BackwardPointTrace H (H.activeStage u) (H.activeStage t)
              (H.activeStage_mono hut) x,
            let A := seedTrace.restrictFirst (H.activeStage_mono (haa.trans hau))
              (H.activeStage_mono hut)
            ∀ (v : Icc (0 : ℝ) H.horizon) (_huv : u ≤ v) (_hvt : v ≤ t),
              (∀ (w : Icc (0 : ℝ) H.horizon) (huw : u ≤ w) (hwt : w ≤ t),
                v < w → w < t →
                A.pairEDist (hat := hut) B w huw hwt < ENNReal.ofReal ((d0 + Δ) * r)) →
              ∀ (w : Icc (0 : ℝ) H.horizon) (huw : u ≤ w) (hwt : w ≤ t),
                v < w → w < t →
                Q / 2 ≤ metricScalarAt (H.stageMetric (H.activeStage w) w)
                  (B.point (H.activeStage w) (H.activeStage_mono huw)
                    (H.activeStage_mono hwt)) →
                H.HasSpatialCanonicalTimeControl Γ.epsilon C1 C2 Γ.Ctime w
                  (B.point (H.activeStage w) (H.activeStage_mono huw)
                    (H.activeStage_mono hwt))) →
          ∃ B : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
            (H.activeStage_mono hat) x,
          let A := seedTrace.restrictFirst (H.activeStage_mono haa) (H.activeStage_mono hat)
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
            A.pairEDist (hat := hat) B v hav hvt < ENNReal.ofReal ((d0 + Δ) * r) ∧
              A.pairEDist (hat := hat) B v hav hvt ≤
                A.pairEDist (hat := hat) B t hat le_rfl +
                  ENNReal.ofReal ((8 / ell) * ((t : ℝ) - v))) := by
  obtain ⟨ε₀, hε₀, hsurvive⟩ := exists_prepared_trace_survival P g
  refine ⟨ε₀, hε₀, ?_⟩
  intro pBase Γ S F q hTower hdiag hacc hrad hord hb Afac hA
  obtain ⟨Kwin, _hKwin, hsurviveL⟩ :=
    hsurvive S F q hTower hdiag hacc hrad hord hb Afac hA
  let H0 := max 4 (2 * Kwin)
  have hH0 : 4 ≤ H0 := le_max_left _ _
  have hKw : 2 * Kwin ≤ H0 := le_max_right _ _
  refine ⟨H0, hH0, ?_⟩
  intro d0 Δ γ hd0 hΔ hγ hbuffer
  obtain ⟨k0, lam0, β0, _hk0, hlam0, hβ0, hscale⟩ :=
    exists_uniform_seed_window_scale hH0
      Γ.Ctime (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ).toNNReal hΔ hγ
  refine ⟨lam0, β0, hlam0, hβ0, ?_⟩
  intro m hm
  let k := k0 * (m + 1)
  obtain ⟨T₀, hT₀, hmain⟩ := hsurviveL (m * H0)
  refine ⟨T₀, hT₀, ?_⟩
  intro n H C1 C2 t p r Q ell β ht htime hsmall hvol hguard aSeed haT hclock seedTrace x
    hscalar hdist
  have hr : 0 < r := hsmall.1
  obtain ⟨hQ, hML, hqlo, hqM, hHIeq⟩ := seed_survival_thresholds hH0 hKw hm hr
  obtain ⟨hell, htau, htauR, hage, _hellR, hellγ, hgrad, hKell, _hKr, hHI, hbudget,
    hdrift⟩ := hscale m hm r t hr htime
  let tau := β / Q
  let a : Icc (0 : ℝ) H.horizon := ⟨(t : ℝ) - tau,
    ⟨by nlinarith only [htime, htauR, sq_nonneg r],
      (sub_le_self _ htau.le).trans t.2.2⟩⟩
  have haa : aSeed ≤ a := by
    change (aSeed : ℝ) ≤ (t : ℝ) - tau
    rw [hclock]
    nlinarith only [htauR, sq_nonneg r]
  have hat : a ≤ t := sub_le_self _ htau.le
  have hhalf : (t : ℝ) - r ^ 2 / 2 ≤ (a : ℝ) := by
    change (t : ℝ) - r ^ 2 / 2 ≤ (t : ℝ) - tau
    nlinarith only [htauR, sq_nonneg r]
  have hta : (t : ℝ) - a = tau := sub_sub_cancel _ _
  have hdepth : Q * ((t : ℝ) - a) = β := by
    rw [hta]
    exact mul_div_cancel₀ _ hQ.ne'
  obtain ⟨hregion, hmargin⟩ := seed_survival_margin hd0 hΔ hr hell htau.le
    hbuffer hellγ hdrift hdist
  refine ⟨a, haa, hat, rfl, hdepth, ?_⟩
  intro hgood
  have hbudgetA : Γ.Ctime * (m * Q) * ((t : ℝ) - a) ≤ 1 / 2 := by
    rwa [hta]
  have hHIA : 2 * Real.sqrt 3 * (4 * (m * Q) / Q +
      max (8 * (m * Q) / Q) (2 * Real.exp 4)) * Q ≤ k * Q :=
    hHIeq.trans_le hHI
  have hmarginA : riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x +
      ENNReal.ofReal ((8 / ell) * ((t : ℝ) - a)) < ENNReal.ofReal ((d0 + Δ) * r) := by
    rwa [hta]
  exact hmain n t p r ht htime hsmall hvol hguard aSeed haT hclock seedTrace a haa hat
    hhalf hML.le hqlo hqM hscalar hbudgetA hell hQ hage hgrad hKell hHIA hregion hmarginA hgood

end DifferentialGeometry.RicciFlow.LongTime
