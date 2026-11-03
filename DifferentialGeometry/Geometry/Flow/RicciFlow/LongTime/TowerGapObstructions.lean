module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NeckScaleAndTracedRegionCollarAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidualWithSpatialWitnessCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapDerivativeResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ParameterCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SelectorCompatibility

@[expose] public section

set_option autoImplicit false

noncomputable section
universe u
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
open Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal firstClosedTermCeiling secondClosedTermCeiling extendedFirstCeilingTerm extendedSecondCeilingTerm extendedTimeCeiling badSpatialWitnessCeiling badTransitionMargin)

namespace RetainedCoreHistory

theorem extendAt_horizon (H : RetainedCoreHistory.{u})
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {t : ℝ}
    (hat : H.time (Fin.last H.eventCount) < t) (hts : t < s) :
    (H.extendAt hend G hG hat hts).toHistory.horizon = t := rfl

theorem extendAt_eventCount (H : RetainedCoreHistory.{u})
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {t : ℝ}
    (hat : H.time (Fin.last H.eventCount) < t) (hts : t < s) :
    (H.extendAt hend G hG hat hts).eventCount = H.eventCount := rfl

theorem eq_extendAtTime_of_le (H : RetainedCoreHistory.{u})
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {t : ℝ}
    (hat : H.time (Fin.last H.eventCount) < t) (hts : t < s)
    (Tn : Icc (0 : ℝ) (H.extendAt hend G hG hat hts).toHistory.horizon)
    (h : H.extendAtTime hend G hG hat hts ≤ Tn) : Tn = H.extendAtTime hend G hG hat hts :=
  Subtype.ext (le_antisymm Tn.2.2 h)

theorem aSeed_eq (H : RetainedCoreHistory.{u})
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {t : ℝ}
    (hat : H.time (Fin.last H.eventCount) < t) (hts : t < s)
    (Tn aSeed : Icc (0 : ℝ) (H.extendAt hend G hG hat hts).toHistory.horizon) (r : ℝ)
    (h : H.extendAtTime hend G hG hat hts ≤ Tn) (ha : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2) :
    (aSeed : ℝ) = t - r ^ 2 := by
  rw [ha, H.eq_extendAtTime_of_le hend G hG hat hts Tn h]
  rfl

end RetainedCoreHistory

def gapR : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ 2

def gapAge : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)

def gapScale : ℕ → ℝ := fun n => 2 * gapR n

theorem gap_tR_window : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
    gapAge n < T / gapR n →
      2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * gapR n) < gapScale n := by
  intro T _ C _
  filter_upwards [eventually_gt_atTop ⌈T⌉₊] with n hn h
  exfalso
  have hT : T < (n : ℝ) + 1 := by
    have h1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
    have h2 : (⌈T⌉₊ : ℝ) < n := by exact_mod_cast hn
    linarith
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold gapAge gapR at h
  rw [div_lt_div_iff₀ hp (by positivity)] at h
  nlinarith

theorem gap_not_fixed_window : ∀ r : ℝ, 0 < r → ¬ ∀ M : ℝ, ∀ᶠ n in atTop,
    gapAge n < r ^ 2 → M * gapR n < gapScale n := by
  intro r hr h
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (pow_pos hr 2)
  obtain ⟨n, hn, hle⟩ := ((h 2).and (eventually_ge_atTop N)).exists
  have hp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hNn : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hle
  have hage : gapAge n < r ^ 2 :=
    lt_of_le_of_lt (one_div_le_one_div_of_le hp hNn) hN
  have := hn hage
  unfold gapScale at this
  exact lt_irrefl _ this

theorem hsepX_gap_witness :
    (∀ n : ℕ, (n : ℝ) + 1 ≤ gapR n) ∧
    (∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      gapAge n < T / gapR n →
        2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * gapR n) < gapScale n) ∧
    (∀ r : ℝ, 0 < r → ¬ ∀ M : ℝ, ∀ᶠ n in atTop,
      gapAge n < r ^ 2 → M * gapR n < gapScale n) := by
  refine ⟨fun n => ?_, gap_tR_window, gap_not_fixed_window⟩
  unfold gapR
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem scale_ratio {δ ρe ρT r R : ℝ} (hδ : 0 < δ) (hρe : 0 < ρe) (hr : 0 < r)
    (hnom : r < δ ^ 2 * ρe) (hpc : δ * ρe ≤ ρT) (hceil : R ≤ (ρT ^ 2)⁻¹) :
    R < δ ^ 2 * (r ^ 2)⁻¹ := by
  have hdp : 0 < δ * ρe := mul_pos hδ hρe
  have h1 : (ρT ^ 2)⁻¹ ≤ ((δ * ρe) ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos hdp 2) (pow_le_pow_left₀ hdp.le hpc 2)
  have h2 : ((δ ^ 2 * ρe) ^ 2)⁻¹ < (r ^ 2)⁻¹ :=
    inv_strictAnti₀ (pow_pos hr 2) (pow_lt_pow_left₀ hnom hr.le two_ne_zero)
  have h3 : ((δ * ρe) ^ 2)⁻¹ = δ ^ 2 * ((δ ^ 2 * ρe) ^ 2)⁻¹ := by
    field_simp
  have h4 : δ ^ 2 * ((δ ^ 2 * ρe) ^ 2)⁻¹ < δ ^ 2 * (r ^ 2)⁻¹ :=
    mul_lt_mul_of_pos_left h2 (pow_pos hδ 2)
  linarith

theorem hsepX_of_ratio (R scale δ : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hδ : Tendsto δ atTop (𝓝 0)) (hrat : ∀ n, R n < δ n ^ 2 * scale n) :
    ∀ M : ℝ, ∀ᶠ n in atTop, M * R n < scale n := by
  intro M
  have hM : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hδ2 : Tendsto (fun n => δ n ^ 2) atTop (𝓝 0) := by
    simpa using hδ.pow 2
  filter_upwards [hδ2.eventually (gt_mem_nhds (one_div_pos.mpr hM))] with n hn
  have hRn := hR n
  have hrn := hrat n
  have hs : 0 < scale n := by
    by_contra hc
    replace hc := not_lt.mp hc
    nlinarith [sq_nonneg (δ n)]
  have hk : max M 1 * δ n ^ 2 < 1 := by
    rw [lt_div_iff₀ hM] at hn
    linarith
  calc M * R n ≤ max M 1 * R n := mul_le_mul_of_nonneg_right (le_max_left _ _) hRn.le
    _ < max M 1 * (δ n ^ 2 * scale n) := mul_lt_mul_of_pos_left hrn hM
    _ = (max M 1 * δ n ^ 2) * scale n := by ring
    _ < 1 * scale n := mul_lt_mul_of_pos_right hk hs
    _ = scale n := one_mul _

theorem window_half {c Tn σ e r : ℝ} (hc : 0 < c) (h2 : 2 * c < c * Tn)
    (hσ : Tn - 1 / 2 ≤ σ) (he : c * (σ - r ^ 2) ≤ e) (hr : r ^ 2 ≤ 1 / 2) :
    c * Tn ≤ 2 * e := by
  nlinarith

theorem compat_window (q : CutoffParameters) (hpc : SurgeryParamCompat q 2)
    {e Tno : ℝ} (he0 : 0 ≤ e) (heT : e ≤ Tno) (hT2 : Tno ≤ 2 * e) :
    q.delta e * q.neckRadius e ≤ q.neckRadius Tno :=
  hpc.2 e Tno he0 heT hT2

theorem gate_mono {ι : Type*} (τ : ι → ℝ) (P : ι → Prop) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ i, a ≤ τ i → P i) : ∀ i, b ≤ τ i → P i :=
  fun i hi => h i (hab.trans hi)

theorem slabSet_mono {x y a b : ℝ} (hab : a ≤ b) : Ico x y ∩ Ici b ⊆ Ico x y ∩ Ici a :=
  fun _ ht => ⟨ht.1, le_trans hab ht.2⟩

theorem phiAlmost_mono {K : RetainedCoreHistory.{u}} (j : Fin K.eventCount) {Phi : ℝ → ℝ}
    {W W' : Set ℝ}
    (hW : W' ⊆ W)
    (h : Perelman.PhiAlmostNonnegative (K.toHistory.event j).incoming.flow W Phi) :
    Perelman.PhiAlmostNonnegative (K.toHistory.event j).incoming.flow W' Phi :=
  fun t ht x => h t (hW ht) x

namespace ObservedHistory

theorem exists_derivativeResidualThreshold_of_surgeryParamCompat {P : OrientedThreeStage.{u}} {g : P.Metric}
    {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants} {Cdist : ℝ≥0} {εR : ℝ}
    {T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εR}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t)
    (hbad : ¬ SurgeryParamCompat (LongTime.chainDiagonal T.toChain) 2)
    (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ) (a₀ : ℝ) :
    ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = LongTime.firstClosedTermCeiling.{u} LongTime.extendedFirstCeilingTerm.{u} Γ →
      C2 = LongTime.secondClosedTermCeiling.{u} LongTime.extendedSecondCeilingTerm.{u} Γ →
      Ctime = LongTime.extendedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      SurgeryParamCompat q 2 →
      localGapDerivativeResidual F q ε C1 C2 Ctime Ctime₀ T₀ (fun _ => (0 : ℝ)) Cb Rn ζ δ₀ m₀ a₀ :=
  ⟨fun _ => 0, fun _ _ _ _ _ _ hpc => absurd
    (paramCompat_of_eqOn hpc fun t ht => ⟨(hq t ht).1.symm, (hq t ht).2.symm⟩) hbad⟩

theorem exists_eightRadiusResidualThreshold_of_surgeryParamCompat {P : OrientedThreeStage.{u}} {g : P.Metric}
    {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants} {Cdist : ℝ≥0} {εR : ℝ}
    {T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εR}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t)
    (hbad : ¬ SurgeryParamCompat (LongTime.chainDiagonal T.toChain) 2)
    (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ) (a₀ : ℝ) :
    ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = LongTime.firstClosedTermCeiling.{u} LongTime.extendedFirstCeilingTerm.{u} Γ →
      C2 = LongTime.secondClosedTermCeiling.{u} LongTime.extendedSecondCeilingTerm.{u} Γ →
      Ctime = LongTime.extendedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      SurgeryParamCompat q 2 →
      localGapDepthExtensionResidualAtEightRadiusWithSpatialWitnessCeiling F q ε C1 C2 Ctime Ctime₀ T₀ (fun _ => (0 : ℝ)) Cb Rn ζ δ₀ m₀ a₀ :=
  ⟨fun _ => 0, fun _ _ _ _ _ _ hpc => absurd
    (paramCompat_of_eqOn hpc fun t ht => ⟨(hq t ht).1.symm, (hq t ht).2.symm⟩) hbad⟩

theorem not_exists_derivativeResidualThreshold_of_not_surgeryParamCompat {P : OrientedThreeStage.{u}} {g : P.Metric}
    {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants} {Cdist : ℝ≥0} {εR : ℝ}
    {T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εR}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t)
    (hbad : ¬ SurgeryParamCompat (LongTime.chainDiagonal T.toChain) 2)
    (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ) (a₀ : ℝ) :
    ¬ ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = LongTime.firstClosedTermCeiling.{u} LongTime.extendedFirstCeilingTerm.{u} Γ →
      C2 = LongTime.secondClosedTermCeiling.{u} LongTime.extendedSecondCeilingTerm.{u} Γ →
      Ctime = LongTime.extendedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      localGapDerivativeResidual F q ε C1 C2 Ctime Ctime₀ T₀ (fun _ => (0 : ℝ)) Cb Rn ζ δ₀ m₀ a₀ := by
  rintro ⟨Θ, hΘ⟩
  have hpc := (hΘ (T₀ := Θ) rfl rfl rfl rfl rfl (fun _ => le_rfl)).1
  exact hbad (paramCompat_of_eqOn hpc fun t ht => ⟨(hq t ht).1.symm, (hq t ht).2.symm⟩)

end ObservedHistory

theorem hTRs_accBound_pos (P : OrientedThreeStage.{u}) (Γ Γf : ClosedBirthConstants) :
    0 < min (min (εSel.{u} Γ Γf) (Classical.choose neckScaleLowerBound_and_tracedRegion_of_driver.{u}))
      (min DifferentialGeometry.RicciFlow.LongTime.εProf.{u} (DifferentialGeometry.RicciFlow.LongTime.epsilon0 Γf.epsilon
        (DifferentialGeometry.RicciFlow.LongTime.chainC1 Γf) (DifferentialGeometry.RicciFlow.LongTime.chainC2 Γf) P)) :=
  lt_min (lt_min (εSel_pos.{u} Γ Γf)
      (Classical.choose_spec neckScaleLowerBound_and_tracedRegion_of_driver.{u}).1)
    (lt_min DifferentialGeometry.RicciFlow.LongTime.εProf_pos.{u} (DifferentialGeometry.RicciFlow.LongTime.epsilon0_pos.{u} _ _ _ _))

theorem exists_acc (P : OrientedThreeStage.{u}) (Γ Γf : ClosedBirthConstants) :
    ∃ a : ℝ, 0 < a ∧
      a ≤ min (min (εSel.{u} Γ Γf)
          (Classical.choose neckScaleLowerBound_and_tracedRegion_of_driver.{u}))
        (min DifferentialGeometry.RicciFlow.LongTime.εProf.{u} (DifferentialGeometry.RicciFlow.LongTime.epsilon0 Γf.epsilon
          (DifferentialGeometry.RicciFlow.LongTime.chainC1 Γf) (DifferentialGeometry.RicciFlow.LongTime.chainC2 Γf) P)) ∧
      a ≤ εSel.{u} Γ Γf :=
  ⟨_, hTRs_accBound_pos P Γ Γf, le_rfl, (min_le_left _ _).trans (min_le_left _ _)⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
