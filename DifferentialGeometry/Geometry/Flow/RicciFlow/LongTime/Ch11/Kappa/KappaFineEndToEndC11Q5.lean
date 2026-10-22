import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Kappa.KappaEndToEndC11Q2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Kappa.KappaFineScaleC11Q5

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def blockIndex_C11Q5 (t : ℝ) : ℤ := Int.clog 2 t

def blockTime_C11Q5 (k : ℤ) : ℝ := (2 : ℝ) ^ k

theorem blockTime_pos_C11Q5 (k : ℤ) : 0 < blockTime_C11Q5 k := zpow_pos (by norm_num) k

theorem le_blockTime_C11Q5 (t : ℝ) : t ≤ blockTime_C11Q5 (blockIndex_C11Q5 t) := by
  have h := Int.self_le_zpow_clog (R := ℝ) (b := 2) (by norm_num) t
  unfold blockTime_C11Q5 blockIndex_C11Q5
  exact_mod_cast h

theorem blockTime_lt_C11Q5 {t : ℝ} (ht : 0 < t) : blockTime_C11Q5 (blockIndex_C11Q5 t) < 2 * t := by
  have h := Int.zpow_pred_clog_lt_self (R := ℝ) (b := 2) (by norm_num) ht
  simp only [Nat.cast_ofNat] at h
  unfold blockTime_C11Q5 blockIndex_C11Q5
  rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
  linarith

theorem blockIndex_le_C11Q5 {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    blockIndex_C11Q5 s ≤ blockIndex_C11Q5 t :=
  Int.clog_mono_right hs hst

theorem blockIndex_le_succ_C11Q5 {s t : ℝ} (ht : 0 < t) (hts : t ≤ 2 * s) :
    blockIndex_C11Q5 t ≤ blockIndex_C11Q5 s + 1 := by
  refine (Int.le_zpow_iff_clog_le (R := ℝ) (b := 2) (by norm_num) ht).mp ?_
  have h := le_blockTime_C11Q5 s
  unfold blockTime_C11Q5 at h
  simp only [Nat.cast_ofNat]
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  linarith

def fineCapDeltaBlock_C11Q5 (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) (ΛA : ℝ) (Ctime : ℝ≥0) (k : ℤ) : ℝ :=
  fineCapDelta_C11Q5 P₀ g₀ params.fixed ΛA params.recenterConstant
    (fun _ => Real.sqrt (blockTime_C11Q5 k / 2))
    (fun _ => params.neckRadius (blockTime_C11Q5 k) / 100)
    (fun _ => (params.neckRadius (blockTime_C11Q5 k) ^ 2)⁻¹)
    (fun _ => params.neckRadius (blockTime_C11Q5 k / 4)) Ctime 0

theorem fineCapDeltaBlock_pos_C11Q5 (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) (ΛA : ℝ) (Ctime : ℝ≥0) (k : ℤ) :
    0 < fineCapDeltaBlock_C11Q5 P₀ g₀ params ΛA Ctime k := by
  have hT := blockTime_pos_C11Q5 k
  have hρ := params.neckRadius_pos (blockTime_C11Q5 k) hT.le
  exact fineCapDelta_pos_C11Q5 P₀ g₀ params.fixed ΛA _ _ _ _ Ctime (Real.sqrt_nonneg _)
    (by positivity) (inv_pos.mpr (pow_pos hρ 2))
    (lt_of_lt_of_le (by norm_num) params.recenterConstant_ge_four)
    (params.neckRadius_pos _ (by positivity))

def KappaFineScale_C11Q5 (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) (α : ℝ → ℝ → ℝ) (Λ : ℝ → ℝ) (Ctime : ℝ≥0) : Prop :=
  ∀ A, 0 < A → ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (t / 2) t,
    α A s ≤ fineCapDeltaBlock_C11Q5 P₀ g₀ params (Λ A) Ctime (blockIndex_C11Q5 t)

def fineCapEnvelope_C11Q5 (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) (Λ : ℝ → ℝ) (Ctime : ℝ≥0) (A s : ℝ) : ℝ :=
  min (fineCapDeltaBlock_C11Q5 P₀ g₀ params (Λ A) Ctime (blockIndex_C11Q5 s))
    (fineCapDeltaBlock_C11Q5 P₀ g₀ params (Λ A) Ctime (blockIndex_C11Q5 s + 1))

theorem fineCapEnvelope_pos_C11Q5 (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) (Λ : ℝ → ℝ) (Ctime : ℝ≥0) (A s : ℝ) :
    0 < fineCapEnvelope_C11Q5 P₀ g₀ params Λ Ctime A s :=
  lt_min (fineCapDeltaBlock_pos_C11Q5 P₀ g₀ params _ Ctime _)
    (fineCapDeltaBlock_pos_C11Q5 P₀ g₀ params _ Ctime _)

theorem kappaFineScale_of_envelope_C11Q5 (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) {α : ℝ → ℝ → ℝ} (Λ : ℝ → ℝ) (Ctime : ℝ≥0)
    (hα : ∀ A, 0 < A → ∀ s, 0 < s → α A s ≤ fineCapEnvelope_C11Q5 P₀ g₀ params Λ Ctime A s) :
    KappaFineScale_C11Q5 P₀ g₀ params α Λ Ctime := by
  intro A hA t ht s hs
  have hs0 : 0 < s := lt_of_lt_of_le (half_pos ht) hs.1
  have h1 := blockIndex_le_C11Q5 hs0 hs.2
  have h2 := blockIndex_le_succ_C11Q5 ht (by linarith [hs.1] : t ≤ 2 * s)
  refine (hα A hA s hs0).trans ?_
  rcases (show blockIndex_C11Q5 t = blockIndex_C11Q5 s ∨
      blockIndex_C11Q5 t = blockIndex_C11Q5 s + 1 by omega) with h | h
  · rw [h]
    exact min_le_left _ _
  · rw [h]
    exact min_le_right _ _

theorem surgeryActionBarrier_of_native_fineCap_C11Q5 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {Λ : ℝ → ℝ}
    (N : Pre841NativeData_C11K (fun n => (F.tower.history n).toHistory))
    (hact : ∀ n i b, ActualCanonicalInsertion_C11Q5 ((N.records n i).static b))
    (hδ : ∀ s, 0 ≤ s → N.params.delta s ≤ δ s) (hΛ : ∀ A, 0 < A → 0 < Λ A)
    (hfine : KappaFineScale_C11Q5 P g N.params α Λ N.Ctime) :
    SurgeryActionBarrier_C11Q F δ α N.params.neckRadius Λ := by
  have hanti := N.radius_antitone
  refine surgeryActionBarrier_of_fineCap_C11Q5 N.params N.records hact hδ hΛ
    (fun t => Real.sqrt (blockTime_C11Q5 (blockIndex_C11Q5 t) / 2))
    (fun t => N.params.neckRadius (blockTime_C11Q5 (blockIndex_C11Q5 t)) / 100)
    (fun t => (N.params.neckRadius (blockTime_C11Q5 (blockIndex_C11Q5 t)) ^ 2)⁻¹)
    (fun t => N.params.neckRadius (blockTime_C11Q5 (blockIndex_C11Q5 t) / 4))
    ?_ ?_ ?_ ?_ ?_ N.Ctime ?_ hfine
  · intro t _
    exact Real.sqrt_le_sqrt (by linarith [le_blockTime_C11Q5 t])
  · intro t ht
    have hT := blockTime_pos_C11Q5 (blockIndex_C11Q5 t)
    refine ⟨by have := N.params.neckRadius_pos _ hT.le; positivity, ?_⟩
    have hmono := hanti (show t ∈ Ici (0 : ℝ) from ht.le)
      (show blockTime_C11Q5 (blockIndex_C11Q5 t) ∈ Ici (0 : ℝ) from hT.le) (le_blockTime_C11Q5 t)
    linarith
  · intro t _
    have hT := blockTime_pos_C11Q5 (blockIndex_C11Q5 t)
    exact inv_pos.mpr (pow_pos (N.params.neckRadius_pos _ hT.le) 2)
  · intro t _
    have hT := blockTime_pos_C11Q5 (blockIndex_C11Q5 t)
    exact N.params.neckRadius_pos _ (by positivity)
  · intro t s ht hs1 _
    have hT := blockTime_pos_C11Q5 (blockIndex_C11Q5 t)
    have hlt := blockTime_lt_C11Q5 ht
    exact hanti (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  · intro n t j y _ s hs hst hq
    refine stageScalarDeriv_of_native_C11Q2 N n j y s hs (lt_of_le_of_lt ?_ hq)
    have hs0 : 0 ≤ s := ((F.tower.history n).toHistory.time_nonneg j).trans hs.1.le
    have hT := blockTime_pos_C11Q5 (blockIndex_C11Q5 (t : ℝ))
    have hρs := N.params.neckRadius_pos s hs0
    have hρT := N.params.neckRadius_pos _ hT.le
    have hle : N.params.neckRadius (blockTime_C11Q5 (blockIndex_C11Q5 (t : ℝ))) ≤
        N.params.neckRadius s :=
      hanti (show s ∈ Ici (0 : ℝ) from hs0)
        (show blockTime_C11Q5 (blockIndex_C11Q5 (t : ℝ)) ∈ Ici (0 : ℝ) from hT.le)
        (hst.le.trans (le_blockTime_C11Q5 t))
    exact inv_anti₀ (pow_pos hρT 2) (pow_le_pow_left₀ hρT.le hle 2)

theorem localKappaWideSupply_of_native_fineCap_C11Q5 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {C D κ : ℝ → ℝ}
    (N : Pre841NativeData_C11K (fun n => (F.tower.history n).toHistory))
    (hW : WeightedMinBound_C11Q2 F δ α N.params.neckRadius C)
    (hB : SeedRegularBlock_C11Q2 F δ α N.params.neckRadius (weightedMinLengthConst_C11Q2 C) D κ)
    (hκ : ∀ A, 0 < A → 0 < κ A)
    (hδ : ∀ s, 0 ≤ s → N.params.delta s ≤ δ s)
    (hact : ∀ n i b, ActualCanonicalInsertion_C11Q5 ((N.records n i).static b))
    (hfine : KappaFineScale_C11Q5 P g N.params α (weightedMinLevel_C11Q2 C) N.Ctime) :
    LocalKappaWideSupply_C11Q F δ α N.params.neckRadius :=
  localKappa_of_weightedMinBound_block_C11Q2 hW
    (surgeryActionBarrier_of_native_fineCap_C11Q5 N hact hδ
      (fun A _ => weightedMinLevel_pos_C11Q2 C A) hfine)
    (fun _ _ => le_rfl) hB hκ

theorem nonempty_pre841Data_of_native_fineCap_C11Q5 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {C D κ : ℝ → ℝ}
    (N : Pre841NativeData_C11K (fun n => (F.tower.history n).toHistory))
    (hW : WeightedMinBound_C11Q2 F δ α N.params.neckRadius C)
    (hB : SeedRegularBlock_C11Q2 F δ α N.params.neckRadius (weightedMinLengthConst_C11Q2 C) D κ)
    (hκ : ∀ A, 0 < A → 0 < κ A)
    (hδ : ∀ s, 0 ≤ s → N.params.delta s ≤ δ s)
    (hact : ∀ n i b, ActualCanonicalInsertion_C11Q5 ((N.records n i).static b))
    (hfine : KappaFineScale_C11Q5 P g N.params α (weightedMinLevel_C11Q2 C) N.Ctime)
    (hacc : LargerBallAccuracySupply_C11S δ α) {A κ' : ℝ} (hA : 0 < A) (hκ' : 0 < κ')
    (hsmallScale : ∃ T : ℝ, 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) →
        2 * r ^ 2 < (t : ℝ) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
          (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono haT) p,
        ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
          (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
          (A * r),
        ∀ ρ' : ℝ, 0 < ρ' → ρ' < N.params.neckRadius v / 100 → ρ' < r / 100 →
          H.isParabolicallyRmControlledBall v x ρ' →
          ENNReal.ofReal (κ' * ρ' ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage v) v) x ρ')
    (ind : ℕ → ℕ)
    (t : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (p : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (t n)).Carrier) (r : ℕ → ℝ)
    (hlate : Tendsto (fun n => (t n : ℝ)) atTop atTop)
    (htime : ∀ n, 2 * r n ^ 2 < (t n : ℝ))
    (hsmall : ∀ n, hasSmallParabolicCurvature (F.tower.history (ind n)).toHistory (t n) (p n)
      (r n))
    (hvol : ∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤
      ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
        ((F.tower.history (ind n)).toHistory.activeStage (t n)) (t n)) (p n) (r n))
    (aSeed : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (haT : ∀ n, aSeed n ≤ t n) (hclock : ∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2)
    (seedTrace : ∀ n, BackwardPointTrace (F.tower.history (ind n)).toHistory
      ((F.tower.history (ind n)).toHistory.activeStage (aSeed n))
      ((F.tower.history (ind n)).toHistory.activeStage (t n))
      ((F.tower.history (ind n)).toHistory.activeStage_mono (haT n)) (p n))
    (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (hst : ∀ n, s n ≤ t n)
    (y : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier) (R : ℕ → ℝ)
    (hR : ∀ n, 0 < R n)
    (hradii : Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (t n : ℝ) - r n ^ 2 / 2 ≤ (s n : ℝ) - T / R n)
    (hdist : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
          ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (w : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon) (hws : w ≤ s n),
        (s n : ℝ) - T / R n ≤ w →
      ∀ tr : BackwardPointTrace (F.tower.history (ind n)).toHistory
        ((F.tower.history (ind n)).toHistory.activeStage w)
        ((F.tower.history (ind n)).toHistory.activeStage (s n))
        ((F.tower.history (ind n)).toHistory.activeStage_mono hws) x,
      ∀ haw : aSeed n ≤ w,
        riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage w) w)
          ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage w)
            ((F.tower.history (ind n)).toHistory.activeStage_mono haw)
            ((F.tower.history (ind n)).toHistory.activeStage_mono (hws.trans (hst n))))
          (tr.point ((F.tower.history (ind n)).toHistory.activeStage w) le_rfl
            ((F.tower.history (ind n)).toHistory.activeStage_mono hws)) <
          ENNReal.ofReal (A * r n)) :
    Nonempty (Pre841Data_C11K (fun n => (F.tower.history (ind n)).toHistory) s y R hR) := by
  have hloc : LocalKappaSupply_P6B F δ α N.params.neckRadius :=
    (localKappaWideSupply_of_native_fineCap_C11Q5 N hW hB hκ hδ hact hfine).toP6B
  obtain ⟨κ₁, hκ₁, hW₁⟩ :=
    localKappaWindow_of_late_P6B (localKappaLateSupply_of_envelope_P6B hacc hloc) A hA
  have hW0 := localKappaWindow_zero_of_window_and_small_C11V hW₁ hsmallScale
  exact ⟨pre841Data_of_window_C11K (lt_min hκ₁ hκ') hW0 ind (N.comp ind) t p r hlate htime hsmall
    hvol aSeed haT hclock seedTrace s hst y R hR hradii hwin hdist⟩

end DifferentialGeometry.RicciFlow.LongTime
