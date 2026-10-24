import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PreparedProfile
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Positive.Field

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem preparedSpatialHorizon_mono : Monotone preparedSpatialHorizon :=
  monotone_nat_of_le_succ fun n => (preparedSpatialHorizon_lt_succ_C12H n).le

theorem le_preparedSpatialHorizon_ceil (t : ℝ) :
    t ≤ preparedSpatialHorizon (Nat.ceil t + 1) := by
  by_cases ht : 0 < t
  · by_cases ht1 : t ≤ 1
    · have hnc : Nat.ceil t = 1 := by
        have hle : Nat.ceil t ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast ht1)
        have hpos : 0 < Nat.ceil t := Nat.ceil_pos.mpr ht
        omega
      rw [hnc]
      change t ≤ (3 : ℝ) ^ 1
      norm_num
      linarith
    · let a : {x : ℝ // 0 < x} := ⟨3, by norm_num⟩
      let g : {x : ℝ // 0 < x} := ⟨t, ht⟩
      have : MulArchimedean {x : ℝ // 0 < x} :=
        ⟨fun x y hy => by
          obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x : ℝ) (show (1 : ℝ) < (y : ℝ) from hy)
          exact ⟨n, Subtype.coe_le_coe.mp (by
            change (x : ℝ) ≤ (y : ℝ) ^ n
            exact hn.le)⟩⟩
      have ha : (1 : {x : ℝ // 0 < x}) < a := by
        change (1 : ℝ) < 3
        norm_num
      obtain ⟨k, ⟨hk, hklt⟩, -⟩ :=
        existsUnique_zpow_near_of_one_lt (a := a) ha g
      have hkR : (3 : ℝ) ^ k ≤ t := by
        have hk' := Subtype.coe_le_coe.mpr hk
        simpa only [a, g, Positive.coe_zpow] using hk'
      have hkltR : t < (3 : ℝ) ^ (k + 1) := by
        have hklt' := Subtype.coe_lt_coe.mpr hklt
        simpa only [a, g, Positive.coe_zpow] using hklt'
      have hk0 : 0 ≤ k := by
        by_contra hneg
        have hk1 : k + 1 ≤ 0 := by omega
        have hle : (3 : ℝ) ^ (k + 1) ≤ 1 := by
          calc
            (3 : ℝ) ^ (k + 1) ≤ (3 : ℝ) ^ (0 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) hk1
            _ = 1 := by norm_num
        linarith
      let n : ℕ := k.toNat
      let j : ℕ := n + 1
      have hnk : (n : ℤ) = k := Int.toNat_of_nonneg hk0
      have hnj : (j : ℤ) = (n : ℤ) + 1 := by
        dsimp only [j]
        norm_num
      have hjn : (j : ℤ) = k + 1 := by
        rw [hnj, hnk]
      have hkpow : (3 : ℝ) ^ n = (3 : ℝ) ^ k := by
        rw [← zpow_natCast (3 : ℝ) n, hnk]
      have hjpow : (3 : ℝ) ^ j = (3 : ℝ) ^ (k + 1) := by
        rw [← zpow_natCast (3 : ℝ) j, hjn]
      have hklt' : t ≤ (3 : ℝ) ^ j := by
        rw [hjpow]
        exact hkltR.le
      have hjle : (j : ℝ) ≤ (3 : ℝ) ^ k := by
        have hn3 : ((n + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ n := by
          exact_mod_cast Nat.succ_le_of_lt (n.lt_pow_self (by norm_num : 1 < 3))
        have hn3' : (j : ℝ) ≤ (3 : ℝ) ^ n := by
          simpa only [j] using hn3
        rw [hkpow] at hn3'
        exact hn3'
      have hceil : j ≤ Nat.ceil t := by
        have htge : (j : ℝ) ≤ t := hjle.trans hkR
        exact_mod_cast htge.trans (Nat.le_ceil t)
      have hpow : (3 : ℝ) ^ j ≤ (3 : ℝ) ^ Nat.ceil t :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hceil
      change t ≤ (3 : ℝ) ^ Nat.ceil t
      exact hklt'.trans hpow
  · have ht0 : t ≤ 0 := le_of_not_gt ht
    have hnc : Nat.ceil t = 0 := Nat.ceil_eq_zero.mpr ht0
    rw [hnc]
    change t ≤ (3 : ℝ) ^ 0
    norm_num
    linarith

theorem exists_block {u : ℝ} (hu : 0 < u) :
    ∃ j : ℕ, preparedSpatialHorizon j < u ∧ u ≤ preparedSpatialHorizon (j + 1) := by
  classical
  have hex : ∃ j : ℕ, u ≤ preparedSpatialHorizon (j + 1) :=
    ⟨Nat.ceil u, le_preparedSpatialHorizon_ceil u⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases h0 : Nat.find hex = 0
  · rw [h0]
    change (0 : ℝ) < u
    exact hu
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
    rw [hk]
    exact lt_of_not_ge hmin

theorem chainState_compat (S : PreparedSpatialChain pBase C P g) {M : ℕ} {t : ℝ}
    (ht : t ≤ preparedSpatialHorizon M) (k : ℕ) :
    (S.state (M + k)).parameters.delta t = (S.state M).parameters.delta t ∧
      (S.state (M + k)).parameters.neckRadius t = (S.state M).parameters.neckRadius t := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hle : t ≤ preparedSpatialHorizon (M + k) :=
      ht.trans (preparedSpatialHorizon_mono (Nat.le_add_right M k))
    have hp := (S.successor (M + k)).parameters_past t hle
    exact ⟨hp.1.trans ih.1, hp.2.1.trans ih.2⟩

theorem chainDiagonal_eq_state (S : PreparedSpatialChain pBase C P g) {M : ℕ} {t : ℝ}
    (ht : t ≤ preparedSpatialHorizon M) :
    (chainDiagonal S).delta t = (S.state M).parameters.delta t ∧
      (chainDiagonal S).neckRadius t = (S.state M).parameters.neckRadius t := by
  change (S.state (Nat.ceil t + 1)).parameters.delta t = _ ∧
    (S.state (Nat.ceil t + 1)).parameters.neckRadius t = _
  rcases le_total (Nat.ceil t + 1) M with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hc := chainState_compat S (le_preparedSpatialHorizon_ceil t) k
    exact ⟨hc.1.symm, hc.2.symm⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk]
    exact chainState_compat S ht k

theorem chainDiagonal_block (S : PreparedSpatialChain pBase C P g) (j : ℕ) {u : ℝ}
    (hlo : preparedSpatialHorizon j < u) (hhi : u ≤ preparedSpatialHorizon (j + 1)) :
    (chainDiagonal S).delta u = S.accuracy j ∧
      (chainDiagonal S).neckRadius u ≤ (S.state j).radius ∧
      (S.state (j + 1)).radius ≤ (chainDiagonal S).neckRadius (2 * u) := by
  have hu3 : u ≤ (3 : ℝ) ^ j := hhi
  have h3 : (0 : ℝ) < 3 ^ j := pow_pos (by norm_num) j
  have hu0 : 0 ≤ u := (blockActivation_mem j).1.trans hlo.le
  obtain ⟨hδ, hρ⟩ := chainDiagonal_eq_state S hhi
  have h2u : 2 * u ≤ preparedSpatialHorizon (j + 2) := by
    change 2 * u ≤ (3 : ℝ) ^ (j + 1)
    rw [pow_succ]
    linarith
  obtain ⟨-, hρ2⟩ := chainDiagonal_eq_state S h2u
  refine ⟨hδ.trans ((S.successor j).delta_after u hlo), ?_, ?_⟩
  · rw [hρ]
    by_cases ha : (5 / 6 : ℝ) * 3 ^ j < u
    · rw [(S.successor j).radius_after_activation u ha]
      exact (S.successor j).radius_le
    · rw [(S.successor j).radius_before_activation u (not_lt.mp ha),
        (S.state j).radius_after u hlo.le]
  · rw [hρ2]
    have hact : 2 * u ≤ (5 / 6 : ℝ) * 3 ^ (j + 1) := by
      rw [pow_succ]
      linarith
    rw [(S.successor (j + 1)).radius_before_activation (2 * u) hact]
    have hE : (0 : ℝ) ≤ preparedSpatialHorizon (j + 1) := (blockActivation_mem (j + 1)).1
    have hm : 2 * u ≤ max (2 * u) (preparedSpatialHorizon (j + 1)) := le_max_left _ _
    have hanti := (S.state (j + 1)).radius_antitone (mem_Ici.mpr (by linarith))
      (mem_Ici.mpr (hE.trans (le_max_right _ _))) hm
    rw [(S.state (j + 1)).radius_after _ (le_max_right _ _)] at hanti
    exact hanti

theorem chainDiagonal_haccuracy (S : PreparedSpatialChain pBase C P g)
    (hS : ∀ j : ℕ, S.accuracy j * (S.state j).radius * ((3 : ℝ) ^ j + 1) ≤
      (S.state (j + 1)).radius) :
    ∀ u : ℝ, 0 ≤ u → (chainDiagonal S).delta u ^ 2 * (chainDiagonal S).neckRadius u <
      (chainDiagonal S).neckRadius (2 * u) / (u + 1) := by
  intro u hu
  rcases hu.eq_or_lt with h0 | hpos
  · rw [← h0]
    have hd := (chainDiagonal S).delta_pos 0 le_rfl
    have hd1 := (chainDiagonal S).delta_lt_one 0 le_rfl
    have hρ := (chainDiagonal S).neckRadius_pos 0 le_rfl
    rw [mul_zero, zero_add, div_one]
    have hsq : (chainDiagonal S).delta 0 ^ 2 < 1 := by nlinarith
    nlinarith
  · obtain ⟨j, hlo, hhi⟩ := exists_block hpos
    obtain ⟨hδ, hρu, hρ2⟩ := chainDiagonal_block S j hlo hhi
    have ha := S.accuracy_pos j
    have ha1 := S.accuracy_lt_one j
    have hrj := (S.state j).radius_pos
    have hρpos := (chainDiagonal S).neckRadius_pos u hu
    have hu3 : u ≤ (3 : ℝ) ^ j := hhi
    have h3 : (0 : ℝ) < 3 ^ j := pow_pos (by norm_num) j
    have hX : 0 < (S.state j).radius * ((3 : ℝ) ^ j + 1) := by positivity
    have h2 : S.accuracy j ^ 2 < S.accuracy j := by nlinarith
    rw [hδ, lt_div_iff₀ (by linarith)]
    calc S.accuracy j ^ 2 * (chainDiagonal S).neckRadius u * (u + 1)
        ≤ S.accuracy j ^ 2 * (S.state j).radius * ((3 : ℝ) ^ j + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hρu (sq_nonneg _)) (by linarith)
            (by linarith) (by positivity)
      _ < S.accuracy j * (S.state j).radius * ((3 : ℝ) ^ j + 1) := by
          have := mul_lt_mul_of_pos_right h2 hX
          linarith
      _ ≤ (S.state (j + 1)).radius := hS j
      _ ≤ (chainDiagonal S).neckRadius (2 * u) := hρ2

theorem chain_scale_of_tower {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve)
    (hcap : ∀ j : ℕ, (T.request j).accuracyCap * (T.block j).radius * ((3 : ℝ) ^ j + 1) ≤
      (T.lookahead j).rNext) :
    ∀ j : ℕ, T.toChain.accuracy j * (T.toChain.state j).radius * ((3 : ℝ) ^ j + 1) ≤
      (T.toChain.state (j + 1)).radius := by
  intro j
  have hd := (T.extension j).accuracy_le_cap
  have hr := (T.block j).radius_pos
  have hc : (0 : ℝ) < (3 : ℝ) ^ j + 1 := by positivity
  change T.accuracy j * (T.block j).radius * ((3 : ℝ) ^ j + 1) ≤ (T.block (j + 1)).radius
  rw [(T.extension j).radius_eq]
  calc T.accuracy j * (T.block j).radius * ((3 : ℝ) ^ j + 1)
      ≤ (T.request j).accuracyCap * (T.block j).radius * ((3 : ℝ) ^ j + 1) := by gcongr
    _ ≤ _ := hcap j

def scaledRequest {j : ℕ} (X : BlockState pBase C P g j) (ℓ : BlockLookahead X)
    (req : BlockRequest) : BlockRequest :=
  ⟨req.epsCut, req.Dcut, req.mcut,
    min req.accuracyCap (ℓ.rNext / (X.radius * ((3 : ℝ) ^ j + 1)))⟩

theorem exists_budget_tower_scaled {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ} {Λrec : ℝ}
    (hΛ : 0 < Λrec) (Cderiv : ℝ≥0) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hstep : ∀ j, BlockStep pBase C P g Cdist cMax Dstar εReserve j)
    (X₀ : BlockState pBase C P g 0) (hX₀ : Inv Cdist cMax Dstar εReserve X₀)
    (hhist : X₀.history = RetainedCoreHistory.atZero P g) (hrad : X₀.radius ≤ 1) :
    ∃ T : BlockTower pBase C P g Cdist cMax Dstar εReserve, T.block 0 = X₀ ∧ ∀ j,
      (BudgetCertificate Λrec Cderiv j (T.block j) (T.lookahead j) (T.request j) ∧
        RequestCofinal j (T.request j) ∧ (T.request j).accuracyCap ≤ δ₀) ∧
      (T.request j).accuracyCap * (T.block j).radius * ((3 : ℝ) ^ j + 1) ≤
        (T.lookahead j).rNext := by
  refine tower_of_blockSteps_policy
    (fun j X ℓ req => (BudgetCertificate Λrec Cderiv j X ℓ req ∧
      RequestCofinal j req ∧ req.accuracyCap ≤ δ₀) ∧
      req.accuracyCap * X.radius * ((3 : ℝ) ^ j + 1) ≤ ℓ.rNext)
    (fun j X _ ℓ hℓ => ?_) hstep X₀ hX₀ hhist hrad
  obtain ⟨req, hready, hcert, hcof, hδ⟩ :=
    budgetChoice_certified hΛ Cderiv δ₀ hδ₀ j X hℓ.rNext_pos
  have hr := X.radius_pos
  have hc : (0 : ℝ) < X.radius * ((3 : ℝ) ^ j + 1) := by positivity
  have hs : 0 < ℓ.rNext / (X.radius * ((3 : ℝ) ^ j + 1)) := div_pos hℓ.rNext_pos hc
  refine ⟨scaledRequest X ℓ req, ⟨lt_min hready.cap_pos hs,
    (min_le_left _ _).trans hready.cap_le_level, (min_le_left _ _).trans hready.cap_le_quarter,
    hready.epsCut_pos, hready.Dcut_pos⟩,
    ⟨hcert.mono le_rfl le_rfl le_rfl (min_le_left _ _), hcof, (min_le_left _ _).trans hδ⟩, ?_⟩
  change min req.accuracyCap (ℓ.rNext / (X.radius * ((3 : ℝ) ^ j + 1))) * X.radius *
    ((3 : ℝ) ^ j + 1) ≤ ℓ.rNext
  calc min req.accuracyCap (ℓ.rNext / (X.radius * ((3 : ℝ) ^ j + 1))) * X.radius *
        ((3 : ℝ) ^ j + 1)
      = min req.accuracyCap (ℓ.rNext / (X.radius * ((3 : ℝ) ^ j + 1))) *
          (X.radius * ((3 : ℝ) ^ j + 1)) := by ring
    _ ≤ ℓ.rNext / (X.radius * ((3 : ℝ) ^ j + 1)) * (X.radius * ((3 : ℝ) ^ j + 1)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le
    _ = ℓ.rNext := div_mul_cancel₀ _ hc.ne'

theorem haccuracy_of_scrsPlus {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower pB Γ P g Cdist cMax Dstar εReserve}
    (hcap : ∀ j : ℕ, (T.request j).accuracyCap * (T.block j).radius * ((3 : ℝ) ^ j + 1) ≤
      (T.lookahead j).rNext)
    (h : SameConstructionRetentionSupplyPlus T) :
    ∃ (F₀ : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q₀ : CutoffParameters)
      (_records : CutoffRecords F₀ q₀),
      F₀.tower = T.toChain.tower ∧
      (∀ t : ℝ, 0 ≤ t → q₀.delta t = (chainDiagonal T.toChain).delta t ∧
        q₀.neckRadius t = (chainDiagonal T.toChain).neckRadius t) ∧
      q₀.recenterConstant = pB.recenterConstant ∧ AntitoneOn q₀.neckRadius (Ici 0) ∧
      Tendsto q₀.delta atTop (𝓝 0) ∧
      ∀ u : ℝ, 0 ≤ u → q₀.delta u ^ 2 * q₀.neckRadius u < q₀.neckRadius (2 * u) / (u + 1) := by
  obtain ⟨F₀, q₀, records, hT, hdiag, hΛ, hanti, hlim⟩ := obsLink_of_scrsPlus h
  exact ⟨F₀, q₀, records, hT, hdiag, hΛ, hanti, hlim,
    hacc_of_chainDiagonal T.toChain q₀ hdiag
      (chainDiagonal_haccuracy T.toChain (chain_scale_of_tower T hcap))⟩

theorem exists_tower_q0_haccuracy (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ εS : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εS Γ) ∧
    ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants} (Cdist : ℝ≥0) (εReserve δ₀ : ℝ),
      0 < δ₀ →
      (∀ j, BlockStep pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve j) →
      ∀ X₀ : BlockState pB Γ P g 0,
      Inv Cdist 1 (capWindowRadius + 1) εReserve X₀ →
      X₀.history = RetainedCoreHistory.atZero P g → X₀.radius ≤ 1 →
      pB.modelAccuracy ≤ εS Γ → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∃ T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve,
        (∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j)
          (T.lookahead j) (T.request j) ∧ RequestCofinal j (T.request j)) ∧
        SameConstructionRetentionSupplyPlus T ∧
        ∃ (F₀ : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q₀ : CutoffParameters)
          (_records : CutoffRecords F₀ q₀),
          F₀.tower = T.toChain.tower ∧
          (∀ t : ℝ, 0 ≤ t → q₀.delta t = (chainDiagonal T.toChain).delta t ∧
            q₀.neckRadius t = (chainDiagonal T.toChain).neckRadius t) ∧
          ∀ u : ℝ, 0 ≤ u →
            q₀.delta u ^ 2 * q₀.neckRadius u < q₀.neckRadius (2 * u) / (u + 1) := by
  obtain ⟨εS, hεS, hprod⟩ := sameConstructionRetentionSupplyPlus_of_tower P g
  refine ⟨εS, hεS, ?_⟩
  intro pB Γ Cdist εReserve δ₀ hδ₀ hstep X₀ hX₀ hhist hrad hacc hrB hoB
  have hΛ : 0 < pB.recenterConstant := by linarith [pB.recenterConstant_ge_four]
  obtain ⟨T, -, hT⟩ := exists_budget_tower_scaled hΛ Γ.Ctime δ₀ hδ₀ hstep X₀ hX₀ hhist hrad
  have hQ : ∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j)
      (T.lookahead j) (T.request j) ∧ RequestCofinal j (T.request j) :=
    fun j => ⟨(hT j).1.1, (hT j).1.2.1⟩
  have hS := hprod Cdist εReserve T hQ hacc hrB hoB
  obtain ⟨F₀, q₀, records, hTw, hdiag, -, -, -, hacc'⟩ :=
    haccuracy_of_scrsPlus (fun j => (hT j).2) hS
  exact ⟨T, hQ, hS, F₀, q₀, records, hTw, hdiag, hacc'⟩

end DifferentialGeometry.RicciFlow.LongTime
