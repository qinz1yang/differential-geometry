module

public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelChartFamily
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspRequest
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFamilyCentreClosure
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollarCompletionCore
public import DifferentialGeometry.Geometry.Collapse.BoundaryParameterThresholds
public import DifferentialGeometry.Geometry.Collapse.BoundaryRequestParameters
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPhysical

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Collapse

structure BoundaryRegisterOver {Θ : BoundaryParameterThresholds}
    (E : BoundaryEarlyOver Θ) (V : ℝ) where
  δlocal : ℝ
  δlocal_pos : 0 < δlocal
  δlocal_lt : δlocal < E.δ'
  Lmax : ℝ
  Lmax_pos : 0 < Lmax
  Lmax_gt : 400 * V < Lmax
  βd : ℝ
  βd_pos : 0 < βd
  βd_lt : βd < E.β 1
  εN : ℝ
  εN_pos : 0 < εN
  Hd : ℝ
  one_le_Hd : 1 ≤ Hd
  rd : ℝ
  rd_pos : 0 < rd
  rd_phys : rd < boundaryPhysicalBound (10 ^ 6 * E.Δ) E.c₃ Hd E.ϑ
  rd_prod : rd < βd ^ 3 / (2000 * (1 + Hd))
  rd_le_cusp : rd ≤ cuspPhysicalScale βd (10 ^ 6 * E.Δ) Hd E.ϑmin E.c₃

structure BoundaryLateRequests where
  Lmax : ℝ → ℝ → ℝ
  βd : ℝ → ℝ → ℝ → ℝ
  εN : ℝ → ℝ → ℝ → ℝ
  H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  rd : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  βd_pos : ∀ V δ L, 0 < βd V δ L
  εN_pos : ∀ V δ L, 0 < εN V δ L
  rd_pos : ∀ V δ L b e H, 0 < rd V δ L b e H

protected def BoundaryLateRequests.trivial : BoundaryLateRequests where
  Lmax _ _ := 0
  βd _ _ _ := 1
  εN _ _ _ := 1
  H _ _ _ _ _ := 0
  rd _ _ _ _ _ _ := 1
  βd_pos _ _ _ := one_pos
  εN_pos _ _ _ := one_pos
  rd_pos _ _ _ _ _ _ := one_pos

section Values

variable (Rq : BoundaryLateRequests) {Θ : BoundaryParameterThresholds}
  (E : BoundaryEarlyOver Θ) (V δ : ℝ)

def bdryLmax : ℝ := max (max 1 (400 * V + 1)) (Rq.Lmax V δ)

def bdryβd : ℝ := min (Rq.βd V δ (bdryLmax Rq V δ)) (E.β 1 / 2)

def bdryεN : ℝ := Rq.εN V δ (bdryLmax Rq V δ)

def bdryHd : ℝ :=
  max 1 (Rq.H V δ (bdryLmax Rq V δ) (bdryβd Rq E V δ) (bdryεN Rq V δ))

def bdryRd : ℝ :=
  min (Rq.rd V δ (bdryLmax Rq V δ) (bdryβd Rq E V δ) (bdryεN Rq V δ)
      (bdryHd Rq E V δ))
    (cuspPhysicalScale (bdryβd Rq E V δ) (10 ^ 6 * E.Δ) (bdryHd Rq E V δ)
      E.ϑmin E.c₃)

theorem one_le_bdryLmax : 1 ≤ bdryLmax Rq V δ :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem bdryLmax_gt : 400 * V < bdryLmax Rq V δ :=
  (lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_left _ _))

theorem bdryLmax_ge : Rq.Lmax V δ ≤ bdryLmax Rq V δ :=
  le_max_right _ _

theorem bdryβd_pos : 0 < bdryβd Rq E V δ :=
  lt_min (Rq.βd_pos _ _ _) (half_pos E.β₁_pos)

theorem bdryβd_lt : bdryβd Rq E V δ < E.β 1 :=
  (min_le_right _ _).trans_lt (half_lt_self E.β₁_pos)

theorem one_le_bdryHd : 1 ≤ bdryHd Rq E V δ :=
  le_max_left _ _

theorem bdryRd_pos : 0 < bdryRd Rq E V δ := by
  have hL : 0 < 10 ^ 6 * E.Δ := by
    have := E.Δ_pos
    positivity
  exact lt_min (Rq.rd_pos _ _ _ _ _ _) (cuspPhysicalScale_pos (bdryβd_pos Rq E V δ) hL
    (one_pos.trans_le (one_le_bdryHd Rq E V δ)) E.ϑmin_pos E.c₃_nonneg)

theorem bdryRd_bounds :
    bdryRd Rq E V δ < boundaryPhysicalBound (10 ^ 6 * E.Δ) E.c₃ (bdryHd Rq E V δ) E.ϑ ∧
      bdryRd Rq E V δ <
        bdryβd Rq E V δ ^ 3 / (2000 * (1 + bdryHd Rq E V δ)) := by
  have hL : 0 < 10 ^ 6 * E.Δ := by
    have := E.Δ_pos
    positivity
  have hs := cuspPhysicalScale_pos (bdryβd_pos Rq E V δ) hL
    (one_pos.trans_le (one_le_bdryHd Rq E V δ)) E.ϑmin_pos E.c₃_nonneg
  have hle : bdryRd Rq E V δ ≤ cuspPhysicalScale (bdryβd Rq E V δ)
      (10 ^ 6 * E.Δ) (bdryHd Rq E V δ) E.ϑmin E.c₃ := min_le_right _ _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := two_mul_cuspPhysicalScale_le (bdryβd Rq E V δ)
    (10 ^ 6 * E.Δ) (bdryHd Rq E V δ) E.ϑmin E.c₃
  set c := cuspPhysicalScale (bdryβd Rq E V δ) (10 ^ 6 * E.Δ)
    (bdryHd Rq E V δ) E.ϑmin E.c₃
  have e4 : (1 : ℝ) / 10 ^ 4 = 1 / 10000 := by norm_num
  have e6 : (1 : ℝ) / 10 ^ 6 = 1 / 1000000 := by norm_num
  refine ⟨?_, by linarith⟩
  unfold boundaryPhysicalBound
  rw [e4, e6]
  exact lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
    (lt_min (by unfold BoundaryEarlyOver.ϑmin at h4; linarith) (by linarith))))

end Values

def BoundaryRegisterOver.ofRequests {Θ : BoundaryParameterThresholds}
    (E : BoundaryEarlyOver Θ) (V δ : ℝ) (hδ : 0 < δ) (hδ' : δ < E.δ')
    (Rq : BoundaryLateRequests) : BoundaryRegisterOver E V where
  δlocal := δ
  δlocal_pos := hδ
  δlocal_lt := hδ'
  Lmax := bdryLmax Rq V δ
  Lmax_pos := one_pos.trans_le (one_le_bdryLmax Rq V δ)
  Lmax_gt := bdryLmax_gt Rq V δ
  βd := bdryβd Rq E V δ
  βd_pos := bdryβd_pos Rq E V δ
  βd_lt := bdryβd_lt Rq E V δ
  εN := bdryεN Rq V δ
  εN_pos := Rq.εN_pos _ _ _
  Hd := bdryHd Rq E V δ
  one_le_Hd := one_le_bdryHd Rq E V δ
  rd := bdryRd Rq E V δ
  rd_pos := bdryRd_pos Rq E V δ
  rd_phys := (bdryRd_bounds Rq E V δ).1
  rd_prod := (bdryRd_bounds Rq E V δ).2
  rd_le_cusp := min_le_right _ _

theorem exists_boundaryRegisterOver {Θ : BoundaryParameterThresholds}
    (E : BoundaryEarlyOver Θ) (V δ : ℝ) (hδ : 0 < δ) (hδ' : δ < E.δ')
    (Rq : BoundaryLateRequests) :
    ∃ R : BoundaryRegisterOver E V, R.δlocal = δ ∧ Rq.Lmax V δ ≤ R.Lmax ∧
      R.βd ≤ Rq.βd V δ R.Lmax ∧ R.εN = Rq.εN V δ R.Lmax ∧
      Rq.H V δ R.Lmax R.βd R.εN ≤ R.Hd ∧ R.rd ≤ Rq.rd V δ R.Lmax R.βd R.εN R.Hd :=
  ⟨BoundaryRegisterOver.ofRequests E V δ hδ hδ' Rq, rfl, bdryLmax_ge Rq V δ,
    min_le_left _ _, rfl, le_max_right _ _, min_le_left _ _⟩

end DifferentialGeometry.Geometry.Collapse

section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Collapse

attribute [local instance] BoundaryStandingSequence.conn

def BoundaryMemberOutput {Θ : BoundaryParameterThresholds} {K : ℕ} {A : ℝ → ℝ}
    {E : BoundaryEarlyOver Θ} {V : ℝ} (S : BoundaryStandingSequence K A Θ.δStar)
    (n : ℕ) (R : BoundaryRegisterOver E V) : Prop :=
  BoundaryCollarCompletionWithOrientation (S.W n) (S.g n) K A (boundaryCounterexampleRatio S.δ₀ (n + 1))
      (S.B n) ((n + 1 : ℕ) : ℝ) E.Λ E.w E.β E.Δ E.σs E.σc E.μ E.b E.s E.b' E.s' E.ε E.γc E.βc
      R.Lmax E.τ E.γ R.δlocal E.εr E.e E.T V E.vs E.ζ E.Λz R.βd R.εN ∧
    1000 * boundaryCounterexampleRatio S.δ₀ (n + 1) ^ 2 <
      E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) * min (1 / 2) (R.rd / 4) ^ 2

theorem BoundaryMemberOutput.premise_cusp {Θ : BoundaryParameterThresholds}
    {K : ℕ} {A : ℝ → ℝ} {E : BoundaryEarlyOver Θ} {V : ℝ}
    {S : BoundaryStandingSequence K A Θ.δStar} {n : ℕ} {R : BoundaryRegisterOver E V}
    (h : BoundaryMemberOutput S n R) :
    1000 * boundaryCounterexampleRatio S.δ₀ (n + 1) ^ 2 < E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) *
      min (1 / 2) (cuspPhysicalScale R.βd (10 ^ 6 * E.Δ) R.Hd E.ϑmin E.c₃ / 4) ^ 2 := by
  have hw' : 0 ≤ E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) := by
    have := E.w_pos
    have := E.Λ_pos
    positivity
  exact bdry_premise_mono hw' R.rd_pos.le R.rd_le_cusp h.2

end DifferentialGeometry.Geometry.Collapse

end
