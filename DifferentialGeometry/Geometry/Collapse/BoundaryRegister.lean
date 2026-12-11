module

public import DifferentialGeometry.Analysis.ParameterSelection.Acyclic
public import DifferentialGeometry.Geometry.Collapse.StaticRegister

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Geometry.Collapse

def boundaryVolumeCap : ℝ := Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 4

theorem boundaryVolumeCap_pos : 0 < boundaryVolumeCap := by
  unfold boundaryVolumeCap Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume
  positivity

theorem boundaryVolumeCap_lt : boundaryVolumeCap < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume := by
  have : 0 < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume := by
    unfold Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume
    positivity
  unfold boundaryVolumeCap
  linarith

structure ClosedLaterValues where
  circle : ClosedCircleRequests
  excl : ClosedExclusions
  err : ClosedErrors
  scale : ClosedScales
  split : ClosedSplittings
  tail : ℕ

def ClosedLater.values {D : ClosedEarlyData} {T : ClosedThresholds D} {st : ClosedStage D}
    (la : ClosedLater D T st) : ClosedLaterValues :=
  ⟨la.circle, la.excl, la.err, la.scale, la.split, la.tail⟩

structure BoundaryEarlyData extends ClosedEarlyData where
  δStar : ℝ
  δStar_pos : 0 < δStar
  C₀ : ℝ
  C₀_pos : 0 < C₀

structure BoundaryThresholds (D : BoundaryEarlyData) where
  ϑUp : ClosedStage D.toClosedEarlyData → ℝ
  ϑUp_pos : ∀ st, 0 < ϑUp st
  shortUp : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ
  shortUp_pos : ∀ st ϑ, 0 < shortUp st ϑ
  bcgUp : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ
  bcgUp_pos : ∀ st ϑ, 0 < bcgUp st ϑ
  interior : (Fin 3 → ℝ) → ℝ → ℝ → ClosedThresholds D.toClosedEarlyData
  cuspUp : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ → ℝ → ClosedLaterValues → ℝ
  cuspUp_pos : ∀ st ϑ sh bc v, 0 < cuspUp st ϑ sh bc v
  cuspRadii : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ → ℝ → ClosedLaterValues → ℝ → ℝ
  productUp : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ → ℝ → ClosedLaterValues →
    ℝ → ℝ → ℝ
  productUp_pos : ∀ st ϑ sh bc v q H, 0 < productUp st ϑ sh bc v q H
  tailLow : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ → ℝ → ClosedLaterValues →
    ℝ → ℝ → ℝ → ℕ
  fixedConstants : Finset ℝ

def BoundaryThresholds.toClosed {D : BoundaryEarlyData} (T : BoundaryThresholds D)
    (ϑ : Fin 3 → ℝ) (sh bc : ℝ) : ClosedThresholds D.toClosedEarlyData :=
  { T.interior ϑ sh bc with
    wUp := fun st ci ex er Λ => min ((T.interior ϑ sh bc).wUp st ci ex er Λ) boundaryVolumeCap
    wUp_pos := fun st ci ex er Λ =>
      lt_min ((T.interior ϑ sh bc).wUp_pos st ci ex er Λ) boundaryVolumeCap_pos
    H := fun n => (n : ℝ) / 4
    H_tendsto := tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num) }

def boundaryPhysicalBound (L c₃ H : ℝ) (ϑ : Fin 3 → ℝ) : ℝ :=
  min (1 / (1000 * L)) (min (1 / 10 ^ 4) (min (1 / (100 * H))
    (min ((min (ϑ 0) (min (ϑ 1) (ϑ 2))) ^ 2 / (4 * 10 ^ 8 * (12 * L + 1000)))
      (1 / 10 ^ 6 / (20 * (c₃ + 1))))))

structure BoundaryRegister (D : BoundaryEarlyData) (T : BoundaryThresholds D) where
  stage : ClosedStage D.toClosedEarlyData
  ϑ : Fin 3 → ℝ
  shortErr : ℝ
  bcgErr : ℝ
  later : ClosedLater D.toClosedEarlyData (T.toClosed ϑ shortErr bcgErr) stage
  cuspQuality : ℝ
  cuspRadius : ℝ
  physicalScale : ℝ
  tail : ℕ
  ϑ_pos : ∀ j, 0 < ϑ j
  ϑ_lt : ∀ j, ϑ j < min (1 / 100) (T.ϑUp stage)
  ϑ_e : ∀ j, 3 * D.P * ϑ j < stage.e j / 4
  shortErr_pos : 0 < shortErr
  shortErr_lt : shortErr < min (ϑ 0 ^ 2 / 10 ^ 8) (T.shortUp stage ϑ)
  bcgErr_pos : 0 < bcgErr
  bcgErr_lt : bcgErr < min (min (ϑ 1 ^ 2 / 10 ^ 8) (ϑ 2 ^ 2 / 10 ^ 8)) (T.bcgUp stage ϑ)
  cuspQuality_pos : 0 < cuspQuality
  cuspQuality_lt : cuspQuality < min (T.cuspUp stage ϑ shortErr bcgErr later.values)
    later.split.β₁
  cuspRadius_ge : max 1 (T.cuspRadii stage ϑ shortErr bcgErr later.values cuspQuality) ≤
    cuspRadius
  physicalScale_pos : 0 < physicalScale
  physicalScale_lt : physicalScale <
    min (boundaryPhysicalBound (closedLongLength later.excl) (stage.c 2) cuspRadius ϑ)
      (T.productUp stage ϑ shortErr bcgErr later.values cuspQuality cuspRadius)
  tail_ge_later : later.tail ≤ tail
  tail_ge : T.tailLow stage ϑ shortErr bcgErr later.values cuspQuality cuspRadius physicalScale ≤
    tail
  tail_wPrime : ∀ n : ℕ, tail ≤ n → (n : ℝ)⁻¹ ≤ closedWPrime later.scale
  tail_testRadius : ∀ n : ℕ, tail ≤ n → 400 * later.split.V < (n : ℝ) / 4
  tail_fixed : ∀ n : ℕ, tail ≤ n → ∀ C ∈ T.fixedConstants, 16 * C / 5 < n
  tail_edgeCollar : ∀ n : ℕ, tail ≤ n → 16 * (100 * later.excl.Δ) / 5 < n
  tail_Δ : ∀ n : ℕ, tail ≤ n → 48 * later.excl.Δ < n

abbrev BoundaryAssignment (D : BoundaryEarlyData) (T : BoundaryThresholds D) : Type :=
  BoundaryRegister D T

theorem boundaryPhysicalBound_pos {L c₃ H : ℝ} {ϑ : Fin 3 → ℝ} (hL : 0 < L) (hc : 0 < c₃)
    (hH : 0 < H) (hϑ : ∀ j, 0 < ϑ j) : 0 < boundaryPhysicalBound L c₃ H ϑ := by
  have hm : 0 < min (ϑ 0) (min (ϑ 1) (ϑ 2)) := lt_min (hϑ 0) (lt_min (hϑ 1) (hϑ 2))
  unfold boundaryPhysicalBound
  exact lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))

theorem natCast_gt_of_ceil_add_one_le {M : ℝ} {n : ℕ} (h : ⌈M⌉₊ + 1 ≤ n) : M < n := by
  have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h2 : ((⌈M⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h
  push_cast at h2
  linarith

structure BoundaryRegisterPrefix (D : BoundaryEarlyData)
    (ϑUp : ClosedStage D.toClosedEarlyData → ℝ)
    (shortUp : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ)
    (bcgUp : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ) where
  stage : ClosedStage D.toClosedEarlyData
  theta : Fin 3 → ℝ
  shortErr : ℝ
  bcgErr : ℝ
  theta_pos : ∀ j, 0 < theta j
  theta_lt : ∀ j, theta j < min (1 / 100) (ϑUp stage)
  theta_e : ∀ j, 3 * D.P * theta j < stage.e j / 4
  shortErr_pos : 0 < shortErr
  shortErr_lt : shortErr < min (theta 0 ^ 2 / 10 ^ 8) (shortUp stage theta)
  bcgErr_pos : 0 < bcgErr
  bcgErr_lt : bcgErr < min (min (theta 1 ^ 2 / 10 ^ 8) (theta 2 ^ 2 / 10 ^ 8)) (bcgUp stage theta)

theorem exists_boundaryRegisterPrefix (D : BoundaryEarlyData)
    (ϑUp : ClosedStage D.toClosedEarlyData → ℝ) (ϑUp_pos : ∀ st, 0 < ϑUp st)
    (shortUp : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ)
    (shortUp_pos : ∀ st ϑ, 0 < shortUp st ϑ)
    (bcgUp : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ)
    (bcgUp_pos : ∀ st ϑ, 0 < bcgUp st ϑ) :
    Nonempty (BoundaryRegisterPrefix D ϑUp shortUp bcgUp) := by
  obtain ⟨st⟩ := exists_closedStage D.toClosedEarlyData
  have hP : 0 < D.P := D.toClosedEarlyData.P_pos
  let ϑ : Fin 3 → ℝ := fun j => min (min (1 / 100) (ϑUp st)) (st.e j / (12 * D.P)) / 2
  have hϑb : ∀ j, 0 < min (min (1 / 100) (ϑUp st)) (st.e j / (12 * D.P)) := fun j => by
    have := st.e_pos j
    exact lt_min (lt_min (by norm_num) (ϑUp_pos st)) (by positivity)
  have hϑ : ∀ j, 0 < ϑ j := fun j => half_pos (hϑb j)
  have hϑl : ∀ j, ϑ j < min (min (1 / 100) (ϑUp st)) (st.e j / (12 * D.P)) :=
    fun j => half_lt_self (hϑb j)
  have hshb : 0 < min (ϑ 0 ^ 2 / 10 ^ 8) (shortUp st ϑ) :=
    lt_min (by have := hϑ 0; positivity) (shortUp_pos st ϑ)
  have hbcb : 0 < min (min (ϑ 1 ^ 2 / 10 ^ 8) (ϑ 2 ^ 2 / 10 ^ 8)) (bcgUp st ϑ) :=
    lt_min (lt_min (by have := hϑ 1; positivity) (by have := hϑ 2; positivity))
      (bcgUp_pos st ϑ)
  set sh := min (ϑ 0 ^ 2 / 10 ^ 8) (shortUp st ϑ) / 2 with hsh
  set bc := min (min (ϑ 1 ^ 2 / 10 ^ 8) (ϑ 2 ^ 2 / 10 ^ 8)) (bcgUp st ϑ) / 2 with hbc
  refine ⟨{
    stage := st
    theta := ϑ
    shortErr := sh
    bcgErr := bc
    theta_pos := hϑ
    theta_lt := fun j => (hϑl j).trans_le (min_le_left _ _)
    theta_e := ?_
    shortErr_pos := half_pos hshb
    shortErr_lt := half_lt_self hshb
    bcgErr_pos := half_pos hbcb
    bcgErr_lt := half_lt_self hbcb }⟩
  intro j
  have h := (hϑl j).trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h
  linarith

theorem exists_boundaryRegister (D : BoundaryEarlyData) (T : BoundaryThresholds D) :
    Nonempty (BoundaryRegister D T) := by
  obtain ⟨p⟩ := exists_boundaryRegisterPrefix D T.ϑUp T.ϑUp_pos T.shortUp T.shortUp_pos
    T.bcgUp T.bcgUp_pos
  obtain ⟨la⟩ := exists_closedLater D.toClosedEarlyData (T.toClosed p.theta p.shortErr p.bcgErr)
    p.stage
  have hqb : 0 < min (T.cuspUp p.stage p.theta p.shortErr p.bcgErr la.values) la.split.β₁ :=
    lt_min (T.cuspUp_pos p.stage p.theta p.shortErr p.bcgErr la.values) la.β₁_pos
  set q := min (T.cuspUp p.stage p.theta p.shortErr p.bcgErr la.values) la.split.β₁ / 2 with hq
  set H := max 1 (T.cuspRadii p.stage p.theta p.shortErr p.bcgErr la.values q) with hH
  have hHpos : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hLpos : 0 < closedLongLength la.excl := by
    have := la.Δ_pos
    unfold closedLongLength
    positivity
  have hrb : 0 < min (boundaryPhysicalBound (closedLongLength la.excl) (p.stage.c 2) H p.theta)
      (T.productUp p.stage p.theta p.shortErr p.bcgErr la.values q H) :=
    lt_min (boundaryPhysicalBound_pos hLpos (p.stage.c_pos 2) hHpos p.theta_pos)
      (T.productUp_pos p.stage p.theta p.shortErr p.bcgErr la.values q H)
  set r := min (boundaryPhysicalBound (closedLongLength la.excl) (p.stage.c 2) H p.theta)
      (T.productUp p.stage p.theta p.shortErr p.bcgErr la.values q H) / 2 with hr
  obtain ⟨x, hx⟩ := Finset.exists_gt_bounds T.fixedConstants (fun C => 16 * C / 5)
  set M : ℝ := max ((closedWPrime la.scale)⁻¹) (max (1600 * la.split.V)
    (max x (max (16 * (100 * la.excl.Δ) / 5) (48 * la.excl.Δ)))) with hM
  have hw' := la.wPrime_pos
  refine ⟨{
    stage := p.stage, ϑ := p.theta, shortErr := p.shortErr, bcgErr := p.bcgErr, later := la
    cuspQuality := q, cuspRadius := H, physicalScale := r
    tail := max (max la.tail (T.tailLow p.stage p.theta p.shortErr p.bcgErr la.values q H r))
      (⌈M⌉₊ + 1)
    ϑ_pos := p.theta_pos
    ϑ_lt := p.theta_lt
    ϑ_e := p.theta_e
    shortErr_pos := p.shortErr_pos, shortErr_lt := p.shortErr_lt
    bcgErr_pos := p.bcgErr_pos, bcgErr_lt := p.bcgErr_lt
    cuspQuality_pos := half_pos hqb, cuspQuality_lt := half_lt_self hqb
    cuspRadius_ge := le_rfl
    physicalScale_pos := half_pos hrb, physicalScale_lt := half_lt_self hrb
    tail_ge_later := (le_max_left _ _).trans (le_max_left _ _)
    tail_ge := (le_max_right _ _).trans (le_max_left _ _)
    tail_wPrime := ?_, tail_testRadius := ?_, tail_fixed := ?_
    tail_edgeCollar := ?_, tail_Δ := ?_ }⟩
  all_goals intro n hn
  all_goals have hMn : M < n := natCast_gt_of_ceil_add_one_le ((le_max_right _ _).trans hn)
  · have h1 : (closedWPrime la.scale)⁻¹ < n := (le_max_left _ _).trans_lt hMn
    have hn0 : (0 : ℝ) < n := (inv_pos.mpr hw').trans h1
    exact (inv_le_comm₀ hn0 hw').mpr h1.le
  · have h1 : 1600 * la.split.V < n :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hMn
    linarith
  · intro C hC
    exact (hx C hC).trans (((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))).trans_lt hMn)
  · exact ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans_lt hMn
  · exact ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans_lt hMn

namespace BoundaryRegister

variable {D : BoundaryEarlyData} {T : BoundaryThresholds D}

theorem w_lt_cap (R : BoundaryRegister D T) : R.later.scale.w < boundaryVolumeCap := by
  have h := R.later.w_lt
  simp only [BoundaryThresholds.toClosed, lt_min_iff] at h
  exact h.1.2

theorem cuspQuality_lt_β₁ (R : BoundaryRegister D T) : R.cuspQuality < R.later.split.β₁ :=
  R.cuspQuality_lt.trans_le (min_le_right _ _)

theorem one_le_cuspRadius (R : BoundaryRegister D T) : 1 ≤ R.cuspRadius :=
  (le_max_left _ _).trans R.cuspRadius_ge

theorem physicalScale_lt_long (R : BoundaryRegister D T) :
    R.physicalScale < 1 / (1000 * closedLongLength R.later.excl) :=
  R.physicalScale_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))

theorem physicalScale_lt_small (R : BoundaryRegister D T) : R.physicalScale < 1 / 10 ^ 4 :=
  R.physicalScale_lt.trans_le ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))

theorem hundred_cuspRadius_mul_lt (R : BoundaryRegister D T) :
    100 * R.cuspRadius * R.physicalScale < 1 := by
  have h : R.physicalScale < 1 / (100 * R.cuspRadius) :=
    R.physicalScale_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hH : 0 < 100 * R.cuspRadius := by have := R.one_le_cuspRadius; positivity
  rw [lt_div_iff₀ hH] at h
  linarith

theorem twenty_c₃_mul_lt (R : BoundaryRegister D T) :
    20 * R.stage.c 2 * R.physicalScale < 1 / 10 ^ 6 := by
  have h : R.physicalScale < 1 / 10 ^ 6 / (20 * (R.stage.c 2 + 1)) :=
    R.physicalScale_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hc := R.stage.c_pos 2
  rw [lt_div_iff₀ (by positivity)] at h
  nlinarith [R.physicalScale_pos]

theorem edgeError_lt (R : BoundaryRegister D T) :
    5 * R.later.excl.β₂ + R.later.split.b + R.later.err.s < 7 / 10 ^ 6 :=
  R.later.edgeError_lt

theorem edgeError_lt_obstruction (R : BoundaryRegister D T) :
    5 * R.later.excl.β₂ + R.later.split.b + R.later.err.s < 1 / 1000 :=
  R.later.edgeError_lt_obstruction

end BoundaryRegister

theorem exists_closed_and_boundary_registers (D : BoundaryEarlyData)
    (Tc : ClosedThresholds D.toClosedEarlyData) (Tb : BoundaryThresholds D) :
    Nonempty (ClosedRegister D.toClosedEarlyData Tc × BoundaryRegister D Tb) := by
  obtain ⟨Rc⟩ := exists_closedRegister D.toClosedEarlyData Tc
  obtain ⟨Rb⟩ := exists_boundaryRegister D Tb
  exact ⟨(Rc, Rb)⟩

end DifferentialGeometry.Geometry.Collapse
