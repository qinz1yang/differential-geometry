module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegister
public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseRegisterConstruction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Geometry.Collapse

structure ClosedLaterValuesWithDetailedErrors where
  circle : ClosedCircleParameters
  excl : ClosedExclusions
  err : ClosedErrorParameters
  scale : ClosedScales
  split : ClosedSplittings
  Lmax : ℝ
  tail : ℕ

def ClosedRegisterChoices.values {D : ClosedEarlyData} {T : ClosedCollapseThresholds D} {st : ClosedStage D}
    (la : ClosedRegisterChoices D T st) : ClosedLaterValuesWithDetailedErrors :=
  ⟨la.circle, la.excl, la.err, la.scale, la.split, la.Lmax, la.tail⟩

structure BoundaryThresholdsWithDetailedErrors (D : BoundaryEarlyData) where
  ϑUp : ClosedStage D.toClosedEarlyData → ℝ
  ϑUp_pos : ∀ st, 0 < ϑUp st
  shortUp : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ
  shortUp_pos : ∀ st ϑ, 0 < shortUp st ϑ
  bcgUp : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ
  bcgUp_pos : ∀ st ϑ, 0 < bcgUp st ϑ
  interior : (Fin 3 → ℝ) → ℝ → ℝ → ClosedCollapseThresholds D.toClosedEarlyData
  cuspUp : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ → ℝ → ClosedLaterValuesWithDetailedErrors → ℝ
  cuspUp_pos : ∀ st ϑ sh bc v, 0 < cuspUp st ϑ sh bc v
  cuspRadii : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ → ℝ → ClosedLaterValuesWithDetailedErrors →
    ℝ → ℝ
  productUp : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ → ℝ → ClosedLaterValuesWithDetailedErrors →
    ℝ → ℝ → ℝ
  productUp_pos : ∀ st ϑ sh bc v q H, 0 < productUp st ϑ sh bc v q H
  tailLow : ClosedStage D.toClosedEarlyData → (Fin 3 → ℝ) → ℝ → ℝ → ClosedLaterValuesWithDetailedErrors →
    ℝ → ℝ → ℝ → ℕ
  fixedConstants : Finset ℝ

def BoundaryThresholdsWithDetailedErrors.toClosed {D : BoundaryEarlyData} (T : BoundaryThresholdsWithDetailedErrors D)
    (ϑ : Fin 3 → ℝ) (sh bc : ℝ) : ClosedCollapseThresholds D.toClosedEarlyData :=
  { T.interior ϑ sh bc with
    wUp := fun st ci ex er Λ => min ((T.interior ϑ sh bc).wUp st ci ex er Λ) boundaryVolumeCap
    wUp_pos := fun st ci ex er Λ =>
      lt_min ((T.interior ϑ sh bc).wUp_pos st ci ex er Λ) boundaryVolumeCap_pos
    H := fun n => (n : ℝ) / 4
    H_tendsto := tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num) }

structure BoundaryRegisterWithRefinedErrors (D : BoundaryEarlyData) (T : BoundaryThresholdsWithDetailedErrors D) where
  stage : ClosedStage D.toClosedEarlyData
  ϑ : Fin 3 → ℝ
  shortErr : ℝ
  bcgErr : ℝ
  later : ClosedRegisterChoices D.toClosedEarlyData (T.toClosed ϑ shortErr bcgErr) stage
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

theorem exists_boundaryRegisterWithDetailedErrors (D : BoundaryEarlyData) (T : BoundaryThresholdsWithDetailedErrors D) :
    Nonempty (BoundaryRegisterWithRefinedErrors D T) := by
  obtain ⟨st⟩ := exists_closedStage D.toClosedEarlyData
  have hP : 0 < D.P := D.toClosedEarlyData.P_pos
  let ϑ : Fin 3 → ℝ := fun j => min (min (1 / 100) (T.ϑUp st)) (st.e j / (12 * D.P)) / 2
  have hϑb : ∀ j, 0 < min (min (1 / 100) (T.ϑUp st)) (st.e j / (12 * D.P)) := fun j => by
    have := st.e_pos j
    exact lt_min (lt_min (by norm_num) (T.ϑUp_pos st)) (by positivity)
  have hϑ : ∀ j, 0 < ϑ j := fun j => half_pos (hϑb j)
  have hϑl : ∀ j, ϑ j < min (min (1 / 100) (T.ϑUp st)) (st.e j / (12 * D.P)) :=
    fun j => half_lt_self (hϑb j)
  have hshb : 0 < min (ϑ 0 ^ 2 / 10 ^ 8) (T.shortUp st ϑ) :=
    lt_min (by have := hϑ 0; positivity) (T.shortUp_pos st ϑ)
  have hbcb : 0 < min (min (ϑ 1 ^ 2 / 10 ^ 8) (ϑ 2 ^ 2 / 10 ^ 8)) (T.bcgUp st ϑ) :=
    lt_min (lt_min (by have := hϑ 1; positivity) (by have := hϑ 2; positivity))
      (T.bcgUp_pos st ϑ)
  set sh := min (ϑ 0 ^ 2 / 10 ^ 8) (T.shortUp st ϑ) / 2 with hsh
  set bc := min (min (ϑ 1 ^ 2 / 10 ^ 8) (ϑ 2 ^ 2 / 10 ^ 8)) (T.bcgUp st ϑ) / 2 with hbc
  obtain ⟨la⟩ := exists_closedRegisterChoices D.toClosedEarlyData (T.toClosed ϑ sh bc) st
  have hqb : 0 < min (T.cuspUp st ϑ sh bc la.values) la.split.β₁ :=
    lt_min (T.cuspUp_pos st ϑ sh bc la.values) la.β₁_pos
  set q := min (T.cuspUp st ϑ sh bc la.values) la.split.β₁ / 2 with hq
  set H := max 1 (T.cuspRadii st ϑ sh bc la.values q) with hH
  have hHpos : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hLpos : 0 < closedLongLength la.excl := la.longLength_pos
  have hrb : 0 < min (boundaryPhysicalBound (closedLongLength la.excl) (st.c 2) H ϑ)
      (T.productUp st ϑ sh bc la.values q H) :=
    lt_min (boundaryPhysicalBound_pos hLpos (st.c_pos 2) hHpos hϑ)
      (T.productUp_pos st ϑ sh bc la.values q H)
  set r := min (boundaryPhysicalBound (closedLongLength la.excl) (st.c 2) H ϑ)
      (T.productUp st ϑ sh bc la.values q H) / 2 with hr
  obtain ⟨x, hx⟩ := Finset.exists_gt_bounds T.fixedConstants (fun C => 16 * C / 5)
  set M : ℝ := max ((closedWPrime la.scale)⁻¹) (max (1600 * la.split.V)
    (max x (max (16 * (100 * la.excl.Δ) / 5) (48 * la.excl.Δ)))) with hM
  have hw' := la.wPrime_pos
  refine ⟨{
    stage := st, ϑ := ϑ, shortErr := sh, bcgErr := bc, later := la
    cuspQuality := q, cuspRadius := H, physicalScale := r
    tail := max (max la.tail (T.tailLow st ϑ sh bc la.values q H r)) (⌈M⌉₊ + 1)
    ϑ_pos := hϑ
    ϑ_lt := fun j => (hϑl j).trans_le (min_le_left _ _)
    ϑ_e := ?_
    shortErr_pos := half_pos hshb, shortErr_lt := half_lt_self hshb
    bcgErr_pos := half_pos hbcb, bcgErr_lt := half_lt_self hbcb
    cuspQuality_pos := half_pos hqb, cuspQuality_lt := half_lt_self hqb
    cuspRadius_ge := le_rfl
    physicalScale_pos := half_pos hrb, physicalScale_lt := half_lt_self hrb
    tail_ge_later := (le_max_left _ _).trans (le_max_left _ _)
    tail_ge := (le_max_right _ _).trans (le_max_left _ _)
    tail_wPrime := ?_, tail_testRadius := ?_, tail_fixed := ?_
    tail_edgeCollar := ?_, tail_Δ := ?_ }⟩
  · intro j
    have h := (hϑl j).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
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

namespace BoundaryRegisterWithRefinedErrors

variable {D : BoundaryEarlyData} {T : BoundaryThresholdsWithDetailedErrors D}

theorem w_lt_cap (R : BoundaryRegisterWithRefinedErrors D T) : R.later.scale.w < boundaryVolumeCap := by
  have h := R.later.w_lt
  simp only [BoundaryThresholdsWithDetailedErrors.toClosed, lt_min_iff] at h
  exact h.1.2

theorem cuspQuality_lt_β₁ (R : BoundaryRegisterWithRefinedErrors D T) :
    R.cuspQuality < R.later.split.β₁ :=
  R.cuspQuality_lt.trans_le (min_le_right _ _)

theorem one_le_cuspRadius (R : BoundaryRegisterWithRefinedErrors D T) : 1 ≤ R.cuspRadius :=
  (le_max_left _ _).trans R.cuspRadius_ge

theorem physicalScale_lt_long (R : BoundaryRegisterWithRefinedErrors D T) :
    R.physicalScale < 1 / (1000 * closedLongLength R.later.excl) :=
  R.physicalScale_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))

theorem physicalScale_lt_small (R : BoundaryRegisterWithRefinedErrors D T) :
    R.physicalScale < 1 / 10 ^ 4 :=
  R.physicalScale_lt.trans_le ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))

theorem edgeError_lt_obstruction (R : BoundaryRegisterWithRefinedErrors D T) :
    5 * R.later.excl.β₂ + R.later.split.b + R.later.err.s < 1 / 1000 :=
  R.later.edgeError_lt_obstruction

theorem interior_H (R : BoundaryRegisterWithRefinedErrors D T) (n : ℕ) :
    (T.toClosed R.ϑ R.shortErr R.bcgErr).H n = (n : ℝ) / 4 := rfl

end BoundaryRegisterWithRefinedErrors

theorem exists_closed_and_boundary_registersWithDetailedErrors (D : BoundaryEarlyData)
    (Tc : ClosedCollapseThresholds D.toClosedEarlyData) (Tb : BoundaryThresholdsWithDetailedErrors D) :
    Nonempty (ClosedCollapseRegister D.toClosedEarlyData Tc × BoundaryRegisterWithRefinedErrors D Tb) := by
  obtain ⟨Rc⟩ := exists_closedCollapseRegister D.toClosedEarlyData Tc
  obtain ⟨Rb⟩ := exists_boundaryRegisterWithDetailedErrors D Tb
  exact ⟨(Rc, Rb)⟩

end DifferentialGeometry.Geometry.Collapse
