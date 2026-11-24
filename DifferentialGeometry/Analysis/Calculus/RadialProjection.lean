module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

def sectorMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) (z : E) : E := (ℓ z / ‖z‖) • z

def sectorInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) (w : E) : E := (‖w‖ / ℓ w) • w

theorem contDiffAt_sectorMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ℓ : E →L[ℝ] ℝ) {z : E} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (sectorMap ℓ) z := by
  unfold sectorMap
  exact ((ℓ.contDiff.contDiffAt).div (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.mpr hz)).smul
    contDiffAt_id

theorem contDiffOn_sectorMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ℓ : E →L[ℝ] ℝ) :
    ContDiffOn ℝ ∞ (sectorMap ℓ) {z : E | z ≠ 0} :=
  fun _ hz => (contDiffAt_sectorMap ℓ hz).contDiffWithinAt

theorem contDiffAt_sectorInv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ℓ : E →L[ℝ] ℝ) {w : E} (hw : w ≠ 0) (hℓ : ℓ w ≠ 0) :
    ContDiffAt ℝ ∞ (sectorInv ℓ) w := by
  unfold sectorInv
  exact ((contDiffAt_norm ℝ hw).div ℓ.contDiff.contDiffAt hℓ).smul contDiffAt_id

theorem sectorInv_sectorMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ℓ : E →L[ℝ] ℝ) {z : E} (hz : 0 < ℓ z) :
    sectorInv ℓ (sectorMap ℓ z) = z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hℓψ : ℓ (sectorMap ℓ z) = ℓ z / ‖z‖ * ℓ z := by
    rw [sectorMap, map_smul, smul_eq_mul]
  have hnψ : ‖sectorMap ℓ z‖ = ℓ z := by
    rw [sectorMap, norm_smul, Real.norm_of_nonneg (div_nonneg hz.le hzn.le)]
    field_simp
  unfold sectorInv
  rw [hnψ, hℓψ, sectorMap, smul_smul]
  rw [show ℓ z / (ℓ z / ‖z‖ * ℓ z) * (ℓ z / ‖z‖) = 1 by field_simp, one_smul]

theorem injective_fderiv_sectorMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ℓ : E →L[ℝ] ℝ) {z : E} (hz : 0 < ℓ z) :
    Function.Injective (fderiv ℝ (sectorMap ℓ) z) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hψ := contDiffAt_sectorMap ℓ hz0
  have hℓψ : 0 < ℓ (sectorMap ℓ z) := by
    have : ℓ (sectorMap ℓ z) = ℓ z / ‖z‖ * ℓ z := by
      rw [sectorMap, map_smul, smul_eq_mul]
    rw [this]; positivity
  have hψ0 : sectorMap ℓ z ≠ 0 := by intro h; rw [h] at hℓψ; simp at hℓψ
  have hχ := contDiffAt_sectorInv ℓ hψ0 hℓψ.ne'
  have hev : (sectorInv ℓ ∘ sectorMap ℓ) =ᶠ[𝓝 z] id := by
    have hopen : IsOpen {z' : E | 0 < ℓ z'} := isOpen_lt continuous_const ℓ.continuous
    filter_upwards [hopen.mem_nhds hz] with z' hz'
    exact sectorInv_sectorMap ℓ hz'
  have hcomp := fderiv_comp z (hχ.differentiableAt (by simp)) (hψ.differentiableAt (by simp))
  rw [hev.fderiv_eq, fderiv_id] at hcomp
  intro v₁ v₂ h
  have e1 : (ContinuousLinearMap.id ℝ E) v₁ =
      (fderiv ℝ (sectorInv ℓ) (sectorMap ℓ z)) (fderiv ℝ (sectorMap ℓ) z v₁) := by
    rw [hcomp]; rfl
  have e2 : (ContinuousLinearMap.id ℝ E) v₂ =
      (fderiv ℝ (sectorInv ℓ) (sectorMap ℓ z)) (fderiv ℝ (sectorMap ℓ) z v₂) := by
    rw [hcomp]; rfl
  rw [← h] at e2
  exact e1.trans e2.symm

end DifferentialGeometry.Analysis
end

section Radial

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry

private theorem norm_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → ℝ) (hf : f 0 = 0) (u : F) :
    ‖(f ‖u‖ / ‖u‖) • u‖ = |f ‖u‖| := by
  by_cases hu : u = 0
  · simp only [hu, norm_zero, hf, div_zero, zero_smul, abs_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg u),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]

theorem continuous_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    Continuous (fun u : F => (f ‖u‖ / ‖u‖) • u) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases hu : u = 0
  · subst u
    change Filter.Tendsto (fun u : F => (f ‖u‖ / ‖u‖) • u) (𝓝 0)
      (𝓝 ((f ‖(0 : F)‖ / ‖(0 : F)‖) • (0 : F)))
    rw [smul_zero]
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := (hf.comp (continuous_norm : Continuous (norm : F → ℝ))).abs.tendsto (0 : F)
    simpa only [Function.comp_def, dist_zero_right, norm_radial f hf0, norm_zero, hf0,
      abs_zero] using h
  · exact ((hf.continuousAt.comp continuous_norm.continuousAt).div
      continuous_norm.continuousAt (norm_ne_zero_iff.mpr hu)).smul continuous_id.continuousAt

theorem radial_inverse {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → ℝ} (hf0 : f 0 = 0) (hfpos : ∀ r : ℝ, 0 < r → 0 < f r)
    (hgf : ∀ r : ℝ, g (f r) = r) (u : F) :
    (g ‖(f ‖u‖ / ‖u‖) • u‖ / ‖(f ‖u‖ / ‖u‖) • u‖) • ((f ‖u‖ / ‖u‖) • u) = u := by
  by_cases hu : u = 0
  · simp only [hu, smul_zero]
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hfr := hfpos ‖u‖ hr
  rw [norm_radial f hf0, abs_of_pos hfr, hgf, smul_smul]
  have hcancel : (‖u‖ / f ‖u‖) * (f ‖u‖ / ‖u‖) = 1 := by
    field_simp [hr.ne', hfr.ne']
  rw [hcancel, one_smul]

end DifferentialGeometry
end

end Radial

section RadialVectorField

namespace DifferentialGeometry.Analysis

noncomputable section

open Filter
open scoped Topology

open Classical in
theorem contDiff_radialProfile {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q ρ : ℝ → ℝ} {c : ℝ} (hq' : Tendsto (fun b : ℝ => q b / b) (𝓝[>] 0) (𝓝 c))
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρpos : ∀ s, 0 ≤ s → 0 < ρ s)
    (hfac : ∀ s, 0 ≤ s → q s = s * ρ s) :
    ContDiff ℝ (⊤ : ℕ∞)
        (fun w : E => if w = 0 then 0 else (Real.sqrt (q (‖w‖ ^ 2)) / ‖w‖) • w) ∧
      Tendsto (fun w : E => Real.sqrt (ρ (‖w‖ ^ 2))) (𝓝 0) (𝓝 (Real.sqrt c)) := by
  have hρc : ρ 0 = c := by
    classical
    have h1 : Tendsto (fun b : ℝ => q b / b) (𝓝[>] (0 : ℝ)) (𝓝 (ρ 0)) := by
      have hcont : Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 (ρ 0)) :=
        hρ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hb0 : 0 < b := hb
      rw [hfac b (le_of_lt hb0)]
      field_simp
    exact tendsto_nhds_unique h1 hq'
  have hF_eq : (fun w : E => if w = 0 then 0 else (Real.sqrt (q (‖w‖ ^ 2)) / ‖w‖) • w) =
      fun w : E => Real.sqrt (ρ (‖w‖ ^ 2)) • w := by
    funext w
    by_cases hw : w = 0
    · subst hw
      simp
    · rw [ite_eq_right hw]
      have hw2 : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
      have hq_eq : q (‖w‖ ^ 2) = ‖w‖ ^ 2 * ρ (‖w‖ ^ 2) := hfac (‖w‖ ^ 2) (le_of_lt hw2)
      have hsq : Real.sqrt (q (‖w‖ ^ 2)) = ‖w‖ * Real.sqrt (ρ (‖w‖ ^ 2)) := by
        rw [hq_eq, Real.sqrt_mul (le_of_lt hw2), Real.sqrt_sq (norm_nonneg w)]
      rw [hsq]
      field_simp [norm_ne_zero_iff.mpr hw]
  constructor
  · rw [hF_eq]
    have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun w : E => ρ (‖w‖ ^ 2)) := by
      have hnorm : ContDiff ℝ (⊤ : ℕ∞) (fun w : E => ‖w‖ ^ 2) := contDiff_norm_sq ℝ
      exact hρ.comp hnorm
    exact (hbase.sqrt fun w => ne_of_gt (hρpos _ (sq_nonneg _))).smul contDiff_id
  · rw [← hρc]
    have hcont : ContinuousAt (fun w : E => ρ (‖w‖ ^ 2)) 0 := by
      have hnorm : ContinuousAt (fun w : E => ‖w‖ ^ 2) 0 := by fun_prop
      exact hρ.continuous.continuousAt.comp hnorm
    have h2 := (Real.continuous_sqrt.continuousAt.comp hcont).tendsto
    simpa [Function.comp_def] using h2

end

end DifferentialGeometry.Analysis

end RadialVectorField

section StarShaped

open Set Filter
open scoped Topology

theorem starShaped_ray_eq_Ioo_or_Ioi {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousSMul ℝ V] {A : Set V}
    (h0 : A ∈ 𝓝 0)
    (hdown : ∀ a ∈ A, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s • a ∈ A)
    (hext : ∀ a ∈ A, ∃ s : ℝ, 1 < s ∧ s • a ∈ A) (u : V) :
    (∃ b : ℝ, 0 < b ∧ {t : ℝ | 0 < t ∧ t • u ∈ A} = Ioo 0 b) ∨
      {t : ℝ | 0 < t ∧ t • u ∈ A} = Ioi 0 := by
  classical
  by_cases hu : u = 0
  · subst u
    right
    have h0A : (0 : V) ∈ A := mem_of_mem_nhds h0
    ext t
    simp only [mem_ofPred_eq, mem_Ioi, smul_zero]
    exact ⟨fun h => h.1, fun h => ⟨h, h0A⟩⟩
  let S : Set ℝ := {t : ℝ | 0 < t ∧ t • u ∈ A}
  have hcont : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
    have hu : Tendsto (fun _ : ℝ => u) (𝓝 0) (𝓝 u) := tendsto_const_nhds
    simpa using ht.smul hu
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t • u ∈ A :=
    eventually_nhdsWithin_of_eventually_nhds (hcont.eventually h0)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hSne : S.Nonempty := by
    obtain ⟨t, ht⟩ := (hmem.and hpos).exists
    exact ⟨t, ht.2, ht.1⟩
  have hdownS : ∀ {s t : ℝ}, 0 < s → s ≤ t → t ∈ S → s ∈ S := by
    intro s t hs hst ht
    refine ⟨hs, ?_⟩
    have hcoef0 : 0 ≤ s / t := div_nonneg hs.le ht.1.le
    have hcoef1 : s / t ≤ 1 := (div_le_one ht.1).mpr hst
    have h := hdown (t • u) ht.2 (s / t) hcoef0 hcoef1
    simpa only [smul_smul, div_mul_cancel₀ s ht.1.ne'] using h
  have hextS : ∀ {t : ℝ}, t ∈ S → ∃ s : ℝ, s ∈ S ∧ t < s := by
    intro t ht
    obtain ⟨q, hq, hqA⟩ := hext (t • u) ht.2
    refine ⟨q * t, ⟨mul_pos (zero_lt_one.trans hq) ht.1, ?_⟩, ?_⟩
    · simpa only [smul_smul] using hqA
    · nlinarith [mul_pos (sub_pos.mpr hq) ht.1]
  by_cases hbdd : BddAbove S
  · left
    obtain ⟨a, ha⟩ := hSne
    refine ⟨sSup S, ?_, ?_⟩
    · exact lt_of_lt_of_le ha.1 (le_csSup hbdd ha)
    · ext t
      simp only [mem_ofPred_eq, mem_Ioo]
      constructor
      · intro ht
        have htle : t ≤ sSup S := le_csSup hbdd ht
        have htne : t ≠ sSup S := by
          intro heq
          obtain ⟨s, hs, hts⟩ := hextS ht
          have hsle : s ≤ sSup S := le_csSup hbdd hs
          linarith
        exact ⟨ht.1, lt_of_le_of_ne htle htne⟩
      · intro ht
        obtain ⟨s, hs, hts⟩ := (lt_csSup_iff hbdd ⟨a, ha⟩).mp ht.2
        exact hdownS ht.1 hts.le hs
  · right
    ext t
    simp only [mem_ofPred_eq, mem_Ioi]
    constructor
    · exact fun ht => ht.1
    · intro ht
      obtain ⟨s, hs, hts⟩ := (not_bddAbove_iff.mp hbdd) t
      exact hdownS ht hts.le hs

end StarShaped
