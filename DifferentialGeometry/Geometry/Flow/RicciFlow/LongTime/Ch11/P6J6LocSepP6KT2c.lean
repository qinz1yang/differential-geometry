import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.AdapterAgeObject_P6N
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HnotLocalP6HN

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem sepRhoPlus_future_sharp_P6KT2c {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : CutoffParameters} (R : GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) (hanti : AntitoneOn p.neckRadius (Ici 0))
    {σ N c : ℝ} (hσ0 : 0 ≤ σ) (hσi : σ ≤ H.time i.succ) (hN : 0 < N) (hc : 0 < c)
    (hρc : p.neckRadius σ ^ 2 ≤ c / N)
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    (hδ : 2 * N * p.delta (H.time i.succ) ^ 4 ≤ 1) :
    N * max (N / c) (p.neckRadius σ ^ 2)⁻¹ ≤ (R.static b).neck.scale := by
  have hS := static_scale_gt_birth_P6HN R b hΛδ
  have ht : 0 ≤ H.time i.succ := hσ0.trans hσi
  have hρi := p.neckRadius_pos _ ht
  have hρσ := p.neckRadius_pos _ hσ0
  have hδpos := p.delta_pos _ ht
  have hiσ : p.neckRadius (H.time i.succ) ≤ p.neckRadius σ :=
    hanti (mem_Ici.mpr hσ0) (mem_Ici.mpr ht) hσi
  set a := p.delta (H.time i.succ) ^ 4 with ha
  set ri := p.neckRadius (H.time i.succ) with hri
  set rσ := p.neckRadius σ with hrσ
  have ha0 : 0 < a := by positivity
  have hX : (2 * (p.delta (H.time i.succ) ^ 2 * ri) ^ 2) = 2 * a * ri ^ 2 := by
    rw [ha]
    ring
  rw [hX] at hS
  have hXpos : 0 < 2 * a * ri ^ 2 := by positivity
  have hriσ : ri ^ 2 ≤ rσ ^ 2 := pow_le_pow_left₀ hρi.le hiσ 2
  have h2aN : 2 * a * N ≤ 1 := by linarith
  have hcne : c ≠ 0 := hc.ne'
  have hNne : N ≠ 0 := hN.ne'
  rw [mul_max_of_nonneg _ _ hN.le]
  refine max_le ?_ ?_
  · have h1 : N * (N / c) * (2 * a * ri ^ 2) ≤ 1 := by
      have h3 : N * (N / c) * (2 * a * ri ^ 2) ≤ N * (N / c) * (2 * a * (c / N)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hriσ.trans hρc) (by positivity)) (by positivity)
      have h4 : N * (N / c) * (2 * a * (c / N)) = 2 * a * N := by
        field_simp
      linarith
    have h5 : N * (N / c) ≤ (2 * a * ri ^ 2)⁻¹ := by
      rw [show (2 * a * ri ^ 2)⁻¹ = 1 / (2 * a * ri ^ 2) from (one_div _).symm,
        le_div_iff₀ hXpos]
      exact h1
    exact h5.trans hS.le
  · have h1 : N * (rσ ^ 2)⁻¹ * (2 * a * ri ^ 2) ≤ 1 := by
      have hq : ri ^ 2 * (rσ ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact hriσ
      have h6 : N * (rσ ^ 2)⁻¹ * (2 * a * ri ^ 2) = 2 * a * N * (ri ^ 2 * (rσ ^ 2)⁻¹) := by
        ring
      rw [h6]
      calc 2 * a * N * (ri ^ 2 * (rσ ^ 2)⁻¹) ≤ 2 * a * N * 1 :=
            mul_le_mul_of_nonneg_left hq (by positivity)
        _ ≤ 1 := by linarith
    have h5 : N * (rσ ^ 2)⁻¹ ≤ (2 * a * ri ^ 2)⁻¹ := by
      rw [show (2 * a * ri ^ 2)⁻¹ = 1 / (2 * a * ri ^ 2) from (one_div _).symm,
        le_div_iff₀ hXpos]
      exact h1
    exact h5.trans hS.le

theorem j6Loc_of_sepRhoPlus_P6KT2c {H : RetainedCoreHistory.{u}} {p : CutoffParameters}
    {T₀ σ N c : ℝ}
    (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
      GeometricCutoffRecord H.toHistory i p)
    (hanti : AntitoneOn p.neckRadius (Ici 0)) (hσ0 : 0 ≤ σ) (hN : 0 < N) (hc : 0 < c)
    (hρc : p.neckRadius σ ^ 2 ≤ c / N)
    (hpast : ∀ i hi b, H.time i.succ ≤ σ →
      N * max (N / c) (p.neckRadius σ ^ 2)⁻¹ ≤ ((records i hi).static b).neck.scale)
    (hΛδ : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ → σ < H.time i.succ →
      p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    (hδ : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ → σ < H.time i.succ →
      2 * N * p.delta (H.time i.succ) ^ 4 ≤ 1) :
    ∀ i hi b, N * max (N / c) (max (N / c) (p.neckRadius σ ^ 2)⁻¹) ≤
      ((records i hi).static b).neck.scale := by
  intro i hi b
  rw [← max_assoc, max_self]
  by_cases hiσ : H.time i.succ ≤ σ
  · exact hpast i hi b hiσ
  · have hlt : σ < H.time i.succ := lt_of_not_ge hiσ
    exact sepRhoPlus_future_sharp_P6KT2c (records i hi) b hanti hσ0 hlt.le hN hc hρc
      (hΛδ i hi hlt) (hδ i hi hlt)

theorem rhoSq_le_of_sel_P6KT2c {ρ R c N : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hN : 0 < N)
    (hsel : R ≤ c / ρ ^ 2) (hNR : N ≤ R) : ρ ^ 2 ≤ c / N := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h1 : R * ρ ^ 2 ≤ c := (le_div_iff₀ hρ2).mp hsel
  have hc : 0 ≤ c := le_trans (by positivity) h1
  have h2 : ρ ^ 2 ≤ c / R := by
    rw [le_div_iff₀ hR]
    linarith
  exact h2.trans (div_le_div_of_nonneg_left hc hN hNR)

theorem sel_orig_of_rescale_P6KT2c (q : CutoffParameters) {c : ℝ} (hc : 0 < c) {R Tno : ℝ}
    (h : R ≤ ((q.rescale_P6N c hc).neckRadius (Tno / c) ^ 2)⁻¹) :
    R ≤ c / q.neckRadius Tno ^ 2 := by
  change R ≤ ((q.neckRadius (c * (Tno / c)) / Real.sqrt c) ^ 2)⁻¹ at h
  rw [show c * (Tno / c) = Tno by field_simp, div_pow, Real.sq_sqrt hc.le, inv_div] at h
  exact h

end DifferentialGeometry.RicciFlow.Surgery.Topology
