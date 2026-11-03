module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalizedCapWindowAbsence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem sepRhoPlus_future {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : CutoffParameters} (R : GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) (hanti : AntitoneOn p.neckRadius (Ici 0))
    {σ N : ℝ} (hσ0 : 0 ≤ σ) (hσi : σ ≤ H.time i.succ) (hN : 1 ≤ N)
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    (hδ : p.delta (H.time i.succ) ^ 4 * (2 * N * max 1 (N * p.neckRadius 0 ^ 2)) ≤ 1) :
    N * max N (p.neckRadius σ ^ 2)⁻¹ ≤ (R.static b).neck.scale := by
  have hS := static_scale_gt_birth R b hΛδ
  have ht : 0 ≤ H.time i.succ := hσ0.trans hσi
  have hρi := p.neckRadius_pos _ ht
  have hρσ := p.neckRadius_pos _ hσ0
  have hδpos := p.delta_pos _ ht
  have hiσ : p.neckRadius (H.time i.succ) ≤ p.neckRadius σ :=
    hanti (mem_Ici.mpr hσ0) (mem_Ici.mpr ht) hσi
  have hi0 : p.neckRadius (H.time i.succ) ≤ p.neckRadius 0 :=
    hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  set a := p.delta (H.time i.succ) ^ 4 with ha
  set ri := p.neckRadius (H.time i.succ) with hri
  set rσ := p.neckRadius σ with hrσ
  set r0 := p.neckRadius 0 with hr0
  have ha0 : 0 < a := by positivity
  have hX : (2 * (p.delta (H.time i.succ) ^ 2 * ri) ^ 2) = 2 * a * ri ^ 2 := by
    rw [ha]
    ring
  rw [hX] at hS
  have hXpos : 0 < 2 * a * ri ^ 2 := by positivity
  have hm1 : 1 ≤ max 1 (N * r0 ^ 2) := le_max_left _ _
  have hm2 : N * r0 ^ 2 ≤ max 1 (N * r0 ^ 2) := le_max_right _ _
  have hri2 : ri ^ 2 ≤ r0 ^ 2 := pow_le_pow_left₀ hρi.le hi0 2
  have hriσ : ri ^ 2 ≤ rσ ^ 2 := pow_le_pow_left₀ hρi.le hiσ 2
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  have h2aN : 2 * a * N ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ a * (2 * N))
    nlinarith
  rw [mul_max_of_nonneg _ _ hN0.le]
  refine max_le ?_ ?_
  · have h1 : N * N * (2 * a * ri ^ 2) ≤ 1 := by
      have h3 : N * N * (2 * a * ri ^ 2) ≤ N * N * (2 * a * r0 ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hri2 (by positivity))
          (by positivity)
      have h4 := mul_le_mul_of_nonneg_left hm2 (by positivity : (0 : ℝ) ≤ a * (2 * N))
      nlinarith
    have h5 : N * N ≤ (2 * a * ri ^ 2)⁻¹ := by
      rw [show (2 * a * ri ^ 2)⁻¹ = 1 / (2 * a * ri ^ 2) from (one_div _).symm,
        le_div_iff₀ hXpos]
      linarith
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
      linarith
    exact h5.trans hS.le

theorem hscaleK_of_sepRhoPlus {H : RetainedCoreHistory.{u}} {p : CutoffParameters}
    {T₀ σ N : ℝ}
    (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
      GeometricCutoffRecord H.toHistory i p)
    (hanti : AntitoneOn p.neckRadius (Ici 0)) (hσ0 : 0 ≤ σ) (hN : 1 ≤ N)
    (hpast : ∀ i hi b, H.time i.succ ≤ σ →
      N * max N (p.neckRadius σ ^ 2)⁻¹ ≤ ((records i hi).static b).neck.scale)
    (hΛδ : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ → σ < H.time i.succ →
      p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    (hδ : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ → σ < H.time i.succ →
      p.delta (H.time i.succ) ^ 4 * (2 * N * max 1 (N * p.neckRadius 0 ^ 2)) ≤ 1) :
    ∀ i hi b, N * max N (max N (p.neckRadius σ ^ 2)⁻¹) ≤ ((records i hi).static b).neck.scale := by
  intro i hi b
  rw [← max_assoc, max_self]
  by_cases hiσ : H.time i.succ ≤ σ
  · exact hpast i hi b hiσ
  · have hlt : σ < H.time i.succ := lt_of_not_ge hiσ
    exact sepRhoPlus_future (records i hi) b hanti hσ0 hlt.le hN (hΛδ i hi hlt)
      (hδ i hi hlt)

end DifferentialGeometry.RicciFlow.Surgery.Topology
