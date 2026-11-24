module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey.Region
public import DifferentialGeometry.Analysis.Calculus.PinchingEnvelope

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Curvature.DimensionThree

namespace DifferentialGeometry.Geometry.Curvature

def fixedHamiltonIveyBarrier (a X : ℝ) : ℝ :=
  X * (Real.log (a * X) - 3)

def fixedHamiltonIveyRegion (a : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∨ fixedHamiltonIveyBarrier a (-p.2) ≤ p.1}

theorem fixedHamiltonIveyBarrier_eq_hamiltonIveyBarrier (a X : ℝ) :
    fixedHamiltonIveyBarrier a X = hamiltonIveyBarrier a⁻¹ 0 X := by
  simp only [fixedHamiltonIveyBarrier, hamiltonIveyBarrier, div_inv_eq_mul,
    mul_zero, add_zero, Real.log_one]
  rw [mul_comm X a]

theorem fixedHamiltonIveyBarrier_monotoneOn {a : ℝ} (ha : 0 < a) :
    MonotoneOn (fixedHamiltonIveyBarrier a) (Set.Ici (Real.exp 2 / a)) := by
  intro x hx y hy hxy
  have hthreshold : a⁻¹ * Real.exp 2 / (1 + 2 * a⁻¹ * 0) = Real.exp 2 / a := by
    simp only [mul_zero, add_zero, div_eq_mul_inv]
    ring
  rw [fixedHamiltonIveyBarrier_eq_hamiltonIveyBarrier,
    fixedHamiltonIveyBarrier_eq_hamiltonIveyBarrier]
  apply hamiltonIveyBarrier_monotoneOn_of_exp_two_le (inv_pos.mpr ha) (le_refl 0)
  · simpa only [hthreshold] using hx
  · simpa only [hthreshold] using hy
  · exact hxy

theorem mem_fixedHamiltonIveyRegion_of_le
    {a R₀ ν₀ R₁ ν₁ : ℝ} (ha : 0 < a)
    (hR : R₀ ≤ R₁) (hν : ν₀ ≤ ν₁) (hR₁ : 0 ≤ R₁)
    (hmem : (R₀, ν₀) ∈ fixedHamiltonIveyRegion a) :
    (R₁, ν₁) ∈ fixedHamiltonIveyRegion a := by
  change 0 ≤ ν₁ ∨ fixedHamiltonIveyBarrier a (-ν₁) ≤ R₁
  by_cases hν₁ : 0 ≤ ν₁
  · exact Or.inl hν₁
  right
  have hX₁ : 0 < -ν₁ := neg_pos.mpr (lt_of_not_ge hν₁)
  have hXX : -ν₁ ≤ -ν₀ := neg_le_neg hν
  have hbar₀ : fixedHamiltonIveyBarrier a (-ν₀) ≤ R₀ := by
    rcases hmem with hnonneg | hbar
    · exact False.elim (hν₁ (hnonneg.trans hν))
    · exact hbar
  by_cases hbar₁ : fixedHamiltonIveyBarrier a (-ν₁) ≤ 0
  · exact hbar₁.trans hR₁
  have hpos : 0 < fixedHamiltonIveyBarrier a (-ν₁) := lt_of_not_ge hbar₁
  have hlog : 3 < Real.log (a * (-ν₁)) := by
    have h := (mul_pos_iff_of_pos_left hX₁).mp hpos
    linarith
  have hthreshold : Real.exp 2 / a ≤ -ν₁ := by
    rw [div_le_iff₀ ha]
    rw [mul_comm (-ν₁) a]
    exact (Real.le_log_iff_exp_le (mul_pos ha hX₁)).mp (by linarith)
  exact ((fixedHamiltonIveyBarrier_monotoneOn ha) hthreshold
    (hthreshold.trans hXX) hXX).trans (hbar₀.trans hR)

theorem mem_fixedHamiltonIveyRegion_and_scalar_lower_bound_of_le
    {a L R₀ ν₀ R₁ ν₁ : ℝ} (ha : 0 < a)
    (hR : R₀ ≤ R₁) (hν : ν₀ ≤ ν₁) (hR₁ : 0 ≤ R₁)
    (hmem : (R₀, ν₀) ∈ fixedHamiltonIveyRegion a) (hL : L ≤ R₀) :
    (R₁, ν₁) ∈ fixedHamiltonIveyRegion a ∧ L ≤ R₁ :=
  ⟨mem_fixedHamiltonIveyRegion_of_le ha hR hν hR₁ hmem, hL.trans hR⟩

theorem fixedHamiltonIveyBarrier_scale {c : ℝ} (hc : 0 < c) (a X : ℝ) :
    fixedHamiltonIveyBarrier (c * a) (X / c) = fixedHamiltonIveyBarrier a X / c := by
  have harg : (c * a) * (X / c) = a * X := by field_simp [hc.ne']
  simp only [fixedHamiltonIveyBarrier, harg]
  ring

theorem mem_fixedHamiltonIveyRegion_scale_iff
    {c : ℝ} (hc : 0 < c) (a R ν : ℝ) :
    (R / c, ν / c) ∈ fixedHamiltonIveyRegion (c * a) ↔
      (R, ν) ∈ fixedHamiltonIveyRegion a := by
  change (0 ≤ ν / c ∨ fixedHamiltonIveyBarrier (c * a) (-(ν / c)) ≤ R / c) ↔ _
  rw [← neg_div, fixedHamiltonIveyBarrier_scale hc]
  rw [div_le_div_iff_of_pos_right hc, le_div_iff₀ hc, zero_mul]
  rfl

theorem two_mul_hamiltonIveyBarrier_eq_fixedHamiltonIveyBarrier
    {K t X : ℝ} (hK : 0 < K) (ht : 0 ≤ t) (hX : 0 < X) :
    2 * hamiltonIveyBarrier K t (X / 2) =
      fixedHamiltonIveyBarrier ((2 * K)⁻¹ + t) X := by
  have hD : 0 < 1 + 2 * K * t := by positivity
  have harg : (X / 2 / K) * (1 + 2 * K * t) = ((2 * K)⁻¹ + t) * X := by
    field_simp [hK.ne']
  unfold hamiltonIveyBarrier fixedHamiltonIveyBarrier
  rw [← Real.log_mul (by positivity : X / 2 / K ≠ 0) hD.ne', harg]
  ring

end DifferentialGeometry.Geometry.Curvature

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Geometry.Curvature

theorem mem_fixedHamiltonIveyRegion_of_tendsto
    {ι : Type*} {l : Filter ι} [NeBot l] {a R ν : ι → ℝ} {a₀ R₀ ν₀ : ℝ}
    (ha₀ : 0 < a₀) (ha : Tendsto a l (𝓝 a₀)) (hR : Tendsto R l (𝓝 R₀))
    (hν : Tendsto ν l (𝓝 ν₀))
    (hregion : ∀ᶠ i in l, (R i, ν i) ∈ fixedHamiltonIveyRegion (a i)) :
    (R₀, ν₀) ∈ fixedHamiltonIveyRegion a₀ := by
  by_cases hnonneg : 0 ≤ ν₀
  · exact Or.inl hnonneg
  have hnegative : ν₀ < 0 := lt_of_not_ge hnonneg
  have harg : a₀ * (-ν₀) ≠ 0 := (mul_pos ha₀ (neg_pos.mpr hnegative)).ne'
  have hbar : Tendsto (fun i => fixedHamiltonIveyBarrier (a i) (-(ν i))) l
      (𝓝 (fixedHamiltonIveyBarrier a₀ (-ν₀))) :=
    hν.neg.mul (((ha.mul hν.neg).log harg).sub_const 3)
  apply Or.inr
  apply le_of_tendsto_of_tendsto hbar hR
  filter_upwards [hregion, hν.eventually_lt_const hnegative] with i hi hni
  rcases hi with hpos | hbound
  · exact False.elim ((not_le_of_gt hni) hpos)
  · exact hbound

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

theorem neg_le_max_of_mem_fixedHamiltonIveyRegion
    {a₀ a R ν B : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (h : (R, ν) ∈ fixedHamiltonIveyRegion a) (hR : R ≤ B) :
    -ν ≤ max B (Real.exp 4 / a₀) := by
  by_cases hsmall : -ν ≤ Real.exp 4 / a₀
  · exact hsmall.trans (le_max_right _ _)
  have hlarge : Real.exp 4 / a₀ < -ν := lt_of_not_ge hsmall
  have hX : 0 < -ν := (div_pos (Real.exp_pos 4) ha₀).trans hlarge
  have hbar : fixedHamiltonIveyBarrier a (-ν) ≤ R := by
    rcases h with h | h
    · exact (not_lt_of_ge h (neg_pos.mp hX)).elim
    · exact h
  have hexp : Real.exp 4 ≤ a * (-ν) := by
    have hmul := (div_lt_iff₀ ha₀).mp hlarge
    have hm := mul_le_mul_of_nonneg_right ha hX.le
    nlinarith
  have hlog : 4 ≤ Real.log (a * (-ν)) :=
    (Real.le_log_iff_exp_le (mul_pos (ha₀.trans_le ha) hX)).mpr hexp
  have hlin : -ν ≤ fixedHamiltonIveyBarrier a (-ν) := by
    dsimp only [fixedHamiltonIveyBarrier]
    nlinarith
  exact (hlin.trans (hbar.trans hR)).trans (le_max_left _ _)

theorem fixedHamiltonIveyRegion_antitoneOn :
    AntitoneOn fixedHamiltonIveyRegion (Set.Ioi (0 : ℝ)) := by
  intro a ha b _ hab p hp
  rcases le_or_gt 0 p.2 with hν | hν
  · exact Or.inl hν
  have hbar : fixedHamiltonIveyBarrier b (-p.2) ≤ p.1 := by
    rcases hp with hn | hb
    · exact (not_le.mpr hν hn).elim
    · exact hb
  apply Or.inr
  apply le_trans _ hbar
  unfold fixedHamiltonIveyBarrier
  apply mul_le_mul_of_nonneg_left _ (neg_pos.mpr hν).le
  apply sub_le_sub_right
  exact Real.log_le_log (mul_pos ha (neg_pos.mpr hν))
    (mul_le_mul_of_nonneg_right hab (neg_pos.mpr hν).le)

noncomputable def hamiltonIveyPinchingBound (K s : Real) : Real :=
  sInf {y : Real | ∃ d : Real, 0 < d ∧ y = d * max s 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹)}

private theorem bddBelow_hamiltonIveyPinchingSet {K : Real} (hK : 0 ≤ K) (s : Real) :
    BddBelow {y : Real |
      ∃ d : Real, 0 < d ∧ y = d * max s 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹)} := by
  refine ⟨0, ?_⟩
  rintro y ⟨d, hd, rfl⟩
  have h1 : 0 ≤ d * max s 0 := mul_nonneg (le_of_lt hd) (le_max_right s 0)
  have h2 : 0 ≤ 2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
    mul_nonneg (mul_nonneg (by linarith) hK) (le_of_lt (Real.exp_pos _))
  linarith

private theorem nonempty_hamiltonIveyPinchingSet (K s : Real) :
    {y : Real |
      ∃ d : Real, 0 < d ∧ y = d * max s 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹)}.Nonempty :=
  ⟨1 * max s 0 + 2 * 1 * K * Real.exp (2 + (2 * 1)⁻¹), 1, one_pos, rfl⟩

theorem hamiltonIveyPinchingBound_nonneg {K : Real} (hK : 0 ≤ K) (s : Real) :
    0 ≤ hamiltonIveyPinchingBound K s := by
  refine le_csInf (nonempty_hamiltonIveyPinchingSet K s) ?_
  rintro y ⟨d, hd, rfl⟩
  have h1 : 0 ≤ d * max s 0 := mul_nonneg (le_of_lt hd) (le_max_right s 0)
  have h2 : 0 ≤ 2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
    mul_nonneg (mul_nonneg (by linarith) hK) (le_of_lt (Real.exp_pos _))
  linarith

theorem hamiltonIveyPinchingBound_monotone {K : Real} (hK : 0 ≤ K) :
    Monotone (hamiltonIveyPinchingBound K) := by
  intro s1 s2 h12
  refine le_csInf (nonempty_hamiltonIveyPinchingSet K s2) ?_
  rintro y ⟨d, hd, rfl⟩
  have hle : hamiltonIveyPinchingBound K s1 ≤
      d * max s1 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
    csInf_le (bddBelow_hamiltonIveyPinchingSet hK s1) ⟨d, hd, rfl⟩
  have hmax : max s1 0 ≤ max s2 0 := max_le_max h12 (le_refl 0)
  nlinarith [hle, hmax, hd]

theorem hamiltonIveyPinchingBound_le_affine {K : Real} (hK : 0 ≤ K) {d : Real} (hd : 0 < d)
    {s : Real} (hs : 0 ≤ s) :
    hamiltonIveyPinchingBound K s ≤ d * s + 2 * d * K * Real.exp (2 + (2 * d)⁻¹) := by
  have h : hamiltonIveyPinchingBound K s ≤
      d * max s 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
    csInf_le (bddBelow_hamiltonIveyPinchingSet hK s) ⟨d, hd, rfl⟩
  rwa [max_eq_left hs] at h

theorem hamiltonIveyPinchingBound_le_of_nonpos {K : Real} (hK : 0 ≤ K) {s : Real} (hs : s ≤ 0) :
    hamiltonIveyPinchingBound K s ≤ K * Real.exp 3 := by
  have h : hamiltonIveyPinchingBound K s ≤
      1 / 2 * max s 0 + 2 * (1 / 2) * K * Real.exp (2 + (2 * (1 / 2 : Real))⁻¹) :=
    csInf_le (bddBelow_hamiltonIveyPinchingSet hK s) ⟨1 / 2, by norm_num, rfl⟩
  have heq : 2 * (1 / 2 : Real) * K * Real.exp (2 + (2 * (1 / 2 : Real))⁻¹) = K * Real.exp 3 := by
    norm_num
  rw [max_eq_right hs, heq] at h
  linarith

theorem hamiltonIveyPinchingBound_quotient_tendsto {K : Real} (hK : 0 ≤ K) :
    Tendsto (fun s : Real => hamiltonIveyPinchingBound K s / s) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  have hd : (0 : Real) < eps / 4 := by linarith
  obtain ⟨C, hC, hCle⟩ : ∃ C : Real, 0 ≤ C ∧ ∀ s : Real, 0 ≤ s →
      hamiltonIveyPinchingBound K s ≤ eps / 4 * s + C :=
    ⟨2 * (eps / 4) * K * Real.exp (2 + (2 * (eps / 4))⁻¹),
      mul_nonneg (mul_nonneg (by linarith) hK) (le_of_lt (Real.exp_pos _)),
      fun s hs => hamiltonIveyPinchingBound_le_affine hK hd hs⟩
  refine ⟨max 1 (4 * C / eps), ?_⟩
  intro s hs
  have hs1 : (1 : Real) ≤ s := le_trans (le_max_left _ _) hs
  have hspos : (0 : Real) < s := lt_of_lt_of_le zero_lt_one hs1
  have hsC : 4 * C / eps ≤ s := le_trans (le_max_right _ _) hs
  rw [div_le_iff₀ heps] at hsC
  have hCs : C / s ≤ eps / 4 := by
    rw [div_le_div_iff₀ hspos (by norm_num : (0 : Real) < 4)]
    linarith
  have hnn := hamiltonIveyPinchingBound_nonneg hK s
  have hdiv : hamiltonIveyPinchingBound K s / s ≤ eps / 4 + C / s := by
    rw [div_le_iff₀ hspos]
    have hexp : (eps / 4 + C / s) * s = eps / 4 * s + C := by
      field_simp
    rw [hexp]
    exact hCle s (le_of_lt hspos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnn (le_of_lt hspos))]
  linarith

private theorem half_neg_le_hamiltonIveyPinchingBound_of_fixedHamiltonIveyRegion
    {a₀ a R ν : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (h : (R, ν) ∈ fixedHamiltonIveyRegion a) :
    -ν / 2 ≤ hamiltonIveyPinchingBound ((2 * a₀)⁻¹) R := by
  by_cases hν : 0 ≤ ν
  · exact (by linarith : -ν / 2 ≤ 0).trans
      (hamiltonIveyPinchingBound_nonneg (by positivity) R)
  have hX : 0 < -ν := by linarith
  have hbar : fixedHamiltonIveyBarrier a (-ν) ≤ R := h.resolve_left hν
  have hbar₀ : fixedHamiltonIveyBarrier a₀ (-ν) ≤ R := by
    apply le_trans ?_ hbar
    unfold fixedHamiltonIveyBarrier
    apply mul_le_mul_of_nonneg_left _ hX.le
    exact sub_le_sub_right (Real.log_le_log (mul_pos ha₀ hX)
      (mul_le_mul_of_nonneg_right ha hX.le)) 3
  unfold hamiltonIveyPinchingBound
  refine le_csInf ⟨1 * max R 0 + 2 * 1 * (2 * a₀)⁻¹ * Real.exp (2 + (2 * 1 : ℝ)⁻¹),
    1, one_pos, rfl⟩ ?_
  rintro y ⟨d, hd, rfl⟩
  have hK : 0 < (2 * a₀)⁻¹ := by positivity
  have hbarhalf : hamiltonIveyBarrier ((2 * a₀)⁻¹) 0 (-ν / 2) ≤ R / 2 := by
    have heq := two_mul_hamiltonIveyBarrier_eq_fixedHamiltonIveyBarrier
      (K := (2 * a₀)⁻¹) (t := 0) hK le_rfl hX
    have hparam : (2 * (2 * a₀)⁻¹)⁻¹ + 0 = a₀ := by field_simp; ring
    rw [hparam] at heq
    linarith
  have hlin := pinchHeight_le_linear_sectionalSum_of_barrier hK hd le_rfl
    (by positivity : 0 ≤ -ν / 2) hbarhalf
  have hmax : d * R ≤ d * max R 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le
  simp only [mul_zero, add_zero, div_one] at hlin
  nlinarith

theorem exists_admissiblePinchingFunction_neg_le_of_fixedHamiltonIveyRegion
    {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      ∀ a : ℝ, a₀ ≤ a → ∀ R ν : ℝ,
        (R, ν) ∈ fixedHamiltonIveyRegion a → -ν ≤ Phi R := by
  let K := (2 * a₀)⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨Phi₀, hPhi₀, hge⟩ := DifferentialGeometry.Analysis.exists_admissiblePinchingFunction_ge
    (psi := fun R => 2 * hamiltonIveyPinchingBound K R)
    (fun x _ y _ hxy => mul_le_mul_of_nonneg_left
      (hamiltonIveyPinchingBound_monotone hK.le hxy) (by norm_num))
    (fun R _ => mul_nonneg (by norm_num) (hamiltonIveyPinchingBound_nonneg hK.le R))
    (by
      have hlim := (hamiltonIveyPinchingBound_quotient_tendsto hK.le).const_mul 2
      simpa only [mul_zero, mul_div_assoc] using hlim)
  let C := 2 * K * Real.exp 3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨fun R => Phi₀ R + C, hPhi₀.add_const hC, ?_⟩
  intro a ha R ν h
  have hb := half_neg_le_hamiltonIveyPinchingBound_of_fixedHamiltonIveyRegion ha₀ ha h
  change -ν / 2 ≤ hamiltonIveyPinchingBound K R at hb
  by_cases hR : 0 ≤ R
  · have hm := hge R hR
    dsimp only
    linarith
  · have hm := hamiltonIveyPinchingBound_le_of_nonpos hK.le (le_of_not_ge hR)
    have hp := hPhi₀.pos R
    dsimp [C]
    nlinarith

end DifferentialGeometry.Geometry.Curvature
