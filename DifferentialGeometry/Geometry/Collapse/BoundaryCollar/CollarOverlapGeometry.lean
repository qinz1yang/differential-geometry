module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarHeight
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarOverlapVertical
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarVerticalAcceleration
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFirstExit
public import DifferentialGeometry.Topology.Connected.Separation
public import DifferentialGeometry.Topology.Manifold.RegularLevel.Blend

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveCollarGlobalHeight

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
  {X : Set W.Carrier}

theorem le_collarLevelBlend {η : W.Carrier → ℝ} {y : W.Carrier} (h1 : 23 / 10 ≤ η y)
    (h2 : η y ≤ 100) : η y ≤ collarLevelBlend η y := by
  rw [collarLevelBlend, innerCollarCutoff_of_ge (by norm_num) h1]
  simp only [zero_mul, add_zero]
  obtain ⟨-, ht1⟩ := innerCollarCutoff_mem (977 / 10) (978 / 10) (η y)
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h2))

private theorem collar_height_lt {x z ε a b : ℝ} (h : |x - z| < ε)
    (hε : ε ≤ 1 / 1000) (hz : z ≤ a) (hab : a + 1 / 1000 ≤ b) : x < b := by
  have hx := (abs_lt.mp h).2
  linarith only [hx, hε, hz, hab]

private theorem collar_height_gt {x z ε a b : ℝ} (h : |x - z| < ε)
    (hε : ε ≤ 1 / 1000) (hz : a ≤ z) (hab : b ≤ a - 1 / 1000) : b < x := by
  have hx := (abs_lt.mp h).1
  linarith only [hx, hε, hz, hab]

theorem CuspEmbedding.exists_global_height (e : CuspEmbedding W g K δ X) (hK : 1 ≤ K)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∃ (η G : W.Carrier → ℝ) (a : ℝ), a < 90 ∧ ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η ∧
      ContMDiff W.model 𝓘(ℝ, ℝ) ∞ G ∧
      (∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 → |η (e.toFun p) - p.2.val 0| < ε) ∧
      (∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
        99 / 100 < (show ℝ from
          mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p cuspUnitVertical)) ∧
      (∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
        ∀ u : TangentSpace W.model (e.toFun p),
          |mvfderiv W.model η (e.toFun p) u| ≤
            (1 + 1 / 200) * Real.sqrt (g.inner (e.toFun p) u u)) ∧
      (∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
        ∀ u w : TangentSpace W.model (e.toFun p),
          |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) η
              (e.toFun p) u w| ≤
            3 / 2 * Real.sqrt (g.inner (e.toFun p) u u) * Real.sqrt (g.inner (e.toFun p) w w)) ∧
      (∀ x ∈ X, G x = a) ∧
      (∀ p ∈ cuspDomain, 3 ≤ p.2.val 0 → p.2.val 0 ≤ 94 → G =ᶠ[𝓝 (e.toFun p)] η) ∧
      (∀ y, G y < 96 → mfderiv W.model 𝓘(ℝ, ℝ) G y ≠ 0) ∧
      (∀ y, G y < 97 → y ∈ e.toFun '' {q : CuspHalfSpace | q.2.val 0 < 98}) ∧
      (∀ p ∈ cuspDomain, p.2.val 0 ≤ 9299 / 100 → G (e.toFun p) ≤ 93) ∧
      (∀ p ∈ cuspDomain, p.2.val 0 < 959 / 10 → G (e.toFun p) < 96) ∧
      ∀ y, 92 ≤ G y → G y ≤ 93 →
        ∃ p ∈ cuspDomain, e.toFun p = y ∧ 9199 / 100 ≤ p.2.val 0 ∧ p.2.val 0 ≤ 9301 / 100 := by
  classical
  obtain ⟨η, F, a, har, hη, hF, hZ, hXa, hmid, hchar, hreg, -, -⟩ :=
    e.exists_innerCollar_height hK hε
  have hband (p : CuspHalfSpace) (hp : p ∈ cuspDomain) (h2 : 2 ≤ p.2.val 0)
      (h98 : p.2.val 0 ≤ 98) := by
    obtain ⟨h0, h1, h2'⟩ := hZ p hp h2 h98
    obtain ⟨hb1, hb2, hb3⟩ := e.smooth_height_differential_bounds_of_contract hδ hη hε.le hε1 hp h1
    have hz : 0 < p.2.val 0 := lt_of_lt_of_le (by norm_num) h2
    have hH := e.abs_hessian_smooth_height_le_three_halves_of_contract hK hδ hη hε.le hε1
      (by linarith only [hδ, hδ0, hε, hε1]) (by linarith only [hδ, hδ0, hε, hε1]) hp
      hz h2' (e.abs_hessian_height_le hK hδ0 (by linarith only [hδ]) hp)
    exact And.intro h0 (And.intro hb1 (And.intro hb2 (And.intro hb3 hH)))
  have hband1 (p : CuspHalfSpace) (hp : p ∈ cuspDomain) (h2 : 2 ≤ p.2.val 0)
      (h98 : p.2.val 0 ≤ 98) : |η (e.toFun p) - p.2.val 0| < ε := (hZ p hp h2 h98).1
  have hdom : ∀ {p : CuspHalfSpace} {b : ℝ}, b < cuspDepth → p.2.val 0 ≤ b → p ∈ cuspDomain :=
    fun hb hp => cusp_mem_cuspDomain_of_le hb hp
  have hmemI : ∀ {S : Set CuspHalfSpace} {p : CuspHalfSpace}, S ⊆ cuspDomain → p ∈ cuspDomain →
      (e.toFun p ∈ e.toFun '' S ↔ p ∈ S) := by
    intro S p hS hp
    constructor
    · rintro ⟨q, hq, hqp⟩
      rw [← e.injOn_cuspDomain (hS hq) hp hqp]
      exact hq
    · intro h
      exact ⟨p, h, rfl⟩
  let E1 : Set W.Carrier := e.toFun '' {q : CuspHalfSpace | q.2.val 0 < 45}
  let E2 : Set W.Carrier := e.toFun '' {q : CuspHalfSpace | q.2.val 0 < 98}
  have h45depth : (45 : ℝ) < cuspDepth := by unfold cuspDepth; norm_num
  have h50depth : (50 : ℝ) < cuspDepth := by unfold cuspDepth; norm_num
  have h98depth : (98 : ℝ) < cuspDepth := by unfold cuspDepth; norm_num
  have h979depth : (979 / 10 : ℝ) < cuspDepth := by unfold cuspDepth; norm_num
  have hE1d : {q : CuspHalfSpace | q.2.val 0 < 45} ⊆ cuspDomain := fun q hq =>
    hdom h45depth (le_of_lt hq)
  have hE2d : {q : CuspHalfSpace | q.2.val 0 < 98} ⊆ cuspDomain := fun q hq =>
    hdom h98depth (le_of_lt hq)
  let G : W.Carrier → ℝ := fun y =>
    if y ∈ E1 then F y else if y ∈ E2 then collarLevelBlend η y else 100
  have hG : G = fun y =>
      if y ∈ E1 then F y else if y ∈ E2 then collarLevelBlend η y else 100 := rfl
  have hG1 : ∀ p ∈ cuspDomain, p.2.val 0 < 45 → G (e.toFun p) = F (e.toFun p) := by
    intro p hp hz
    have : e.toFun p ∈ E1 := (hmemI hE1d hp).mpr hz
    simp only [hG, ite_eq_left this]
  have hG2 : ∀ p ∈ cuspDomain, 45 ≤ p.2.val 0 → p.2.val 0 < 98 →
      G (e.toFun p) = collarLevelBlend η (e.toFun p) := by
    intro p hp h1 h2
    have hn : e.toFun p ∉ E1 := fun h => by
      have := (hmemI hE1d hp).mp h
      change p.2.val 0 < 45 at this
      exact (not_lt_of_ge h1) this
    have : e.toFun p ∈ E2 := (hmemI hE2d hp).mpr h2
    simp only [hG, ite_eq_right hn, ite_eq_left this]
  have hG3 : ∀ y, y ∉ E2 → G y = 100 := by
    intro y hy
    have hn : y ∉ E1 := fun h => by
      obtain ⟨q, hq, rfl⟩ := h
      exact hy ⟨q, lt_trans (show q.2.val 0 < 45 from hq) (by norm_num), rfl⟩
    simp only [hG, ite_eq_right hn, ite_eq_right hy]
  have hFlow : ∀ p ∈ cuspDomain, p.2.val 0 < 50 → F (e.toFun p) ≤ 90 := by
    intro p hp hz
    rcases le_or_gt (p.2.val 0) 2 with h2 | h2
    · exact (hchar _).mpr ⟨p, hp, rfl, Or.inl h2⟩
    · rw [hmid p h2.le (le_trans hz.le (by norm_num))]
      have hηz := hband1 p hp h2.le (le_trans hz.le (by norm_num))
      exact (collar_height_lt hηz hε1 hz.le (by norm_num)).le
  have hblend_mid : ∀ p ∈ cuspDomain, 40 < p.2.val 0 → p.2.val 0 < 97 →
      collarLevelBlend η (e.toFun p) = η (e.toFun p) := by
    intro p hp h1 h2
    have hηz := hband1 p hp (le_trans (by norm_num) h1.le)
      (le_trans h2.le (by norm_num))
    exact collarLevelBlend_of_mid (collar_height_gt hηz hε1 h1.le (by norm_num)).le
      (collar_height_lt hηz hε1 h2.le (by norm_num)).le
  have hGη : ∀ p ∈ cuspDomain, 45 ≤ p.2.val 0 → p.2.val 0 < 97 →
      G (e.toFun p) = η (e.toFun p) := by
    intro p hp h1 h2
    rw [hG2 p hp h1 (lt_of_lt_of_le h2 (by norm_num)),
      hblend_mid p hp (lt_of_lt_of_le (by norm_num) h1) h2]
  have hGF : ∀ p ∈ cuspDomain, 45 ≤ p.2.val 0 → p.2.val 0 < 50 →
      G (e.toFun p) = F (e.toFun p) := by
    intro p hp h1 h2
    rw [hGη p hp h1 (lt_trans h2 (by norm_num)),
      hmid p (le_trans (by norm_num) h1) (le_trans h2.le (by norm_num))]
  let E50 : Set W.Carrier := e.toFun '' {q : CuspHalfSpace | q.2.val 0 < 50}
  have hE50o : IsOpen E50 := e.isOpen_image_height_lt h50depth.le
  have hE50d : {q : CuspHalfSpace | q.2.val 0 < 50} ⊆ cuspDomain := fun q hq =>
    hdom h50depth (le_of_lt hq)
  have hL1 : ∀ y ∈ E50, G y = F y := by
    rintro y ⟨p, hp, rfl⟩
    have hp' : p.2.val 0 < 50 := hp
    have hpd := hE50d hp
    rcases lt_or_ge (p.2.val 0) 45 with h | h
    · exact hG1 p hpd h
    · exact hGF p hpd h hp'
  let R2 : Set W.Carrier := e.toFun '' {q : CuspHalfSpace | 40 < q.2.val 0 ∧ q.2.val 0 < 98}
  have hR2d : {q : CuspHalfSpace | 40 < q.2.val 0 ∧ q.2.val 0 < 98} ⊆ cuspDomain := fun q hq =>
    hdom h98depth (le_of_lt hq.2)
  have hR2o : IsOpen R2 := by
    refine e.isOpen_image_of_pos ?_ hR2d fun q hq => lt_trans (by norm_num) hq.1
    exact (isOpen_lt continuous_const continuous_cusp_height).inter
      (isOpen_lt continuous_cusp_height continuous_const)
  have hL2 : ∀ y ∈ R2, G y = collarLevelBlend η y := by
    rintro y ⟨p, hp, rfl⟩
    have hpd := hR2d hp
    rcases lt_or_ge (p.2.val 0) 45 with h | h
    · rw [hG1 p hpd h, hblend_mid p hpd hp.1 (lt_trans h (by norm_num)),
        hmid p (le_trans (by norm_num) hp.1.le) (le_trans h.le (by norm_num))]
    · exact hG2 p hpd h hp.2
  have hR2ηo : IsOpen (R2 ∩ η ⁻¹' Ioo (23 / 10) (977 / 10)) :=
    hR2o.inter (isOpen_Ioo.preimage hη.continuous)
  have hR2ηeq : ∀ y ∈ R2 ∩ η ⁻¹' Ioo (23 / 10) (977 / 10), G y = η y := by
    rintro y ⟨hy2, hy3⟩
    rw [hL2 y hy2]
    exact collarLevelBlend_of_mid hy3.1.le hy3.2.le
  let C3 : Set W.Carrier := e.toFun '' {q : CuspHalfSpace | 0 ≤ q.2.val 0 ∧ q.2.val 0 ≤ 979 / 10}
  have hC3c : IsClosed C3 := (e.isCompact_image_band h979depth).isClosed
  have hL3 : ∀ y ∉ C3, G y = 100 := by
    intro y hy
    by_cases hy2 : y ∈ E2
    · obtain ⟨p, hp, rfl⟩ := hy2
      have hp' : p.2.val 0 < 98 := hp
      have hpd := hE2d hp
      have h979 : 979 / 10 < p.2.val 0 := lt_of_not_ge fun hle =>
        hy ⟨p, ⟨p.2.2, hle⟩, rfl⟩
      rw [hG2 p hpd (le_trans (by norm_num) h979.le) hp']
      have hηz := hband1 p hpd (le_trans (by norm_num) h979.le) hp'.le
      exact collarLevelBlend_of_high (collar_height_gt hηz hε1 h979.le (by norm_num)).le
    · exact hG3 y hy2
  have hGs : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ G := by
    intro y
    by_cases h1 : y ∈ E50
    · exact (hF y).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hE50o.mem_nhds h1) fun y' hy' => hL1 y' hy')
    by_cases h2 : y ∈ R2
    · exact ((contMDiff_collarLevelBlend hη) y).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hR2o.mem_nhds h2) fun y' hy' => hL2 y' hy')
    have h3 : y ∉ C3 := by
      rintro ⟨p, hp, rfl⟩
      rcases lt_or_ge (p.2.val 0) 50 with h | h
      · exact h1 ⟨p, h, rfl⟩
      · exact h2 ⟨p, ⟨lt_of_lt_of_le (by norm_num) h, lt_of_le_of_lt hp.2 (by norm_num)⟩, rfl⟩
    exact contMDiffAt_const.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hC3c.isOpen_compl.mem_nhds h3) fun y' hy' => hL3 y' hy')
  refine ⟨η, G, a, har, hη, hGs, fun p hp h2 h98 => hband1 p hp h2 h98,
    fun p hp h2 h98 => (hband p hp h2 h98).2.2.2.1.1, fun p hp h2 h98 => (hband p hp h2 h98).2.1,
    fun p hp h2 h98 => (hband p hp h2 h98).2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, rfl⟩ := (Set.ext_iff.mp e.boundary_image x).mpr hx
    have hd : ((t, halfZero) : CuspHalfSpace) ∈ cuspDomain := by
      change (0 : ℝ) < 100
      norm_num
    rw [hG1 _ hd (by change (0 : ℝ) < 45; norm_num)]
    exact hXa _ hx
  · intro p hp h3 h94
    have hηz := hband1 p hp (le_trans (by norm_num) h3) (le_trans h94 (by norm_num))
    rcases lt_or_ge (p.2.val 0) 50 with h | h
    · have hO : IsOpen (e.toFun '' {q : CuspHalfSpace | 2 < q.2.val 0 ∧ q.2.val 0 < 50}) := by
        refine e.isOpen_image_of_pos ?_ (fun q hq => hE50d hq.2) fun q hq =>
          lt_trans (by norm_num) hq.1
        exact (isOpen_lt continuous_const continuous_cusp_height).inter
          (isOpen_lt continuous_cusp_height continuous_const)
      refine Filter.eventuallyEq_of_mem
        (hO.mem_nhds ⟨p, ⟨lt_of_lt_of_le (by norm_num) h3, h⟩, rfl⟩) ?_
      rintro y ⟨q, hq, rfl⟩
      have hqd : q ∈ cuspDomain := hdom h50depth (le_of_lt hq.2)
      rw [hL1 _ ⟨q, hq.2, rfl⟩]
      exact hmid q hq.1.le (le_trans hq.2.le (by norm_num))
    · have hmem : e.toFun p ∈ R2 ∩ η ⁻¹' Ioo (23 / 10) (977 / 10) :=
        ⟨⟨p, ⟨lt_of_lt_of_le (by norm_num) h, lt_of_le_of_lt h94 (by norm_num)⟩, rfl⟩,
          ⟨collar_height_gt hηz hε1 h (by norm_num),
            collar_height_lt hηz hε1 h94 (by norm_num)⟩⟩
      exact Filter.eventuallyEq_of_mem (hR2ηo.mem_nhds hmem) hR2ηeq
  · intro y hy
    by_cases h1 : y ∈ E50
    · have heq : G =ᶠ[𝓝 y] F :=
        Filter.eventuallyEq_of_mem (hE50o.mem_nhds h1) fun y' hy' => hL1 y' hy'
      rw [heq.mfderiv_eq]
      obtain ⟨p, hp, rfl⟩ := h1
      exact hreg _ (hFlow p (hE50d hp) hp)
    by_cases h2 : y ∈ E2
    · obtain ⟨p, hp, rfl⟩ := h2
      have hp' : p.2.val 0 < 98 := hp
      have hpd := hE2d hp
      have h50 : 50 ≤ p.2.val 0 := le_of_not_gt fun hlt => h1 ⟨p, hlt, rfl⟩
      have hb := hband p hpd (le_trans (by norm_num) h50) hp'.le
      have hηz := hband1 p hpd (le_trans (by norm_num) h50) hp'.le
      have hGp := hG2 p hpd (le_trans (by norm_num) h50) hp'
      rcases lt_or_ge (η (e.toFun p)) (977 / 10) with hlt | hge
      · have hmem : e.toFun p ∈ R2 ∩ η ⁻¹' Ioo (23 / 10) (977 / 10) :=
          ⟨⟨p, ⟨lt_of_lt_of_le (by norm_num) h50, hp'⟩, rfl⟩,
            ⟨collar_height_gt hηz hε1 h50 (by norm_num), hlt⟩⟩
        have heq : G =ᶠ[𝓝 (e.toFun p)] η :=
          Filter.eventuallyEq_of_mem (hR2ηo.mem_nhds hmem) hR2ηeq
        rw [heq.mfderiv_eq]
        intro h0
        obtain ⟨u, hu, -⟩ := hb.2.2.1
        have h := congrArg (fun L : TangentSpace W.model (e.toFun p) →L[ℝ]
          TangentSpace 𝓘(ℝ, ℝ) (G (e.toFun p)) => L u) h0
        have : mvfderiv W.model η (e.toFun p) u = 0 := h
        exact (ne_of_gt hu) this
      · exfalso
        have hle := le_collarLevelBlend (η := η) (y := e.toFun p)
          (le_trans (by norm_num) hge) (collar_height_lt hηz hε1 hp'.le (by norm_num)).le
        rw [← hGp] at hle
        exact (not_lt_of_ge (le_trans (by norm_num : (96 : ℝ) ≤ 977 / 10)
          (le_trans hge hle))) hy
    · exfalso
      rw [hG3 y h2] at hy
      exact (not_lt_of_ge (by norm_num : (96 : ℝ) ≤ 100)) hy
  · intro y hy
    by_contra h2
    rw [hG3 y h2] at hy
    exact (not_lt_of_ge (by norm_num : (97 : ℝ) ≤ 100)) hy
  · intro p hp hz
    rcases lt_or_ge (p.2.val 0) 45 with h | h
    · rw [hG1 p hp h]
      exact le_trans (hFlow p hp (lt_trans h (by norm_num))) (by norm_num)
    · have hηz := hband1 p hp (le_trans (by norm_num) h) (le_trans hz (by norm_num))
      rw [hGη p hp h (lt_of_le_of_lt hz (by norm_num))]
      exact (collar_height_lt hηz hε1 hz (by norm_num)).le
  · intro p hp hz
    rcases lt_or_ge (p.2.val 0) 45 with h | h
    · rw [hG1 p hp h]
      exact lt_of_le_of_lt (hFlow p hp (lt_trans h (by norm_num))) (by norm_num)
    · have hηz := hband1 p hp (le_trans (by norm_num) h) (le_trans hz.le (by norm_num))
      rw [hGη p hp h (lt_trans hz (by norm_num))]
      exact collar_height_lt hηz hε1 hz.le (by norm_num)
  · intro y hy1 hy2
    by_cases hE : y ∈ E2
    · obtain ⟨p, hp, rfl⟩ := hE
      have hp' : p.2.val 0 < 98 := hp
      have hpd := hE2d hp
      rcases lt_or_ge (p.2.val 0) 45 with h | h
      · rw [hG1 p hpd h] at hy1
        exfalso
        exact (not_le_of_gt (lt_of_le_of_lt
          (hFlow p hpd (lt_trans h (by norm_num))) (by norm_num))) hy1
      · have hηz := hband1 p hpd (le_trans (by norm_num) h) hp'.le
        rw [hG2 p hpd h hp'] at hy1 hy2
        rcases le_or_gt (η (e.toFun p)) (977 / 10) with hle | hgt
        · rw [collarLevelBlend_of_mid (collar_height_gt hηz hε1 h (by norm_num)).le hle]
            at hy1 hy2
          have hzη : |p.2.val 0 - η (e.toFun p)| < ε := by
            rw [abs_sub_comm]
            exact hηz
          exact ⟨p, hpd, rfl, (collar_height_gt hzη hε1 hy1 (by norm_num)).le,
            (collar_height_lt hzη hε1 hy2 (by norm_num)).le⟩
        · exfalso
          have hle := le_collarLevelBlend (η := η) (y := e.toFun p)
            (le_trans (by norm_num) hgt.le) (collar_height_lt hηz hε1 hp'.le (by norm_num)).le
          exact (not_le_of_gt (lt_of_lt_of_le
            (lt_trans (by norm_num : (93 : ℝ) < 977 / 10) hgt) hle)) hy2
    · rw [hG3 y hE] at hy1 hy2
      exfalso
      exact (not_le_of_gt (by norm_num : (93 : ℝ) < 100)) hy2

end DifferentialGeometry.Geometry.Collapse
end
end
end MoveCollarGlobalHeight

section MoveCollarOverlapCover

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}

theorem cusp_eq_lift (q : CuspHalfSpace) : q = (q.1, halfSpaceOneLift (q.2.val 0)) := by
  refine Prod.ext rfl ?_
  change q.2 = halfSpaceOneLift (q.2.1 0)
  rw [DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_val_zero_self]

theorem NearlyCuspidalBoundary.vertical_antitone (B : NearlyCuspidalBoundary W g K δ)
    {i j : Fin B.count} (hij : i ≠ j) (hK : 1 ≤ K) (hδ : δ ≤ 1 / 1000) {η : W.Carrier → ℝ}
    (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η) {ε : ℝ} (hε1 : ε ≤ 1 / 1000)
    (hηz : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      |η ((B.collar j).toFun p) - p.2.val 0| < ε)
    (hηv : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      99 / 100 < (show ℝ from
        mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ (B.collar j).toFun) p cuspUnitVertical))
    (hdη : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      ∀ u : TangentSpace W.model ((B.collar j).toFun p),
        |mvfderiv W.model η ((B.collar j).toFun p) u| ≤
          (1 + 1 / 200) * Real.sqrt (g.inner ((B.collar j).toFun p) u u))
    (hH : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      ∀ u w : TangentSpace W.model ((B.collar j).toFun p),
        |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) η
            ((B.collar j).toFun p) u w| ≤
          3 / 2 * Real.sqrt (g.inner ((B.collar j).toFun p) u u) *
            Real.sqrt (g.inner ((B.collar j).toFun p) w w))
    (t : Topology.Torus) {s₁ s₂ : ℝ} (hs₁ : 3 ≤ s₁) (hs₂ : s₂ ≤ 975 / 10)
    (hin : ∀ s ∈ Ioo s₁ s₂, (B.collar i).toFun (t, halfSpaceOneLift s) ∈
      (B.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 97}) :
    AntitoneOn (fun s => η ((B.collar i).toFun (t, halfSpaceOneLift s)) + 7 / 10 * s)
      (Icc s₁ s₂) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₂) ?_ ?_ ?_
  · refine ContinuousOn.add (fun s hs => ?_) (continuousOn_const.mul continuousOn_id)
    exact (hη.continuous.continuousAt.comp ((B.collar i).continuousAt_vertical t
      (by linarith [hs.1]) (by unfold cuspDepth; linarith [hs.2]))).continuousWithinAt
  · rw [interior_Icc]
    intro s hs
    have hv := (B.collar i).hasDerivAt_vertical (f := η) (x := t) (s := s) (by linarith [hs.1])
      (by unfold cuspDepth; linarith [hs.2]) ((hη _).mdifferentiableAt (by simp))
    exact (hv.differentiableAt.add
      ((hasDerivAt_id s).const_mul (7 / 10)).differentiableAt).differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    have hv := (B.collar i).hasDerivAt_vertical (f := η) (x := t) (s := s) (by linarith [hs.1])
      (by unfold cuspDepth; linarith [hs.2]) ((hη _).mdifferentiableAt (by simp))
    set Ds : ℝ := (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ (B.collar i).toFun)
      (t, halfSpaceOneLift s) cuspUnitVertical) with hDs
    have hd : HasDerivAt (fun s => η ((B.collar i).toFun (t, halfSpaceOneLift s)) + 7 / 10 * s)
        (Ds + 7 / 10 * 1) s := hv.add ((hasDerivAt_id s).const_mul (7 / 10))
    rw [hd.deriv]
    obtain ⟨q, hq, hqx⟩ := hin s hs
    have hq' : q.2.val 0 < 97 := hq
    have hx : (B.collar i).toFun (t, halfSpaceOneLift s) =
        (B.collar j).toFun (q.1, halfSpaceOneLift (q.2.val 0)) := by
      rw [← cusp_eq_lift, hqx]
    have hB := B.vertical_transversal hij hK hδ hη hε1 hηz hηv hdη hH (by linarith [hs.1])
      (by linarith [hs.2]) q.2.2 hq'.le hx
    have hB' : Ds ≤ -7 / 10 := hB
    linarith

theorem NearlyCuspidalBoundary.vertical_propagate (B : NearlyCuspidalBoundary W g K δ)
    {i j : Fin B.count} (hij : i ≠ j) (hK : 1 ≤ K) (hδ : δ ≤ 1 / 1000) {η : W.Carrier → ℝ}
    (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η) {ε : ℝ} (hε1 : ε ≤ 1 / 1000)
    (hηz : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      |η ((B.collar j).toFun p) - p.2.val 0| < ε)
    (hηv : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      99 / 100 < (show ℝ from
        mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ (B.collar j).toFun) p cuspUnitVertical))
    (hdη : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      ∀ u : TangentSpace W.model ((B.collar j).toFun p),
        |mvfderiv W.model η ((B.collar j).toFun p) u| ≤
          (1 + 1 / 200) * Real.sqrt (g.inner ((B.collar j).toFun p) u u))
    (hH : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      ∀ u w : TangentSpace W.model ((B.collar j).toFun p),
        |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) η
            ((B.collar j).toFun p) u w| ≤
          3 / 2 * Real.sqrt (g.inner ((B.collar j).toFun p) u u) *
            Real.sqrt (g.inner ((B.collar j).toFun p) w w))
    (t : Topology.Torus) {s₁ : ℝ} (hs₁3 : 3 ≤ s₁) (hs₁ : s₁ ≤ 975 / 10) {q₁ : CuspHalfSpace}
    (hq₁ : q₁ ∈ cuspDomain) (hq₁z : q₁.2.val 0 ≤ 96)
    (hx₁ : (B.collar i).toFun (t, halfSpaceOneLift s₁) = (B.collar j).toFun q₁) :
    ∀ s ∈ Icc s₁ (975 / 10), (B.collar i).toFun (t, halfSpaceOneLift s) ∈
        (B.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 193 / 2} ∧
      η ((B.collar i).toFun (t, halfSpaceOneLift s)) ≤
        η ((B.collar i).toFun (t, halfSpaceOneLift s₁)) - 7 / 10 * (s - s₁) := by
  have hδ0 : 0 ≤ δ := (B.collar i).delta_nonneg
  obtain ⟨hs1, hs2⟩ := sqrt_one_sub_add_bounds hδ
  set ei := B.collar i with hei
  set ej := B.collar j with hej
  set x : ℝ → W.Carrier := fun s => ei.toFun (t, halfSpaceOneLift s) with hxdef
  set U' : Set W.Carrier := ej.toFun '' {q : CuspHalfSpace | q.2.val 0 < 193 / 2} with hU'
  have hU'o : IsOpen U' := ej.isOpen_image_height_lt (by unfold cuspDepth; norm_num)
  have hxc : ∀ s ∈ Icc s₁ (975 / 10), ContinuousAt x s := fun s hs =>
    ei.continuousAt_vertical t (by linarith only [hs.1, hs₁3]) (by unfold cuspDepth; linarith only [hs.2])
  have hq₁low : 239 / 100 ≤ q₁.2.val 0 := by
    have hx₁' : ei.toFun (t, halfSpaceOneLift s₁) =
        ej.toFun (q₁.1, halfSpaceOneLift (q₁.2.val 0)) := by rw [← cusp_eq_lift]; exact hx₁
    have h1 := B.height_lower_of_mem_two_collars hij (by linarith only [hs₁3]) (by linarith only [hs₁]) q₁.2.2
      hq₁ hx₁'
    have hs19 : (0 : ℝ) ≤ 999 / 10 - s₁ := by linarith only [hs₁]
    have h2 := mul_le_mul_of_nonneg_right hs1 hs19
    have h3 := mul_le_mul_of_nonneg_right hs2 q₁.2.2
    nlinarith only [h1, h2, h3, q₁.2.2, hs₁, hs₁3]
  have hηx₁ : η (x s₁) ≤ q₁.2.val 0 + ε := by
    have h := hηz q₁ hq₁ (by linarith only [hq₁low]) (by linarith only [hq₁z])
    change η (ei.toFun (t, halfSpaceOneLift s₁)) ≤ _
    rw [hx₁]
    linarith only [(abs_lt.mp h).2]
  have hU'sub : ∀ s, x s ∈ U' → x s ∈ ej.toFun '' {q : CuspHalfSpace | q.2.val 0 < 97} := by
    rintro s ⟨q, hq, hqx⟩
    exact ⟨q, lt_trans (show q.2.val 0 < 193 / 2 from hq) (by norm_num), hqx⟩
  set T : Set ℝ := Icc s₁ (975 / 10) ∩ x ⁻¹' U'ᶜ with hT
  have hTc : IsClosed T := (ContinuousOn.preimage_isClosed_of_isClosed
    (fun s hs => (hxc s hs).continuousWithinAt) isClosed_Icc hU'o.isClosed_compl)
  have hTe : T = ∅ := by
    by_contra hne
    obtain ⟨τ₀, hτ₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hbdd : BddBelow T := ⟨s₁, fun s hs => hs.1.1⟩
    set τ : ℝ := sInf T with hτ
    have hτT : τ ∈ T := hTc.csInf_mem ⟨τ₀, hτ₀⟩ hbdd
    have hx₁U : x s₁ ∈ U' := ⟨q₁, show q₁.2.val 0 < 193 / 2 by linarith only [hq₁z], hx₁.symm⟩
    have hτpos : s₁ < τ := by
      rcases hτT.1.1.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have := hτT.2
        rw [← heq] at this
        exact this hx₁U
    have hbefore : ∀ s, s₁ ≤ s → s < τ → x s ∈ U' := by
      intro s h0 hlt
      by_contra hnot
      have hmem : s ∈ T := ⟨⟨h0, by linarith only [hlt, hτT.1.2]⟩, hnot⟩
      exact absurd (csInf_le hbdd hmem) (not_le.mpr hlt)
    have hanti := B.vertical_antitone hij hK hδ hη hε1 hηz hηv hdη hH t hs₁3 hτT.1.2
      (fun s hs => hU'sub s (hbefore s hs.1.le hs.2))
    have hdropτ := hanti ⟨le_rfl, hτpos.le⟩ ⟨hτpos.le, le_rfl⟩ hτpos.le
    simp only at hdropτ
    have hcl : x τ ∈ closure U' := by
      have htend : Tendsto x (𝓝[<] τ) (𝓝 (x τ)) :=
        ((hxc τ hτT.1).tendsto).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hτpos] with s hs
      exact hbefore s hs.1.le hs.2
    have hfr : x τ ∈ frontier U' := ⟨hcl, by rw [hU'o.interior_eq]; exact hτT.2⟩
    rw [ej.frontier_image_height_lt (by norm_num) (by unfold cuspDepth; norm_num)] at hfr
    obtain ⟨qτ, hqτ, hqτx⟩ := hfr
    have hqτ' : qτ.2.val 0 = 193 / 2 := hqτ
    have hqτd : qτ ∈ cuspDomain := by
      change qτ.2.val 0 < cuspDepth
      rw [hqτ']
      unfold cuspDepth
      norm_num
    have hητ := hηz qτ hqτd (by rw [hqτ']; norm_num) (by rw [hqτ']; norm_num)
    rw [hqτ', hqτx] at hητ
    have := (abs_lt.mp hητ).1
    have h7 : 0 ≤ 7 / 10 * (τ - s₁) := by linarith only [hτpos]
    change η (x τ) + 7 / 10 * τ ≤ η (x s₁) + 7 / 10 * s₁ at hdropτ
    linarith only [hdropτ, this, hηx₁, hq₁z, h7, hε1]
  have hall : ∀ s ∈ Icc s₁ (975 / 10), x s ∈ U' := by
    intro s hs
    by_contra hnot
    have hmem : s ∈ T := ⟨hs, hnot⟩
    rw [hTe] at hmem
    exact hmem
  intro s hs
  refine ⟨hall s hs, ?_⟩
  have hanti := B.vertical_antitone hij hK hδ hη hε1 hηz hηv hdη hH t hs₁3 (le_refl (975 / 10))
    (fun s hs' => hU'sub s (hall s ⟨hs'.1.le, hs'.2.le⟩))
  have h := hanti ⟨le_rfl, hs₁⟩ hs hs.1
  simp only at h
  linarith only [h]

theorem NearlyCuspidalBoundary.level_spread (B : NearlyCuspidalBoundary W g K δ)
    (i j : Fin B.count) (hδ : δ ≤ 1 / 1000) {H : ℝ} (hH0 : 0 ≤ H) (hH : H < cuspDepth)
    (t t₀ : Topology.Torus) {q : CuspHalfSpace} (hqz : q.2.val 0 ≤ 97)
    (hq : (B.collar i).toFun (t₀, halfSpaceOneLift H) = (B.collar j).toFun q) :
    ∃ q' ∈ cuspDomain, (B.collar j).toFun q' = (B.collar i).toFun (t, halfSpaceOneLift H) ∧
      |q'.2.val 0 - q.2.val 0| < 1 / 100 := by
  have hδ0 : 0 ≤ δ := (B.collar i).delta_nonneg
  obtain ⟨hs1, hs2⟩ := sqrt_one_sub_add_bounds hδ
  have hd₀ : ((t₀, halfSpaceOneLift H) : CuspHalfSpace) ∈ cuspDomain :=
    cusp_lift_mem_cuspDomain t₀ hH0 hH
  have hd : ((t, halfSpaceOneLift H) : CuspHalfSpace) ∈ cuspDomain :=
    cusp_lift_mem_cuspDomain t hH0 hH
  have hdist : riemannianEDistOf g ((B.collar j).toFun q)
      ((B.collar i).toFun (t, halfSpaceOneLift H)) <
      ENNReal.ofReal (Real.sqrt (1 - δ) * ((1 / 100) / 2)) := by
    rw [← hq]
    have h1 := (B.collar i).riemannianEDistOf_le_of_min_height hd₀ hd
    rw [cusp_height_lift t₀ hH0, sub_self, zero_pow (by norm_num), zero_add, min_self] at h1
    have hT := B.torus_riemannianEDistOf_le_two_mul (by linarith only [hδ]) i t₀ t
    have hT' : (riemannianEDistOf (B.collar i).cusp.torusMetric t₀ t).toReal ≤ 2 * δ :=
      ENNReal.toReal_le_of_le_ofReal (by linarith only [hδ0]) hT
    have hT0 : 0 ≤ (riemannianEDistOf (B.collar i).cusp.torusMetric t₀ t).toReal :=
      ENNReal.toReal_nonneg
    have hexp : Real.exp (-H) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hH0])
    have hexp0 : 0 < Real.exp (-H) := Real.exp_pos _
    refine h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
    rw [Real.sqrt_lt' (by positivity)]
    have h2 : (riemannianEDistOf (B.collar i).cusp.torusMetric t₀ t).toReal ^ 2 ≤ (2 * δ) ^ 2 :=
      pow_le_pow_left₀ hT0 hT' 2
    have hA : Real.exp (-H) * (riemannianEDistOf (B.collar i).cusp.torusMetric t₀ t).toReal ^ 2 ≤
        (2 * δ) ^ 2 := by
      calc Real.exp (-H) * (riemannianEDistOf (B.collar i).cusp.torusMetric t₀ t).toReal ^ 2
          ≤ 1 * (2 * δ) ^ 2 := mul_le_mul hexp h2 (sq_nonneg _) zero_le_one
        _ = (2 * δ) ^ 2 := one_mul _
    have hA' : (1 + δ) * (Real.exp (-H) *
        (riemannianEDistOf (B.collar i).cusp.torusMetric t₀ t).toReal ^ 2) ≤
        (1 + δ) * (2 * δ) ^ 2 :=
      mul_le_mul_of_nonneg_left hA (by linarith only [hδ0])
    have hB : (999 / 1000 * (1 / 100 / 2)) ^ 2 ≤ (Real.sqrt (1 - δ) * (1 / 100 / 2)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (mul_le_mul_of_nonneg_right hs1 (by norm_num)) 2
    have hC : (1 + δ) * (2 * δ) ^ 2 < (999 / 1000 * (1 / 100 / 2)) ^ 2 := by nlinarith only [hδ, hδ0]
    linarith only [hA', hB, hC]
  exact (B.collar j).exists_preimage_of_riemannianEDistOf_lt
    (by unfold cuspDepth; linarith) hdist

theorem NearlyCuspidalBoundary.overlap_levels (B : NearlyCuspidalBoundary W g K δ)
    {i j : Fin B.count} (hij : i ≠ j) (hK : 1 ≤ K) (hδ : δ ≤ 1 / 1000) {η : W.Carrier → ℝ}
    (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η) {ε : ℝ} (hε1 : ε ≤ 1 / 1000)
    (hηz : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      |η ((B.collar j).toFun p) - p.2.val 0| < ε)
    (hηv : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      99 / 100 < (show ℝ from
        mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ (B.collar j).toFun) p cuspUnitVertical))
    (hdη : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      ∀ u : TangentSpace W.model ((B.collar j).toFun p),
        |mvfderiv W.model η ((B.collar j).toFun p) u| ≤
          (1 + 1 / 200) * Real.sqrt (g.inner ((B.collar j).toFun p) u u))
    (hH : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      ∀ u w : TangentSpace W.model ((B.collar j).toFun p),
        |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) η
            ((B.collar j).toFun p) u w| ≤
          3 / 2 * Real.sqrt (g.inner ((B.collar j).toFun p) u u) *
            Real.sqrt (g.inner ((B.collar j).toFun p) w w))
    {pi pj : CuspHalfSpace} (hpj : pj ∈ cuspDomain) (hpiz : pi.2.val 0 < 92)
    (hpjz : pj.2.val 0 < 92) (hp : (B.collar i).toFun pi = (B.collar j).toFun pj)
    (t : Topology.Torus) {H : ℝ} (hH1 : 919 / 10 ≤ H) (hH2 : H ≤ 975 / 10) :
    ∃ q ∈ cuspDomain, (B.collar j).toFun q = (B.collar i).toFun (t, halfSpaceOneLift H) ∧
      q.2.val 0 < 923 / 10 := by
  have hδ0 : 0 ≤ δ := (B.collar i).delta_nonneg
  obtain ⟨hs1, hs2⟩ := sqrt_one_sub_add_bounds hδ
  set a : ℝ := pi.2.val 0 with ha
  set b : ℝ := pj.2.val 0 with hb
  set t₀ : Topology.Torus := pi.1 with ht₀
  have hpi' : pi = (t₀, halfSpaceOneLift a) := cusp_eq_lift pi
  have hy₀ : (B.collar i).toFun (t₀, halfSpaceOneLift a) =
      (B.collar j).toFun (pj.1, halfSpaceOneLift b) := by
    rw [← hpi', hp, ← cusp_eq_lift]
  have hb0 : 0 ≤ b := pj.2.2
  have ha0 : 0 ≤ a := pi.2.2
  have hale : 788 / 100 ≤ a := by
    have h1 := B.height_lower_of_mem_two_collars hij.symm (by linarith only [hb0]) (by linarith only [hb, hpjz]) ha0
      (by unfold cuspDepth; linarith only [ha, hpiz]) hy₀.symm
    have hb9 : (0 : ℝ) ≤ 999 / 10 - b := by linarith only [hb, hpjz]
    have h2 := mul_le_mul_of_nonneg_right hs1 hb9
    have h3 := mul_le_mul_of_nonneg_right hs2 ha0
    nlinarith only [h1, h2, h3, hb0, hb9, ha0, hb, hpjz]
  have hble : 2 ≤ b := by
    have h1 := B.height_lower_of_mem_two_collars hij (by linarith only [ha0]) (by linarith only [ha, hpiz]) hb0
      (by unfold cuspDepth; linarith only [hb, hpjz]) hy₀
    have ha9 : (0 : ℝ) ≤ 999 / 10 - a := by linarith only [ha, hpiz]
    have h2 := mul_le_mul_of_nonneg_right hs1 ha9
    have h3 := mul_le_mul_of_nonneg_right hs2 hb0
    nlinarith only [h1, h2, h3, ha0, ha9, hb0, ha, hpiz]
  have hlow : ∃ q ∈ cuspDomain, (B.collar j).toFun q =
      (B.collar i).toFun (t₀, halfSpaceOneLift H) ∧ q.2.val 0 < 9225 / 100 := by
    rcases le_or_gt a H with haH | haH
    · obtain ⟨⟨q, hq, hqx⟩, hηH⟩ := B.vertical_propagate hij hK hδ hη hε1 hηz hηv hdη hH t₀
        (by linarith) (by linarith) hpj (by linarith) (hy₀.trans (by rw [← cusp_eq_lift])) H
        ⟨haH, hH2⟩
      have hq' : q.2.val 0 < 193 / 2 := hq
      have hqd : q ∈ cuspDomain := lt_trans hq' (by unfold cuspDepth; norm_num)
      have hqlow : 239 / 100 ≤ q.2.val 0 := by
        have hxq : (B.collar i).toFun (t₀, halfSpaceOneLift H) =
            (B.collar j).toFun (q.1, halfSpaceOneLift (q.2.val 0)) := by
          rw [← cusp_eq_lift, hqx]
        have h1 := B.height_lower_of_mem_two_collars hij (by linarith only [hH1]) (by linarith only [hH2]) q.2.2
          hqd hxq
        have hH9 : (0 : ℝ) ≤ 999 / 10 - H := by linarith only [hH2]
        have h2 := mul_le_mul_of_nonneg_right hs1 hH9
        have h3 := mul_le_mul_of_nonneg_right hs2 q.2.2
        nlinarith only [h1, h2, h3, q.2.2, hH9, hH2]
      have h1 := hηz q hqd (by linarith only [hqlow]) (by linarith only [hq'])
      have h2 := hηz pj hpj hble (by linarith only [hpjz])
      rw [hqx] at h1
      have hy₀' : (B.collar i).toFun (t₀, halfSpaceOneLift a) = (B.collar j).toFun pj := by
        rw [hy₀, ← cusp_eq_lift]
      rw [← hy₀'] at h2
      have h7 : 0 ≤ 7 / 10 * (H - a) := by linarith only [haH]
      refine ⟨q, hqd, hqx, ?_⟩
      have := (abs_lt.mp h1).1
      have := (abs_lt.mp h2).2
      linarith
    · have hd1 := (B.collar i).riemannianEDistOf_vertical_le t₀ (a := a) (b := H) ha0
        (by unfold cuspDepth; linarith only [ha, hpiz]) (by linarith only [hH1]) (by unfold cuspDepth; linarith only [hH2])
      rw [hy₀, abs_of_pos (by linarith only [haH] : (0 : ℝ) < a - H)] at hd1
      have hd2 : riemannianEDistOf g ((B.collar j).toFun (pj.1, halfSpaceOneLift b))
          ((B.collar i).toFun (t₀, halfSpaceOneLift H)) <
          ENNReal.ofReal (Real.sqrt (1 - δ) * ((1 / 4) / 2)) := by
        refine hd1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
        have h1 := mul_le_mul_of_nonneg_right hs2 (by linarith only [haH] : (0 : ℝ) ≤ a - H)
        have h2 := mul_le_mul_of_nonneg_right hs1 (by norm_num : (0 : ℝ) ≤ (1 / 4) / 2)
        nlinarith only [h1, h2, ha, hpiz, hH1, haH]
      obtain ⟨q, hqd, hqx, hqz⟩ := (B.collar j).exists_preimage_of_riemannianEDistOf_lt
        (q₀ := (pj.1, halfSpaceOneLift b)) (a := 1 / 4)
        (by rw [cusp_height_lift pj.1 hb0]; unfold cuspDepth; linarith only [hpjz]) hd2
      rw [cusp_height_lift pj.1 hb0] at hqz
      exact ⟨q, hqd, hqx, by linarith only [(abs_lt.mp hqz).2, hpjz]⟩
  obtain ⟨q, hqd, hqx, hqz⟩ := hlow
  obtain ⟨q', hq'd, hq'x, hq'z⟩ := B.level_spread i j hδ (by linarith only [hH1])
    (by unfold cuspDepth; linarith only [hH2]) t t₀ (q := q) (by linarith only [hqz]) hqx.symm
  exact ⟨q', hq'd, hq'x, by linarith only [(abs_lt.mp hq'z).2, hqz]⟩

theorem NearlyCuspidalBoundary.overlap_cover [ConnectedSpace W.Carrier]
    (B : NearlyCuspidalBoundary W g K δ) {i j : Fin B.count} (hij : i ≠ j) (hK : 1 ≤ K)
    (hδ : δ ≤ 1 / 1000) {ηi ηj : W.Carrier → ℝ} (hηi : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ ηi)
    (hηj : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ ηj) {ε : ℝ} (hε1 : ε ≤ 1 / 1000)
    (hηiz : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      |ηi ((B.collar i).toFun p) - p.2.val 0| < ε)
    (hηiv : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      99 / 100 < (show ℝ from
        mfderiv halfCollarModel 𝓘(ℝ, ℝ) (ηi ∘ (B.collar i).toFun) p cuspUnitVertical))
    (hdηi : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      ∀ u : TangentSpace W.model ((B.collar i).toFun p),
        |mvfderiv W.model ηi ((B.collar i).toFun p) u| ≤
          (1 + 1 / 200) * Real.sqrt (g.inner ((B.collar i).toFun p) u u))
    (hHηi : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      ∀ u w : TangentSpace W.model ((B.collar i).toFun p),
        |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) ηi
            ((B.collar i).toFun p) u w| ≤
          3 / 2 * Real.sqrt (g.inner ((B.collar i).toFun p) u u) *
            Real.sqrt (g.inner ((B.collar i).toFun p) w w))
    (hηjz : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      |ηj ((B.collar j).toFun p) - p.2.val 0| < ε)
    (hηjv : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      99 / 100 < (show ℝ from
        mfderiv halfCollarModel 𝓘(ℝ, ℝ) (ηj ∘ (B.collar j).toFun) p cuspUnitVertical))
    (hdηj : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      ∀ u : TangentSpace W.model ((B.collar j).toFun p),
        |mvfderiv W.model ηj ((B.collar j).toFun p) u| ≤
          (1 + 1 / 200) * Real.sqrt (g.inner ((B.collar j).toFun p) u u))
    (hHηj : ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
      ∀ u w : TangentSpace W.model ((B.collar j).toFun p),
        |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) ηj
            ((B.collar j).toFun p) u w| ≤
          3 / 2 * Real.sqrt (g.inner ((B.collar j).toFun p) u u) *
            Real.sqrt (g.inner ((B.collar j).toFun p) w w))
    {pi pj : CuspHalfSpace} (hpi : pi ∈ cuspDomain) (hpj : pj ∈ cuspDomain)
    (hpiz : pi.2.val 0 < 92) (hpjz : pj.2.val 0 < 92)
    (hp : (B.collar i).toFun pi = (B.collar j).toFun pj) (y : W.Carrier) :
    y ∈ (B.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 97} ∨
      y ∈ (B.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 97} := by
  set Ui := (B.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 97} with hUi
  set Uj := (B.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 97} with hUj
  have hUio : IsOpen Ui := (B.collar i).isOpen_image_height_lt (by unfold cuspDepth; norm_num)
  have hUjo : IsOpen Uj := (B.collar j).isOpen_image_height_lt (by unfold cuspDepth; norm_num)
  have hfi : frontier Ui ⊆ Uj := by
    rw [hUi, (B.collar i).frontier_image_height_lt (by norm_num) (by unfold cuspDepth; norm_num)]
    rintro x ⟨q, hq, rfl⟩
    have hq' : q.2.val 0 = 97 := hq
    obtain ⟨q', hq'd, hq'x, hq'z⟩ := B.overlap_levels hij hK hδ hηj hε1 hηjz hηjv hdηj hHηj hpj
      hpiz hpjz hp q.1 (H := 97) (by norm_num) (by norm_num)
    refine ⟨q', show q'.2.val 0 < 97 by linarith, ?_⟩
    rw [hq'x, ← hq', ← cusp_eq_lift]
  have hfj : frontier Uj ⊆ Ui := by
    rw [hUj, (B.collar j).frontier_image_height_lt (by norm_num) (by unfold cuspDepth; norm_num)]
    rintro x ⟨q, hq, rfl⟩
    have hq' : q.2.val 0 = 97 := hq
    obtain ⟨q', hq'd, hq'x, hq'z⟩ := B.overlap_levels hij.symm hK hδ hηi hε1 hηiz hηiv hdηi
      hHηi hpi hpjz hpiz hp.symm q.1 (H := 97) (by norm_num) (by norm_num)
    refine ⟨q', show q'.2.val 0 < 97 by linarith, ?_⟩
    rw [hq'x, ← hq', ← cusp_eq_lift]
  have hne : (Ui ∪ Uj).Nonempty := ⟨(B.collar i).toFun pi, Or.inl ⟨pi, by
    change pi.2.val 0 < 97
    linarith, rfl⟩⟩
  have huniv : Ui ∪ Uj = univ :=
    DifferentialGeometry.Topology.eq_univ_of_frontier_subset hUio hUjo hfi hfj hne
  have hy : y ∈ Ui ∪ Uj := by
    rw [huniv]
    exact mem_univ y
  exact hy

end DifferentialGeometry.Geometry.Collapse
end
end
end MoveCollarOverlapCover
