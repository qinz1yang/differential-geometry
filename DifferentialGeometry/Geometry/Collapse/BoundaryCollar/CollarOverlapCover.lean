module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarOverlapVertical
public import DifferentialGeometry.Topology.Connected.Separation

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
