module

public import DifferentialGeometry.Topology.Morse.StableManifold.Capture
public import DifferentialGeometry.Topology.Morse.Handle.Partners.PartnerDefs

@[expose] public section

set_option autoImplicit false

open Set Filter Function

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Topology.IndexOnePartner (isThin)
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart recombine recombine_decompose)

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem isThin_forall_flow_ne_level (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {c : ℝ} (hc : c ∈ Ioo a b)
    (hcU : ∀ x hx, ∀ y ∈ D.closedSmallBall x hx, f y ≠ c)
    {kdn : ℕ} (hdn : ∀ x hx, f x < c → (D.chart x hx).k ≤ kdn) :
    isThin I kdn {x | f x ∈ Icc a c ∧ ∀ t, f (D.flow t x) ≠ c} := by
  have hfc : Continuous f := hf.smooth.continuous
  let L : ℕ → (Fin kdn → ℝ) → (Fin n → ℝ) := fun k w i =>
    if h : (i : ℕ) < k ∧ (i : ℕ) < kdn then w ⟨i, h.2⟩ else 0
  have hL : ∀ k, ContDiff ℝ ∞ (L k) := by
    intro k
    refine contDiff_pi.2 fun i => ?_
    by_cases h : (i : ℕ) < k ∧ (i : ℕ) < kdn
    · simp only [L, dite_eq_left h]
      exact contDiff_apply ℝ ℝ (⟨i, h.2⟩ : Fin kdn)
    · simp only [L, dite_eq_right h]
      exact contDiff_const
  let e := crit.equivFin
  let ι : Type := Fin crit.card × ℕ
  let U : ι → Set (Fin kdn → ℝ) := fun q =>
    L (D.chart (e.symm q.1).1 (e.symm q.1).2).k ⁻¹'
      Metric.ball 0 (D.chart (e.symm q.1).1 (e.symm q.1).2).R'
  let g : ι → (Fin kdn → ℝ) → M := fun q w =>
    D.flow (q.2 : ℝ) ((D.chart (e.symm q.1).1 (e.symm q.1).2).χ
      (L (D.chart (e.symm q.1).1 (e.symm q.1).2).k w))
  refine ⟨ι, inferInstance, U, g, fun q => ?_, fun q => ?_, ?_⟩
  · exact Metric.isOpen_ball.preimage (hL _).continuous
  · have h1 : ContMDiffOn 𝓘(ℝ, Fin kdn → ℝ) I ∞
        (fun w => (D.chart (e.symm q.1).1 (e.symm q.1).2).χ
          (L (D.chart (e.symm q.1).1 (e.symm q.1).2).k w)) (U q) :=
      (D.chart (e.symm q.1).1 (e.symm q.1).2).hχ.comp (hL _).contMDiff.contMDiffOn fun w hw => hw
    exact ((D.contMDiff_flow (q.2 : ℝ)).comp_contMDiffOn h1).of_le (by norm_num)
  · rintro x ⟨hxI, hxc⟩
    have hbd : ∀ t, t ≤ 0 → f (D.flow t x) ≤ c := by
      intro t ht
      by_contra hlt
      push Not at hlt
      have hcont : ContinuousOn (fun s => f (D.flow s x)) (Icc t 0) :=
        (hfc.comp (D.continuous_flow_curve x)).continuousOn
      have hmem : c ∈ Icc (f (D.flow 0 x)) (f (D.flow t x)) := by
        rw [D.flow_zero]; exact ⟨hxI.2, hlt.le⟩
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc' ht hcont hmem
      exact hxc s hs
    obtain ⟨r, hr, hfr, T, hT, hmem⟩ := exists_mem_stable_cell_of_forall_flow_le hf D hcrit hc.2 hxI.1 hbd
    have hfrc : f r ≠ c := hcU r hr r
      (D.smallBall_subset_closedSmallBall r hr (D.p_mem_smallBall r hr))
    have hk : (D.chart r hr).k ≤ kdn := hdn r hr (lt_of_le_of_ne hfr hfrc)
    obtain ⟨y, ⟨hy, hyv⟩, hyx⟩ := hmem
    set m : ℕ := ⌈-T⌉₊ with hm
    have hmT : -T ≤ (m : ℝ) := Nat.le_ceil _
    obtain ⟨z, ⟨hz, hzv⟩, hzx⟩ :=
      D.flow_mem_of_posPart_eq_zero hr hy hyv (t := -(m : ℝ) - T) (by linarith)
    have hxz : x = D.flow (m : ℝ) ((D.chart r hr).χ z) := by
      rw [hzx, hyx, D.flow_flow, D.flow_flow, show T + (-(m : ℝ) - T + (m : ℝ)) = 0 by ring,
        D.flow_zero]
    set k := (D.chart r hr).k with hkdef
    let w : Fin kdn → ℝ := fun j =>
      if h : (j : ℕ) < k then z ⟨j, lt_of_lt_of_le h (D.chart r hr).hk⟩ else 0
    have hLw : L k w = z := by
      funext i
      by_cases hi : (i : ℕ) < k
      · have h2 : (i : ℕ) < k ∧ (i : ℕ) < kdn := ⟨hi, lt_of_lt_of_le hi hk⟩
        simp only [L, w, dite_eq_left h2, dite_eq_left hi]
      · have h2 : ¬ ((i : ℕ) < k ∧ (i : ℕ) < kdn) := fun h => hi h.1
        simp only [L, dite_eq_right h2]
        rw [← DifferentialGeometry.Topology.Morse.CellAttachment.recombine_decompose
          (D.chart r hr).hk z, hzv]
        simp only [DifferentialGeometry.Topology.Morse.CellAttachment.recombine, PiLp.zero_apply]
        split_ifs with h
        · exact False.elim (hi h)
        · rfl
    have he : e.symm (e ⟨r, hr⟩) = ⟨r, hr⟩ := e.symm_apply_apply _
    have hgen : ∀ q : {r // r ∈ crit}, q = ⟨r, hr⟩ →
        L (D.chart q.1 q.2).k w ∈ Metric.ball 0 (D.chart q.1 q.2).R' ∧
          D.flow (m : ℝ) ((D.chart q.1 q.2).χ (L (D.chart q.1 q.2).k w)) = x := by
      rintro q rfl
      refine ⟨?_, ?_⟩
      · change L k w ∈ Metric.ball 0 (D.chart r hr).R'
        rw [hLw]
        exact (D.chart r hr).mem_ball_of_le
          ((hz.trans hy.le).trans (D.hrm r hr).2)
      · change D.flow (m : ℝ) ((D.chart r hr).χ (L k w)) = x
        rw [hLw, hxz]
    obtain ⟨h1, h2⟩ := hgen _ he
    exact mem_iUnion.2 ⟨(e ⟨r, hr⟩, m), w, h1, h2⟩

theorem isThin_forall_flow_ne_level_of_index_ge (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {c : ℝ} (hc : c ∈ Ioo a b)
    (hcU : ∀ x hx, ∀ y ∈ D.closedSmallBall x hx, f y ≠ c)
    {kup : ℕ} (hup : ∀ x hx, c < f x → kup ≤ (D.chart x hx).k) :
    isThin I (n - kup) {x | f x ∈ Icc c b ∧ ∀ t, f (D.flow t x) ≠ c} := by
  classical
  let Y : (Fin (n - kup) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin n =>
      if h : kup ≤ i.val then
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - kup) => ℝ)
          (⟨i.val - kup, by have := i.isLt; omega⟩ : Fin (n - kup))
      else 0
  have hYapp : ∀ w i, Y w i =
      if h : kup ≤ i.val then w ⟨i.val - kup, by have := i.isLt; omega⟩ else 0 := by
    intro w i
    simp only [Y, ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  let rr : Fin crit.card → {r // r ∈ crit} := crit.equivFin.symm
  refine ⟨Fin crit.card × ℕ, inferInstance,
    fun i => Y ⁻¹' Metric.ball 0 (D.chart (rr i.1).1 (rr i.1).2).R',
    fun i w => D.flow (-(i.2 : ℝ)) ((D.chart (rr i.1).1 (rr i.1).2).χ (Y w)), ?_, ?_, ?_⟩
  · intro i
    exact Metric.isOpen_ball.preimage Y.continuous
  · intro i
    have h1 : ContMDiffOn 𝓘(ℝ, Fin (n - kup) → ℝ) I ∞
        (fun w => (D.chart (rr i.1).1 (rr i.1).2).χ (Y w))
        (Y ⁻¹' Metric.ball 0 (D.chart (rr i.1).1 (rr i.1).2).R') :=
      (D.chart (rr i.1).1 (rr i.1).2).hχ.comp Y.contDiff.contMDiff.contMDiffOn
        (fun w hw => hw)
    exact ((D.contMDiff_flow _).comp_contMDiffOn h1).of_le (by norm_cast)
  · rintro x ⟨hx, hnever⟩
    have hcont : Continuous fun s => f (D.flow s x) :=
      hf.smooth.continuous.comp (D.continuous_flow_curve x)
    have hbd : ∀ t, 0 ≤ t → c ≤ f (D.flow t x) := by
      intro t ht
      by_contra hlt'
      have hlt : f (D.flow t x) < c := not_le.1 hlt'
      have h0 : f (D.flow 0 x) ∈ Icc (f (D.flow t x)) (f (D.flow 0 x)) :=
        ⟨by rw [D.flow_zero]; linarith [hx.1], le_rfl⟩
      have hcmem : c ∈ Icc (f (D.flow t x)) (f (D.flow 0 x)) :=
        ⟨hlt.le, by rw [D.flow_zero]; exact hx.1⟩
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc' ht hcont.continuousOn hcmem
      exact hnever s hs
    obtain ⟨r, hr, hcr, T, hT, hmem⟩ := exists_mem_unstable_cell_of_forall_flow_ge hf D hcrit hc.1 hx.2 hbd
    have hfr : f r ≠ c := by
      refine hcU r hr r ⟨0, ?_, (D.chart r hr).hχ0⟩
      change morseNorm n 0 ≤ (D.chart r hr).r₀
      rw [morseNorm_zero]
      exact (D.chart r hr).hr₀.le
    have hk : kup ≤ (D.chart r hr).k := hup r hr (lt_of_le_of_ne hcr (Ne.symm hfr))
    set m : ℕ := ⌈T⌉₊ with hmdef
    have hTm : T ≤ (m : ℝ) := Nat.le_ceil T
    obtain ⟨y, ⟨hy1, hy2⟩, hyx⟩ := hmem
    have hfl := D.flow_mem_of_negPart_eq_zero hr hy1 hy2 (t := (m : ℝ) - T) (by linarith)
    rw [hyx, D.flow_flow, add_sub_cancel] at hfl
    obtain ⟨z, ⟨hz1, hz2⟩, hzx⟩ := hfl
    obtain ⟨j, hj⟩ : ∃ j, rr j = ⟨r, hr⟩ := crit.equivFin.symm.surjective _
    let w : Fin (n - kup) → ℝ := fun l => z ⟨l.val + kup, by have := l.isLt; omega⟩
    have hYw : Y w = z := by
      funext i
      rw [hYapp]
      split_ifs with h
      · change z _ = z i
        congr 1
        ext
        simp only
        omega
      · have hi : i.val < (D.chart r hr).k := by omega
        have := congrArg (fun v => v ⟨i.val, hi⟩) hz2
        simp only [DifferentialGeometry.Topology.Morse.CellAttachment.negPart,
          DifferentialGeometry.Topology.Morse.CellAttachment.negIdx] at this
        have hci : (Fin.castLE (D.chart r hr).hk ⟨i.val, hi⟩ : Fin n) = i := by ext; simp
        rw [hci] at this
        rw [this]
        rfl
    refine mem_iUnion.2 ⟨(j, m), w, ?_, ?_⟩
    · change Y w ∈ Metric.ball 0 (D.chart (rr j).1 (rr j).2).R'
      rw [hj, hYw, mem_ball_zero_iff]
      calc ‖z‖ ≤ morseNorm n z :=
            DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm_piNorm_le z
        _ ≤ morseNorm n y := hz1
        _ < D.rm r hr := hy1
        _ < (D.chart r hr).R' := D.rm_lt_R' r hr
    · change D.flow (-(m : ℝ)) ((D.chart (rr j).1 (rr j).2).χ (Y w)) = x
      rw [hj, hYw]
      change D.flow (-(m : ℝ)) ((D.chart r hr).χ z) = x
      rw [hzx, D.flow_neg_flow]

end DifferentialGeometry.Topology.Morse
