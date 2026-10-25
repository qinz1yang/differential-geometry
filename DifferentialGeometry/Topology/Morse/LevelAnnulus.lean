import DifferentialGeometry.Topology.Morse.Handle.Partners.GeneralPosition
import DifferentialGeometry.Topology.Morse.Handle.Partners.PartnerDefs

set_option autoImplicit false

open Set Filter Function

namespace DifferentialGeometry.Topology.Morse

open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Topology.IndexOnePartner

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
variable {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem isLevelHomotopy_face (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (D : GradientLikeStrip I f a b crit) {x₀ : M} {c L ρ : ℝ} (B : FlowBox D x₀ c L ρ)
    (hL : 0 < L) (hρ : 0 < ρ) {c₀ : ℝ} (hac₀ : a ≤ c₀) (hc₀c : c₀ ≤ c) (hcb : c ≤ b)
    (hcollar : ∀ y, f y ∈ Icc c₀ c → ∀ x (hx : x ∈ crit), y ∉ D.closedSmallBall x hx)
    {β : ℝ → M} (hβ : Continuous β) (hβper : Periodic β 1)
    (hβface : ∀ θ, β θ ∈ B.ψ '' bottomFace B.i₀ ρ) :
    isLevelHomotopy f c₀
      (fun θ s => D.flow (c - c₀)
        (B.ψ (((Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) • B.ψ.symm (β θ))))
      (fun _ => D.flow (c - c₀) x₀) (fun θ => D.flow (c - c₀) (β θ)) := by
  have hbox : ∀ y ∈ bottomFace B.i₀ ρ, y ∈ boxSet B.i₀ ρ L := by
    intro y hy
    refine ⟨hy.1, ?_, ?_⟩ <;> rw [hy.2] <;> linarith
  have hsymm : ∀ θ, B.ψ.symm (β θ) ∈ bottomFace B.i₀ ρ := by
    intro θ
    obtain ⟨y, hy, hyβ⟩ := hβface θ
    rw [← hyβ, B.ψ.left_inv (B.box_subset (hbox y hy))]
    exact hy
  have htgt : ∀ θ, β θ ∈ B.ψ.target := by
    intro θ
    obtain ⟨y, hy, hyβ⟩ := hβface θ
    rw [← hyβ]
    exact B.ψ.map_source (B.box_subset (hbox y hy))
  have hsmul : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ y ∈ bottomFace B.i₀ ρ,
      t • y ∈ bottomFace B.i₀ ρ := by
    intro t ht y hy
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
      have h1 := hy.1 j hj
      have h2 := abs_nonneg (y j)
      nlinarith [ht.2]
    · rw [Pi.smul_apply, smul_eq_mul, hy.2, mul_zero]
  have hmem : ∀ θ s, ((Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) • B.ψ.symm (β θ) ∈
      bottomFace B.i₀ ρ := fun θ s =>
    hsmul _ (Set.projIcc (0 : ℝ) 1 zero_le_one s).2 _ (hsymm θ)
  have hflow := (GradientLikeStrip.flow_level_transport (D := D) hf hac₀ hc₀c hcb
    (fun y hy p hp hyp => hcollar y hy p hp (D.smallBall_subset_closedSmallBall p hp hyp))).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hβs : Continuous (fun θ => B.ψ.symm (β θ)) :=
      B.ψ.continuousOn_symm.comp_continuous hβ htgt
    have hin : Continuous (fun p : ℝ × ℝ =>
        ((Set.projIcc (0 : ℝ) 1 zero_le_one p.2 : ℝ)) • B.ψ.symm (β p.1)) :=
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd).smul
        (hβs.comp continuous_fst)
    have hψ : Continuous (fun p : ℝ × ℝ =>
        B.ψ (((Set.projIcc (0 : ℝ) 1 zero_le_one p.2 : ℝ)) • B.ψ.symm (β p.1))) :=
      B.ψ.continuousOn.comp_continuous hin
        (fun p => B.box_subset (hbox _ (hmem p.1 p.2)))
    exact (D.continuous_flow (c - c₀)).comp hψ
  · intro θ s
    simp only [hβper θ]
  · intro θ s
    refine (hflow _ ?_).1
    exact B.level _ (hbox _ (hmem θ s)) ▸ by rw [(hmem θ s).2, add_zero]
  · intro θ
    simp only [Set.projIcc_left, zero_smul, B.map_zero]
  · intro θ
    simp only [Set.projIcc_right, one_smul, B.ψ.right_inv (htgt θ)]

theorem exists_level_annulus (h5 : 5 ≤ n) (hf : MorseStrip I f a b)
    (D : GradientLikeStrip I f a b crit) {c c' : ℝ} (hcc' : c < c') (hab : a < c ∧ c' < b)
    (hband : ∀ y, f y ∈ Icc c c' → ∀ p (hp : p ∈ crit), y ∉ D.closedSmallBall p hp)
    {γ β : ℝ → M} (hγ : isLevelLoop I f c γ) (hβ : isLevelLoop I f c' β) {Hm : ℝ → ℝ → M}
    (hH : isLevelHomotopy f c Hm γ (fun θ => D.flow (c' - c) (β θ))) :
    ∃ A : ℝ → ℝ → M, isLevelAnnulus D c c' A γ β := by
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  have hΔ : 0 < c' - c := sub_pos.2 hcc'
  obtain ⟨hγper, hγs, hγimm, hγinj, hγlev⟩ := hγ
  obtain ⟨hβper, hβs, hβimm, hβinj, hβlev⟩ := hβ
  obtain ⟨hHc, hHper, hHlev, hH0, hH1⟩ := hH
  have hfl : ∀ (t : ℝ) (z : M), MDifferentiableAt I I (D.flow t) z :=
    fun t z => (D.contMDiff_flow t z).mdifferentiableAt (by simp)
  have hflinj : ∀ (t : ℝ) (z : M), Function.Injective (mfderiv I I (D.flow t) z) := by
    intro t z
    have hid : (D.flow (-t) ∘ D.flow t) = id := funext fun w => D.flow_neg_flow w t
    have hc := mfderiv_comp z (hfl (-t) (D.flow t z)) (hfl t z)
    rw [hid, mfderiv_id] at hc
    intro u₁ u₂ hu
    have e1 : u₁ = mfderiv I I (D.flow (-t)) (D.flow t z) (mfderiv I I (D.flow t) z u₁) :=
      DFunLike.congr_fun hc u₁
    have e2 : u₂ = mfderiv I I (D.flow (-t)) (D.flow t z) (mfderiv I I (D.flow t) z u₂) :=
      DFunLike.congr_fun hc u₂
    exact e1.trans ((congrArg (mfderiv I I (D.flow (-t)) (D.flow t z)) hu).trans e2.symm)
  have hδs : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun θ => D.flow (c' - c) (β θ)) :=
    (D.contMDiff_flow (c' - c)).comp hβs
  have hδimm : ∀ θ, mfderiv 𝓘(ℝ, ℝ) I (fun θ => D.flow (c' - c) (β θ)) θ (1 : ℝ) ≠ 0 := by
    intro θ
    have hβd : MDifferentiableAt 𝓘(ℝ, ℝ) I β θ := (hβs θ).mdifferentiableAt (by simp)
    have := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) θ (hfl (c' - c) (β θ)) hβd (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) I (D.flow (c' - c) ∘ β) θ (1 : ℝ) ≠ 0
    rw [this]
    intro h0
    exact hβimm θ (hflinj (c' - c) (β θ) (h0.trans (map_zero _).symm))
  have hδinj : ∀ θ θ', D.flow (c' - c) (β θ) = D.flow (c' - c) (β θ') → ∃ k : ℤ, θ' = θ + k :=
    fun θ θ' h => hβinj θ θ' (D.flow_injective _ h)
  obtain ⟨σ, hσc, hσ0, hσ1⟩ : ∃ σ : ℝ → ℝ, Continuous σ ∧ (∀ s, s ≤ 1 / 4 → σ s = 0) ∧
      ∀ s, 3 / 4 ≤ s → σ s = 1 := by
    refine ⟨fun s => max 0 (min 1 (2 * s - 1 / 2)), by fun_prop, ?_, ?_⟩
    · intro s hs
      simp only
      rw [max_eq_left]
      exact (min_le_right _ _).trans (by linarith)
    · intro s hs
      simp only
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  set Hs : ℝ → ℝ → M := fun θ s => Hm θ (σ s) with hHsdef
  have hHsc : Continuous (uncurry Hs) := by
    have : uncurry Hs = uncurry Hm ∘ (fun z : ℝ × ℝ => (z.1, σ z.2)) := rfl
    rw [this]
    exact hHc.comp (continuous_fst.prodMk (hσc.comp continuous_snd))
  have hHsper : ∀ θ s, Hs (θ + 1) s = Hs θ s := fun θ s => hHper θ (σ s)
  have hHslev : ∀ θ s, f (Hs θ s) = c := fun θ s => hHlev θ (σ s)
  have hHs0 : ∀ θ s, s ≤ 1 / 4 → Hs θ s = γ θ := by
    intro θ s hs
    simp only [hHsdef, hσ0 s hs, hH0]
  have hHs1 : ∀ θ s, 3 / 4 ≤ s → Hs θ s = D.flow (c' - c) (β θ) := by
    intro θ s hs
    simp only [hHsdef, hσ1 s hs, hH1]
  have hcIoo : c ∈ Ioo a b := ⟨hab.1, hcc'.trans hab.2⟩
  have hcU : ∀ x hx, ∀ y ∈ D.closedSmallBall x hx, f y ≠ c := by
    intro x hx y hy hyc
    exact hband y (by rw [hyc]; exact ⟨le_rfl, hcc'.le⟩) x hx hy
  have hU1 : IsOpen ({z : ℝ × ℝ | z.2 < 1 / 4} ∪ {z | 3 / 4 < z.2}) :=
    (isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd)
  have hP1 : IsClosed ({z : ℝ × ℝ | z.2 ≤ 1 / 8} ∪ {z | 7 / 8 ≤ z.2}) :=
    (isClosed_le continuous_snd continuous_const).union
      (isClosed_le continuous_const continuous_snd)
  have hFU : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry Hs) ({z : ℝ × ℝ | z.2 < 1 / 4} ∪ {z | 3 / 4 < z.2}) := by
    intro z hz
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases hz with hz | hz
    · have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun w : ℝ × ℝ => γ w.1) :=
        hγs.comp (contDiff_fst.contMDiff)
      refine (hsm z).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hz] with w hw
      exact hHs0 w.1 w.2 (le_of_lt hw)
    · have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun w : ℝ × ℝ => D.flow (c' - c) (β w.1)) :=
        hδs.comp (contDiff_fst.contMDiff)
      refine (hsm z).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with w hw
      exact hHs1 w.1 w.2 (le_of_lt hw)
  obtain ⟨F', hF's, hF'per, hF'lev, hF'P, -⟩ := exists_smooth_level_family hf D hcIoo hcU
    hHsc hHsper hHslev hU1 (fun θ s => Iff.rfl) hFU hP1 (fun θ s => Iff.rfl)
    (by
      rintro z (hz | hz)
      · exact Or.inl (show z.2 < 1 / 4 by have : z.2 ≤ 1 / 8 := hz; linarith)
      · exact Or.inr (show 3 / 4 < z.2 by have : 7 / 8 ≤ z.2 := hz; linarith))
    (by
      intro θ s hs
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
      rcases hs with hs | hs
      · exact Or.inl (show s ≤ 1 / 8 by linarith)
      · exact Or.inr (show 7 / 8 ≤ s by linarith))
    isOpen_univ (fun x => mem_univ _)
  have hF'0 : ∀ θ s, s ≤ 1 / 8 → F' θ s = γ θ := fun θ s hs =>
    (hF'P θ s (Or.inl hs)).trans (hHs0 θ s (by linarith))
  have hF'1 : ∀ θ s, 7 / 8 ≤ s → F' θ s = D.flow (c' - c) (β θ) := fun θ s hs =>
    (hF'P θ s (Or.inr hs)).trans (hHs1 θ s (by linarith))
  have hreg : ∀ x, f x = c → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x := by
    intro x hx hcrit
    have h1 : dfV I f D.V x = -1 := D.dfV_eq_neg_one_of_level ⟨hab.1.le, (hcc'.trans hab.2).le⟩
      (fun p hp y hy hyc => hcU p hp y (D.smallBall_subset_closedSmallBall p hp hy) hyc) hx
    have h2 : dfV I f D.V x = 0 := by
      unfold dfV
      unfold DifferentialGeometry.Topology.Morse.IsCriticalPointAt at hcrit
      rw [hcrit]
      simp
    linarith
  obtain ⟨h', hh's, hh'per, hh'lev, hh'P, -, hemb⟩ := exists_embedded_level_slices h5 hfs hreg hF's
    hF'per hF'lev (U := {z : ℝ × ℝ | z.2 < 1 / 8} ∪ {z | 7 / 8 < z.2})
    (P := {z : ℝ × ℝ | z.2 ≤ 1 / 16} ∪ {z | 15 / 16 ≤ z.2})
    ((isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd))
    (fun θ s => Iff.rfl)
    ((isClosed_le continuous_snd continuous_const).union
      (isClosed_le continuous_const continuous_snd))
    (fun θ s => Iff.rfl)
    (by
      rintro z (hz | hz)
      · exact Or.inl (show z.2 < 1 / 8 by have : z.2 ≤ 1 / 16 := hz; linarith)
      · exact Or.inr (show 7 / 8 < z.2 by have : 15 / 16 ≤ z.2 := hz; linarith))
    (by
      rintro z (hz | hz)
      · have : (fun θ => F' θ z.2) = γ := funext fun θ => hF'0 θ z.2 (le_of_lt hz)
        rw [this]
        exact hγimm z.1
      · have : (fun θ => F' θ z.2) = fun θ => D.flow (c' - c) (β θ) :=
          funext fun θ => hF'1 θ z.2 (le_of_lt hz)
        rw [this]
        exact hδimm z.1)
    (by
      rintro θ θ' s (hz | hz) (hz' | hz') he
      · rw [hF'0 θ s (le_of_lt hz), hF'0 θ' s (le_of_lt hz')] at he
        exact hγinj θ θ' he
      · simp only [mem_ofPred_eq] at hz hz'
        linarith
      · simp only [mem_ofPred_eq] at hz hz'
        linarith
      · rw [hF'1 θ s (le_of_lt hz), hF'1 θ' s (le_of_lt hz')] at he
        exact hδinj θ θ' he)
    isOpen_univ (fun x => mem_univ _)
  have hh'0 : ∀ θ s, s ≤ 1 / 16 → h' θ s = γ θ := fun θ s hs =>
    (hh'P θ s (Or.inl hs)).trans (hF'0 θ s (by linarith))
  have hh'1 : ∀ θ s, 15 / 16 ≤ s → h' θ s = D.flow (c' - c) (β θ) := fun θ s hs =>
    (hh'P θ s (Or.inr hs)).trans (hF'1 θ s (by linarith))
  have hU : ∀ y, f y ∈ Icc c c' → ∀ p hp, y ∉ D.smallBall p hp := fun y hy p hp hmem =>
    hband y hy p hp (D.smallBall_subset_closedSmallBall p hp hmem)
  have htr := (GradientLikeStrip.flow_level_transport (D := D) hfs hab.1.le hcc'.le hab.2.le hU).2
  refine ⟨fun θ s => D.flow (-(s * (c' - c))) (h' θ s), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpair : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun z : ℝ × ℝ => (-(z.2 * (c' - c)), h' z.1 z.2)) :=
      ContMDiff.prodMk (by
        have : ContDiff ℝ ∞ (fun z : ℝ × ℝ => -(z.2 * (c' - c))) := by fun_prop
        exact this.contMDiff) hh's
    exact D.contMDiff_flow_joint.comp hpair
  · intro θ s
    simp only [hh'per]
  · intro θ s hs
    have := (htr (h' θ s) (hh'lev θ s)).2 (-(s * (c' - c)))
      ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    simp only
    rw [this]
    ring
  · intro θ θ' s hs s' hs' he
    have hl1 := (htr (h' θ s) (hh'lev θ s)).2 (-(s * (c' - c)))
      ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have hl2 := (htr (h' θ' s') (hh'lev θ' s')).2 (-(s' * (c' - c)))
      ⟨by nlinarith [hs'.1, hs'.2], by nlinarith [hs'.1, hs'.2]⟩
    have hss : s = s' := by
      have := congrArg f he
      simp only at this
      rw [hl1, hl2] at this
      have h3 : (s - s') * (c' - c) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · linarith
    subst hss
    refine ⟨rfl, ?_⟩
    exact (hemb s hs).2 θ θ' (D.flow_injective _ he)
  · intro θ s hs
    have hsl : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun θ' => h' θ' s) θ := by
      have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun θ' : ℝ => (θ', s)) := by
        have : ContDiff ℝ ∞ (fun θ' : ℝ => (θ', s)) := by fun_prop
        exact this.contMDiff
      exact ((hh's.comp hι) θ).mdifferentiableAt (by simp)
    have := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) θ (hfl (-(s * (c' - c))) (h' θ s)) hsl (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) I (D.flow (-(s * (c' - c))) ∘ fun θ' => h' θ' s) θ (1 : ℝ) ≠ 0
    rw [this]
    intro h0
    exact (hemb s hs).1 θ (hflinj _ (h' θ s) (h0.trans (map_zero _).symm))
  · refine ⟨1 / 16, by norm_num, ?_, ?_⟩
    · intro θ s hs
      simp only
      rw [hh'0 θ s hs.2]
    · intro θ s hs
      simp only
      rw [hh'1 θ s (by linarith [hs.1]), D.flow_flow]
      congr 1
      ring

end

end DifferentialGeometry.Topology.Morse
