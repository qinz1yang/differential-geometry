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

theorem exists_flowBox_of_levelChart (hf : MorseStrip I f a b)
    (D : GradientLikeStrip I f a b crit) {x₀ : M} {c L ρ : ℝ} (hx₀ : f x₀ = c) (hL : 0 < L)
    (hρ : 0 < ρ) (hab : a < c - ρ ∧ c + L + ρ < b)
    (ψ₀ : OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin n)
    (hψ₀ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ₀ ψ₀.source)
    (hψ₀s : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ₀.symm ψ₀.target) (hψ₀0 : ψ₀ 0 = x₀)
    (hψ₀f : ∀ y ∈ ψ₀.source, f (ψ₀ y) = c + y i₀) (hface : bottomFace i₀ ρ ⊆ ψ₀.source)
    (htube : ∀ y ∈ bottomFace i₀ ρ, ∀ s ∈ Icc (-(L + ρ)) ρ, ∀ p (hp : p ∈ crit),
      D.flow s (ψ₀ y) ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R') :
    Nonempty (FlowBox D x₀ c L ρ) := by
  have _ := hx₀
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, e = Pi.single i₀ (1 : ℝ) := ⟨_, rfl⟩
  have he_i : e i₀ = 1 := by simp [he]
  have he_j : ∀ j, j ≠ i₀ → e j = 0 := fun j hj => by simp [he, hj]
  have hproj : ∀ y : Fin n → ℝ, (y - y i₀ • e) i₀ = 0 := by
    intro y; simp [he_i]
  have hproj_j : ∀ y : Fin n → ℝ, ∀ j, j ≠ i₀ → (y - y i₀ • e) j = y j := by
    intro y j hj; simp [he_j j hj]
  have hbox_face : ∀ y ∈ boxSet i₀ ρ L, y - y i₀ • e ∈ bottomFace i₀ ρ := by
    intro y hy
    refine ⟨fun j hj => ?_, hproj y⟩
    rw [hproj_j y j hj]
    exact hy.1 j hj
  have hcI : c ∈ Icc a b := ⟨by linarith [hab.1], by linarith [hab.2]⟩
  have htube_f : ∀ y ∈ bottomFace i₀ ρ, ∀ s ∈ Icc (-(L + ρ)) ρ,
      f (D.flow s (ψ₀ y)) = c - s := by
    intro y hy s hs
    have hfy : f (ψ₀ y) = c := by rw [hψ₀f y (hface hy), hy.2, add_zero]
    have hsub : uIcc 0 s ⊆ Icc (-(L + ρ)) ρ :=
      uIcc_subset_Icc ⟨by linarith, by linarith⟩ hs
    have h := GradientLikeStrip.f_flow_eq_sub_of_avoid_uIcc (D := D) hfs (x := ψ₀ y) (T := s)
      (by rw [hfy]; exact hcI)
      (by rw [hfy]; constructor <;> linarith [hs.1, hs.2, hab.1, hab.2])
      (fun u hu p hp hmem => htube y hy u (hsub hu) p hp (D.smallBall_subset_image_ball p hp hmem))
    rw [h s right_mem_uIcc, hfy]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Fin n → ℝ) → M, ∀ y, Ψ y = D.flow (-(y i₀)) (ψ₀ (y - y i₀ • e)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : M → (Fin n → ℝ), ∀ x, Φ x = ψ₀.symm (D.π c x) + (f x - c) • e :=
    ⟨_, fun _ => rfl⟩
  have hmemI : ∀ y ∈ boxSet i₀ ρ L, -(y i₀) ∈ Icc (-(L + ρ)) ρ := fun y hy =>
    ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩
  have hΨlevel : ∀ y ∈ boxSet i₀ ρ L, f (Ψ y) = c + y i₀ := by
    intro y hy
    rw [hΨ, htube_f _ (hbox_face y hy) _ (hmemI y hy)]
    ring
  have hΨΩ : ∀ y ∈ boxSet i₀ ρ L, Ψ y ∈ D.regularFlowDomain c := by
    intro y hy
    refine ⟨by rw [hΨlevel y hy]; constructor <;> linarith [hy.2.1, hy.2.2, hab.1, hab.2],
      fun s hs p hp hmem => ?_⟩
    rw [hΨlevel y hy, add_sub_cancel_left] at hs
    rw [hΨ, D.flow_flow] at hmem
    refine htube _ (hbox_face y hy) (-(y i₀) + s) ?_ p hp
      (D.closedSmallBall_subset_image_ball p hp hmem)
    rw [mem_uIcc] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor <;> linarith [hy.2.1, hy.2.2]
    · constructor <;> linarith [hy.2.1, hy.2.2]
  have hπΨ : ∀ y ∈ boxSet i₀ ρ L, D.π c (Ψ y) = ψ₀ (y - y i₀ • e) := by
    intro y hy
    unfold GradientLikeStrip.π
    rw [hΨlevel y hy, show c + y i₀ - c = y i₀ by ring, hΨ, D.flow_flow, neg_add_cancel,
      D.flow_zero]
  have hΦΨ : ∀ y ∈ boxSet i₀ ρ L, Φ (Ψ y) = y := by
    intro y hy
    rw [hΦ, hπΨ y hy, ψ₀.left_inv (hface (hbox_face y hy)), hΨlevel y hy,
      show c + y i₀ - c = y i₀ by ring, sub_add_cancel]
  have hbox_open : IsOpen (boxSet i₀ ρ L) := by
    have hEq : boxSet i₀ ρ L = (⋂ j, {y : Fin n → ℝ | j ≠ i₀ → |y j| < ρ}) ∩
        ({y | -ρ < y i₀} ∩ {y | y i₀ < L + ρ}) := by
      ext y
      simp [boxSet]
    rw [hEq]
    refine (isOpen_iInter_of_finite fun j => ?_).inter
      ((isOpen_lt continuous_const (continuous_apply i₀)).inter
        (isOpen_lt (continuous_apply i₀) continuous_const))
    by_cases hj : j = i₀
    · simp [hj]
    · simpa [hj] using isOpen_lt ((continuous_apply j).abs) continuous_const
  set O : Set M := D.regularFlowDomain c ∩ D.π c ⁻¹' ψ₀.target with hO
  have hOopen : IsOpen O :=
    (D.isOpen_regularFlowDomain hfs.continuous c).inter (ψ₀.open_target.preimage (D.continuous_π hfs c))
  have hΦsm : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ Φ O := by
    rw [funext hΦ]
    refine ContMDiffOn.add ?_ ?_
    · exact hψ₀s.comp (D.contMDiff_π hfs c).contMDiffOn (fun x hx => hx.2)
    · exact ((hfs.sub contMDiff_const).smul contMDiff_const).contMDiffOn
  set T : Set M := O ∩ Φ ⁻¹' boxSet i₀ ρ L with hT
  have hTopen : IsOpen T := hΦsm.continuousOn.isOpen_inter_preimage hOopen hbox_open
  have hΨT : MapsTo Ψ (boxSet i₀ ρ L) T := by
    intro y hy
    refine ⟨⟨hΨΩ y hy, ?_⟩, ?_⟩
    · change D.π c (Ψ y) ∈ ψ₀.target
      rw [hπΨ y hy]
      exact ψ₀.map_source (hface (hbox_face y hy))
    · change Φ (Ψ y) ∈ boxSet i₀ ρ L
      rw [hΦΨ y hy]
      exact hy
  have hΦT : MapsTo Φ T (boxSet i₀ ρ L) := fun x hx => hx.2
  have hΨΦ : ∀ x ∈ T, Ψ (Φ x) = x := by
    intro x hx
    obtain ⟨⟨hxΩ, hxt⟩, -⟩ := hx
    have hxt' : D.π c x ∈ ψ₀.target := hxt
    have hw_src : ψ₀.symm (D.π c x) ∈ ψ₀.source := ψ₀.map_target hxt'
    have hw0 : ψ₀.symm (D.π c x) i₀ = 0 := by
      have h := hψ₀f _ hw_src
      rw [ψ₀.right_inv hxt', GradientLikeStrip.f_π hfs hcI hxΩ] at h
      linarith
    have hΦi : Φ x i₀ = f x - c := by
      rw [hΦ, Pi.add_apply, Pi.smul_apply, hw0, he_i, smul_eq_mul, mul_one, zero_add]
    have hΦproj : Φ x - Φ x i₀ • e = ψ₀.symm (D.π c x) := by
      rw [hΦi, hΦ, add_sub_cancel_right]
    rw [hΨ, hΦproj, hΦi, ψ₀.right_inv hxt']
    unfold GradientLikeStrip.π
    exact D.flow_neg_flow x _
  have hΨsm : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ Ψ (boxSet i₀ ρ L) := by
    rw [funext hΨ]
    have h1 : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun y : Fin n → ℝ => (-(y i₀), ψ₀ (y - y i₀ • e))) (boxSet i₀ ρ L) := by
      refine ContMDiffOn.prodMk ?_ ?_
      · exact (contDiff_apply ℝ ℝ i₀).neg.contMDiff.contMDiffOn
      · refine hψ₀.comp ?_ (fun y hy => hface (hbox_face y hy))
        exact (contDiff_id.sub ((contDiff_apply ℝ ℝ i₀).smul contDiff_const)).contMDiff.contMDiffOn
    exact D.contMDiff_flow_joint.comp_contMDiffOn h1
  obtain ⟨E, hEs, -, hEΨ, -, hEsm, hEsms⟩ :=
    exists_openPartialHomeomorph_of_inverse (I := I) hbox_open hTopen hΨT hΦT hΦΨ hΨΦ hΨsm
      (hΦsm.mono inter_subset_left)
  have h0box : (0 : Fin n → ℝ) ∈ boxSet i₀ ρ L :=
    ⟨fun j _ => by simpa using hρ, by simp; linarith, by simp; linarith⟩
  refine ⟨{
      ψ := E
      i₀ := i₀
      map_zero := ?_
      box_subset := hEs.symm.subset
      smooth := hEsm
      smooth_symm := hEsms
      level := ?_
      vertical := ?_
      avoid := ?_ }⟩
  · rw [hEΨ 0 h0box, hΨ]
    simp [hψ₀0]
  · intro y hy
    rw [hEΨ y hy]
    exact hΨlevel y hy
  · intro y hy s hys
    rw [← he] at hys ⊢
    rw [hEΨ y hy, hEΨ _ hys, hΨ, hΨ, D.flow_flow]
    have h1 : (y - s • e) i₀ = y i₀ - s := by
      rw [Pi.sub_apply, Pi.smul_apply, he_i, smul_eq_mul, mul_one]
    rw [h1, show y - s • e - (y i₀ - s) • e = y - y i₀ • e by rw [sub_smul]; abel,
      show -(y i₀) + s = -(y i₀ - s) by ring]
  · intro y hy p hp
    rw [hEΨ y hy, hΨ]
    exact htube _ (hbox_face y hy) _ (hmemI y hy) p hp

theorem exists_level_flow_box (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit) {x₀ : M}
    {c L : ℝ} (hx₀ : f x₀ = c) (hL : 0 < L) (hab : a < c ∧ c + L < b)
    (hfree : ∀ s ∈ Icc (-L) 0, ∀ p (hp : p ∈ crit),
      D.flow s x₀ ∉ closure ((D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'))
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ a < c - ρ ∧ c + L + ρ < b ∧ Nonempty (FlowBox D x₀ c L ρ) := by
  classical
  set S : Set (ℝ × M) := {q | ∀ p : crit, D.flow q.1 q.2 ∉
    closure ((D.chart p p.2).χ '' Metric.ball 0 (D.chart p p.2).R')} with hS
  have hSo : IsOpen S := by
    rw [hS, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun p =>
      isClosed_closure.isOpen_compl.preimage D.continuous_flow_joint
  have hsub : Icc (-L) 0 ×ˢ ({x₀} : Set M) ⊆ S := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    simp only [mem_singleton_iff] at hx
    subst hx
    intro p
    exact hfree s hs p p.2
  obtain ⟨u, V, hu, hV, hIu, hxV, huV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hSo hsub
  have hx₀V : x₀ ∈ V := hxV rfl
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hu (-L) (hIu ⟨le_rfl, by linarith⟩)
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.1 hu 0 (hIu ⟨by linarith, le_rfl⟩)
  have hx₀crit : x₀ ∉ crit := by
    intro hx
    have h0 := hfree 0 ⟨by linarith, le_rfl⟩ x₀ hx
    rw [D.flow_zero] at h0
    exact h0 (subset_closure (D.chart x₀ hx).p_mem_image_ball)
  have hnc : ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x₀ := by
    intro hc
    have hlt := D.neg x₀ (by
      change f x₀ ∈ Icc a b
      rw [hx₀]; exact ⟨hab.1.le, by linarith⟩) hx₀crit
    unfold DifferentialGeometry.Topology.Morse.IsCriticalPointAt at hc
    rw [hc] at hlt
    simp at hlt
  obtain ⟨ψ₀, i₀, r, hr, hball, hψ₀0, hψ₀, hψ₀s, hψ₀f⟩ := exists_levelChart hf.smooth hnc
  have hnhds : ψ₀.source ∩ ψ₀ ⁻¹' V ∈ 𝓝 (0 : Fin n → ℝ) := by
    have h0s : (0 : Fin n → ℝ) ∈ ψ₀.source := hball (Metric.mem_ball_self hr)
    refine Filter.inter_mem (ψ₀.open_source.mem_nhds h0s) ?_
    exact (ψ₀.continuousAt h0s).preimage_mem_nhds (hV.mem_nhds (by rw [hψ₀0]; exact hx₀V))
  obtain ⟨r', hr', hr'sub⟩ := Metric.mem_nhds_iff.1 hnhds
  set ρ : ℝ := min (min ρ₀ (min ε₁ ε₂ / 2)) (min r' (min ((c - a) / 2) ((b - (c + L)) / 2)))
    with hρdef
  have hε : 0 < min ε₁ ε₂ / 2 := by positivity
  have hca : 0 < (c - a) / 2 := by linarith [hab.1]
  have hcb : 0 < (b - (c + L)) / 2 := by linarith [hab.2]
  have hρ : 0 < ρ := by
    simp only [hρdef, lt_min_iff]
    exact ⟨⟨hρ₀, hε⟩, hr', hca, hcb⟩
  have hρ1 : ρ ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ min ε₁ ε₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ r' := (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ (c - a) / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ5 : ρ ≤ (b - (c + L)) / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hm1 : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
  have hm2 : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
  have hab' : a < c - ρ ∧ c + L + ρ < b := ⟨by linarith, by linarith⟩
  have hfaceBall : bottomFace i₀ ρ ⊆ Metric.ball 0 r' := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_lt_of_le ((pi_norm_lt_iff hρ).2 fun j => ?_) hρ3
    by_cases hj : j = i₀
    · subst hj; rw [hy.2, norm_zero]; exact hρ
    · rw [Real.norm_eq_abs]; exact hy.1 j hj
  have hface : bottomFace i₀ ρ ⊆ ψ₀.source := fun y hy => (hr'sub (hfaceBall hy)).1
  have hfV : ∀ y ∈ bottomFace i₀ ρ, ψ₀ y ∈ V := fun y hy => (hr'sub (hfaceBall hy)).2
  have htube : ∀ y ∈ bottomFace i₀ ρ, ∀ s ∈ Icc (-(L + ρ)) ρ, ∀ p (hp : p ∈ crit),
      D.flow s (ψ₀ y) ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' := by
    intro y hy s hs p hp hmem
    have hsu : s ∈ u := by
      by_cases h1 : s < -L
      · apply hb₁
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1]
      · by_cases h2 : 0 < s
        · apply hb₂
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.2]
        · exact hIu ⟨not_lt.1 h1, not_lt.1 h2⟩
    have hSmem : (s, ψ₀ y) ∈ S := huV ⟨hsu, hfV y hy⟩
    exact hSmem ⟨p, hp⟩ (subset_closure hmem)
  refine ⟨ρ, hρ, hρ1, hab'.1, hab'.2, ?_⟩
  exact exists_flowBox_of_levelChart hf D hx₀ hL hρ hab' ψ₀ i₀ hψ₀ hψ₀s hψ₀0
    (fun y hy => by rw [hψ₀f y hy, hx₀]) hface htube

end

end DifferentialGeometry.Topology.Morse
