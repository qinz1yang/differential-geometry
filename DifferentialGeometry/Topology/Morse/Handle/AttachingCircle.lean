import DifferentialGeometry.Topology.Morse.Handle.Partners.PartnerSard

set_option autoImplicit false

open Set Filter Function

namespace DifferentialGeometry.Topology.Morse

open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Topology.IndexOnePartner
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart)

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
variable {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem leftLoop_mem_bottomFace {f₁ : M → ℝ} {crit₁ : Finset M} (hf₁ : MorseStrip I f₁ a b)
    (D : GradientLikeStrip I f a b crit) (D₁ : GradientLikeStrip I f₁ a b crit₁) {x₀ : M}
    {c L ρ : ℝ} (B : FlowBox D x₀ c L ρ) (hL : 0 < L) (hρ : 0 < ρ)
    (hab : a < c - ρ ∧ c + L + ρ < b)
    (hf₁eq : ∀ x, x ∉ B.ψ '' midBox B.i₀ ρ L → f₁ x = f x)
    (hf₁mid : ∀ y ∈ midBox B.i₀ ρ L, c < f₁ (B.ψ y))
    (hV : ∀ x, x ∉ B.ψ '' midBox B.i₀ ρ L → D₁.V x = D.V x) {q : M} (hq : q ∈ crit₁) {ε : ℝ}
    (hε : 0 < ε) (hεq : (D₁.chart q hq).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D₁.rm q hq ^ 2)
    (hchart : (D₁.chart q hq).χ '' Metric.ball 0 (D₁.chart q hq).R' ⊆ B.ψ '' midBox B.i₀ ρ L)
    (hothers : ∀ x (hx : x ∈ crit₁), x ≠ q → ∀ y ∈ D₁.closedSmallBall x hx,
      y ∈ B.ψ '' boxSet B.i₀ ρ L → f₁ q - ε < f₁ y) :
    ∀ y ∈ (D₁.chart q hq).leftModelSphere ε,
      (∀ s ∈ Icc 0 (f₁ q - ε - c), ∀ x (hx : x ∈ crit₁),
        D₁.flow s ((D₁.chart q hq).χ y) ∉ D₁.closedSmallBall x hx) ∧
      D₁.flow (f₁ q - ε - c) ((D₁.chart q hq).χ y) ∈ B.ψ '' bottomFace B.i₀ ρ := by
  classical
  intro y hy
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁ := hf₁.smooth
  have hrmpos := D₁.rm_pos q hq
  have hrmR := (D₁.hrm q hq).2
  have hRsq : 2 * ε ≤ (D₁.chart q hq).R ^ 2 := by nlinarith only [hεq.2, hrmpos, hrmR, hε]
  have hyR := (D₁.chart q hq).morseNorm_le_R_of_mem_leftModelSphere hRsq hy
  have hyball := (D₁.chart q hq).mem_ball_of_le hyR
  have hfx : f₁ ((D₁.chart q hq).χ y) = f₁ q - ε :=
    (D₁.chart q hq).f_chart_of_mem_leftModelSphere hRsq hy
  have hxmid : (D₁.chart q hq).χ y ∈ B.ψ '' midBox B.i₀ ρ L :=
    hchart (mem_image_of_mem _ hyball)
  have hxstrip : f₁ ((D₁.chart q hq).χ y) ∈ Ioo a b := D₁.inStrip q hq (mem_image_of_mem _ hyball)
  have hcx : c < f₁ ((D₁.chart q hq).χ y) := by
    obtain ⟨w, hw, hwx⟩ := hxmid
    rw [← hwx]
    exact hf₁mid w hw
  set x := (D₁.chart q hq).χ y with hxdef
  have hT : 0 < f₁ q - ε - c := by linarith
  set e : Fin n → ℝ := Pi.single B.i₀ (1 : ℝ) with he
  have hci : ∀ (z : Fin n → ℝ) (s : ℝ), (z - s • e) B.i₀ = z B.i₀ - s := by
    intro z s
    simp [he]
  have hcj : ∀ (z : Fin n → ℝ) (s : ℝ) (j : Fin n), j ≠ B.i₀ → (z - s • e) j = z j := by
    intro z s j hj
    simp [he, hj]
  have hmid_box : midBox B.i₀ ρ L ⊆ boxSet B.i₀ ρ L := by
    intro z hz
    refine ⟨fun j hj => by linarith [hz.1 j hj], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hinj : ∀ z w, z ∈ boxSet B.i₀ ρ L → w ∈ boxSet B.i₀ ρ L → B.ψ z = B.ψ w → z = w :=
    fun z w hz hw h => B.ψ.injOn (B.box_subset hz) (B.box_subset hw) h
  have hnotmid : ∀ z ∈ boxSet B.i₀ ρ L, z ∉ midBox B.i₀ ρ L → B.ψ z ∉ B.ψ '' midBox B.i₀ ρ L := by
    rintro z hz hzm ⟨w, hw, hwz⟩
    exact hzm (hinj w z (hmid_box hw) hz hwz ▸ hw)
  set W₀ : Set (Fin n → ℝ) :=
    {z | (∀ j, j ≠ B.i₀ → |z j| < 3 * ρ / 4) ∧ -(ρ / 2) < z B.i₀ ∧ z B.i₀ < 7 * L / 8} with hW₀
  set K₀ : Set (Fin n → ℝ) := Set.pi univ (fun j => if j = B.i₀ then Icc (-(ρ / 2)) (7 * L / 8)
    else Icc (-(3 * ρ / 4)) (3 * ρ / 4)) with hK₀
  have hK₀mem : ∀ z ∈ K₀, (∀ j, j ≠ B.i₀ → |z j| ≤ 3 * ρ / 4) ∧ -(ρ / 2) ≤ z B.i₀ ∧
      z B.i₀ ≤ 7 * L / 8 := by
    intro z hz
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · have h := hz j (mem_univ _)
      simp only [hj, ite_false] at h
      exact abs_le.2 h
    · have h := hz B.i₀ (mem_univ _)
      simp only [ite_true] at h
      exact h.1
    · have h := hz B.i₀ (mem_univ _)
      simp only [ite_true] at h
      exact h.2
  have hW₀K₀ : W₀ ⊆ K₀ := by
    intro z hz j _
    by_cases hj : j = B.i₀
    · subst hj
      simp only [ite_true]
      exact ⟨hz.2.1.le, hz.2.2.le⟩
    · simp only [hj, ite_false]
      exact abs_le.1 (hz.1 j hj).le
  have hK₀box : K₀ ⊆ boxSet B.i₀ ρ L := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hK₀mem z hz
    exact ⟨fun j hj => by linarith [h1 j hj], by linarith, by linarith⟩
  have hmidW₀ : midBox B.i₀ ρ L ⊆ W₀ := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
  have hW₀open : IsOpen W₀ := by
    have hEq : W₀ = (⋂ j, {z : Fin n → ℝ | j ≠ B.i₀ → |z j| < 3 * ρ / 4}) ∩
        ({z | -(ρ / 2) < z B.i₀} ∩ {z | z B.i₀ < 7 * L / 8}) := by
      ext z
      simp [hW₀]
    rw [hEq]
    refine (isOpen_iInter_of_finite fun j => ?_).inter
      ((isOpen_lt continuous_const (continuous_apply B.i₀)).inter
        (isOpen_lt (continuous_apply B.i₀) continuous_const))
    by_cases hj : j = B.i₀
    · simp [hj]
    · simpa [hj] using isOpen_lt ((continuous_apply j).abs) continuous_const
  have hK₀compact : IsCompact K₀ :=
    isCompact_univ_pi fun j => by split_ifs <;> exact isCompact_Icc
  have hWopen : IsOpen (B.ψ '' W₀) :=
    B.ψ.isOpen_image_of_subset_source hW₀open ((hW₀K₀.trans hK₀box).trans B.box_subset)
  have hKclosed : IsClosed (B.ψ '' K₀) :=
    (hK₀compact.image_of_continuousOn
      (B.ψ.continuousOn.mono (hK₀box.trans B.box_subset))).isClosed
  have hxW : x ∈ B.ψ '' W₀ := image_mono hmidW₀ hxmid
  have hlev_out : ∀ z ∈ boxSet B.i₀ ρ L, z ∉ midBox B.i₀ ρ L → f₁ (B.ψ z) = c + z B.i₀ := by
    intro z hz hzm
    rw [hf₁eq _ (hnotmid z hz hzm)]
    exact B.level z hz
  have hstay : ∀ s ∈ Icc 0 (f₁ q - ε - c), D₁.flow s x ∈ B.ψ '' W₀ := by
    by_contra hcon
    push Not at hcon
    set S : Set ℝ := Icc 0 (f₁ q - ε - c) ∩ {s | D₁.flow s x ∉ B.ψ '' W₀} with hS
    have hSclosed : IsClosed S :=
      isClosed_Icc.inter (hWopen.isClosed_compl.preimage (D₁.continuous_flow_curve x))
    have hSne : S.Nonempty := by
      obtain ⟨s, hs, hsW⟩ := hcon
      exact ⟨s, hs, hsW⟩
    have hbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    set t₁ := sInf S with ht₁
    have ht₁S : t₁ ∈ S := hSclosed.csInf_mem hSne hbdd
    have hbefore : ∀ s ∈ Ico 0 t₁, D₁.flow s x ∈ B.ψ '' W₀ := by
      intro s hs
      by_contra hsW
      have hsS : s ∈ S := ⟨⟨hs.1, by linarith [hs.2, ht₁S.1.2]⟩, hsW⟩
      linarith [csInf_le hbdd hsS, hs.2]
    have ht₁pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁S.1.1 with h | h
      · exfalso
        apply ht₁S.2
        rw [← h, D₁.flow_zero]
        exact hxW
      · exact h
    have hK : D₁.flow t₁ x ∈ B.ψ '' K₀ := by
      have hQ : IsClosed {s : ℝ | D₁.flow s x ∈ B.ψ '' K₀} :=
        hKclosed.preimage (D₁.continuous_flow_curve x)
      have hsub : Ico 0 t₁ ⊆ {s : ℝ | D₁.flow s x ∈ B.ψ '' K₀} := fun s hs =>
        image_mono hW₀K₀ (hbefore s hs)
      have hcl := closure_minimal hsub hQ
      rw [closure_Ico ht₁pos.ne] at hcl
      exact hcl ⟨ht₁pos.le, le_rfl⟩
    obtain ⟨z, hzK, hzx⟩ := hK
    have hzbox := hK₀box hzK
    obtain ⟨hz1, hz2, hz3⟩ := hK₀mem z hzK
    have hzW : z ∉ W₀ := by
      intro hzW
      apply ht₁S.2
      rw [← hzx]
      exact mem_image_of_mem _ hzW
    have hflev : f₁ x - t₁ ≤ f₁ (D₁.flow t₁ x) :=
      GradientLikeStrip.sub_le_f_flow (D := D₁) hfs x ht₁pos.le
    rcases eq_or_lt_of_le hz2 with hzb | hzb
    · have hzm : z ∉ midBox B.i₀ ρ L := fun hm => by linarith [hm.2.1]
      have h1 := hlev_out z hzbox hzm
      rw [hzx, ← hzb] at h1
      linarith [ht₁S.1.2]
    · have hback : ∀ s : ℝ, s ≤ 0 → z - s • e ∉ W₀ := by
        intro s hs hmem
        apply hzW
        refine ⟨fun j hj => ?_, hzb, ?_⟩
        · have := hmem.1 j hj
          rwa [hcj z s j hj] at this
        · have := hmem.2.2
          rw [hci] at this
          linarith
      set δ := min t₁ (L / 8) with hδ
      have hδpos : 0 < δ := lt_min ht₁pos (by linarith)
      have hδt : δ ≤ t₁ := min_le_left _ _
      have hδL : δ ≤ L / 8 := min_le_right _ _
      have hmembox : ∀ s : ℝ, s ∈ uIcc 0 (-δ) → z - s • e ∈ boxSet B.i₀ ρ L := by
        intro s hs
        rw [uIcc_of_ge (by linarith)] at hs
        refine ⟨fun j hj => ?_, ?_, ?_⟩
        · rw [hcj z s j hj]
          linarith [hz1 j hj]
        · rw [hci]
          linarith [hs.2]
        · rw [hci]
          linarith [hs.1]
      have hagree := flow_eq_of_agree_along D D₁ (x := B.ψ z) (T := -δ) (by
        intro s hs
        rw [B.vertical z hzbox s (hmembox s hs)]
        refine hV _ (hnotmid _ (hmembox s hs) fun hm => ?_)
        rw [uIcc_of_ge (by linarith)] at hs
        exact hback s hs.2 (hmidW₀ hm))
      rw [B.vertical z hzbox (-δ) (hmembox (-δ) right_mem_uIcc), hzx, D₁.flow_flow] at hagree
      have hin := hbefore (t₁ + -δ) ⟨by linarith, by linarith⟩
      rw [hagree] at hin
      obtain ⟨w, hw, hwz⟩ := hin
      have := hinj w _ (hK₀box (hW₀K₀ hw)) (hmembox (-δ) right_mem_uIcc) hwz
      exact hback (-δ) (by linarith) (this ▸ hw)
  have hfree : ∀ s ∈ Icc 0 (f₁ q - ε - c), ∀ x' (hx' : x' ∈ crit₁),
      D₁.flow s x ∉ D₁.closedSmallBall x' hx' := by
    intro s hs x' hx' hmem
    have hle : f₁ (D₁.flow s x) ≤ f₁ x := GradientLikeStrip.f_flow_le (D := D₁) hfs x hs.1
    by_cases hx'q : x' = q
    · subst hx'q
      obtain ⟨w, hw, hwx⟩ := hmem
      have hw' : morseNorm n w ≤ (D₁.chart x' hq).R := by
        linarith [D₁.r₀_lt_R x' hq, (show morseNorm n w ≤ (D₁.chart x' hq).r₀ from hw)]
      have hnf := (D₁.chart x' hq).hnorm w hw'
      rw [DifferentialGeometry.Topology.Morse.CellAttachment.morseNormalForm_split] at hnf
      have hsq := DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm_sq_eq_negPart_add_posPart (D₁.chart x' hq).hk w
      have hw2 : morseNorm n w ^ 2 ≤ (D₁.chart x' hq).r₀ ^ 2 :=
        pow_le_pow_left₀ (ModelField.morseNorm_nonneg w) hw 2
      rw [hwx] at hnf
      nlinarith only [hnf, hwx, hle, hfx, hxdef, hsq, hw2, hw, hεq.1,
        sq_nonneg ‖posPart (D₁.chart x' hq).hk w‖]
    · have hbox : D₁.flow s x ∈ B.ψ '' boxSet B.i₀ ρ L :=
        image_mono (hW₀K₀.trans hK₀box) (hstay s hs)
      have := hothers x' hx' hx'q _ hmem hbox
      linarith
  refine ⟨hfree, ?_⟩
  have hunit : ∀ s ∈ Icc 0 (f₁ q - ε - c), D₁.flow s x ∈ D₁.unitRegion := by
    intro s hs
    refine ⟨⟨?_, ?_⟩, fun p hp hsb => hfree s hs p hp (D₁.smallBall_subset_closedSmallBall p hp hsb)⟩
    · linarith [GradientLikeStrip.sub_le_f_flow (D := D₁) hfs x hs.1, hs.2, hab.1, hρ]
    · linarith [GradientLikeStrip.f_flow_le (D := D₁) hfs x hs.1, hxstrip.2]
  have hlevT := GradientLikeStrip.f_flow_eq_sub (D := D₁) hfs hT.le hunit _
    (right_mem_Icc.2 hT.le)
  obtain ⟨z, hzW, hzx⟩ := hstay _ (right_mem_Icc.2 hT.le)
  have hzbox := hK₀box (hW₀K₀ hzW)
  by_cases hzm : z ∈ midBox B.i₀ ρ L
  · have := hf₁mid z hzm
    rw [hzx, hlevT] at this
    linarith
  · have h1 := hlev_out z hzbox hzm
    rw [hzx, hlevT] at h1
    refine ⟨z, ⟨fun j hj => by linarith [hzW.1 j hj], by linarith⟩, hzx⟩

theorem isLevelLoop_leftLoop (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (D : GradientLikeStrip I f a b crit) {q : M} (hq : q ∈ crit) (hk : (D.chart q hq).k = 2)
    {ε c : ℝ} (hε : 0 < ε) (hεR : 2 * ε ≤ (D.chart q hq).R ^ 2) (hc : a ≤ c)
    (hcq : c ≤ f q - ε)
    (hfree : ∀ y ∈ (D.chart q hq).leftModelSphere ε, ∀ s ∈ Icc 0 (f q - ε - c),
      ∀ x (hx : x ∈ crit), D.flow s ((D.chart q hq).χ y) ∉ D.closedSmallBall x hx) :
    isLevelLoop I f c (leftLoop D q hq hk ε c) := by
  classical
  have hdef : ∀ t, leftLoop D q hq hk ε c t = D.flow (f q - ε - c) ((D.chart q hq).χ
      ((D.chart q hq).sphereParam ε (fun i => circ2 t (Fin.cast hk i)))) := fun t => rfl
  have hcirc0 : ∀ t, circ2 t 0 = Real.cos (2 * Real.pi * t) := fun t => by simp [circ2]
  have hcirc1 : ∀ t, circ2 t 1 = Real.sin (2 * Real.pi * t) := fun t => by simp [circ2]
  have hw0 : ∀ t, (fun i : Fin (D.chart q hq).k => circ2 t (Fin.cast hk i)) ≠ 0 := by
    intro t h
    have h0 := congrFun h (Fin.cast hk.symm 0)
    have h1 := congrFun h (Fin.cast hk.symm 1)
    simp only [Fin.cast_cast, Fin.cast_eq_self, Pi.zero_apply] at h0 h1
    rw [hcirc0] at h0
    rw [hcirc1] at h1
    nlinarith only [h0, h1, Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
  have hnorm1 : ∀ t, ‖(D.chart q hq).toE (fun i => circ2 t (Fin.cast hk i))‖ = 1 := by
    intro t
    rw [EuclideanSpace.norm_eq]
    have hs : ∑ i : Fin (D.chart q hq).k,
        ‖((D.chart q hq).toE (fun i => circ2 t (Fin.cast hk i))).ofLp i‖ ^ 2 =
        ∑ j : Fin 2, (circ2 t j) ^ 2 :=
      Fintype.sum_equiv (finCongr hk) _ _ (fun i => by
        simp [MorseNormalChart.toE])
    rw [hs, Fin.sum_univ_two, hcirc0, hcirc1, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  set L : Fin 2 → (Fin n → ℝ) →L[ℝ] ℝ := fun j =>
    (EuclideanSpace.proj (Fin.cast hk.symm j)).comp (ModelField.negPartL (D.chart q hq).hk)
    with hL
  have hLsp : ∀ t (j : Fin 2),
      L j ((D.chart q hq).sphereParam ε (fun i => circ2 t (Fin.cast hk i))) =
        Real.sqrt (2 * ε) * circ2 t j := by
    intro t j
    simp only [hL, ContinuousLinearMap.comp_apply, ModelField.negPartL_apply,
      MorseNormalChart.negPart_sphereParam, hnorm1, div_one]
    simp [MorseNormalChart.toE]
  have hmem : ∀ t, (D.chart q hq).sphereParam ε (fun i => circ2 t (Fin.cast hk i)) ∈
      (D.chart q hq).leftModelSphere ε := fun t =>
    (D.chart q hq).sphereParam_mem_leftModelSphere hε.le (hw0 t)
  have hball : ∀ t, (D.chart q hq).sphereParam ε (fun i => circ2 t (Fin.cast hk i)) ∈
      Metric.ball (0 : Fin n → ℝ) (D.chart q hq).R' := fun t =>
    (D.chart q hq).mem_ball_of_le ((D.chart q hq).morseNorm_sphereParam_le hε.le hεR (hw0 t))
  have hsqrt : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.2 (by linarith)
  have hwsmooth : ContDiff ℝ ∞ (fun t : ℝ => (fun i : Fin (D.chart q hq).k =>
      circ2 t (Fin.cast hk i))) := by
    refine contDiff_pi.2 fun i => ?_
    generalize Fin.cast hk i = j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hcirc0]
      fun_prop
    · simp only [Fin.mk_one, Fin.isValue, hcirc1]
      fun_prop
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (leftLoop D q hq hk ε c) := by
    intro t
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun t => (D.chart q hq).sphereParam ε (fun i => circ2 t (Fin.cast hk i))) t :=
      contMDiffAt_iff_contDiffAt.2
        (((D.chart q hq).contDiffAt_sphereParam ε (hw0 t)).comp (f := fun t : ℝ =>
          (fun i : Fin (D.chart q hq).k => circ2 t (Fin.cast hk i))) t hwsmooth.contDiffAt)
    have h2 := ((D.chart q hq).contMDiffAt_chart (hball t)).comp t h1
    exact ((D.contMDiff_flow (f q - ε - c)).contMDiffAt).comp t h2
  have hback : ∀ (j : Fin 2) t, L j ((D.chart q hq).χ.symm
      (D.flow (-(f q - ε - c)) (leftLoop D q hq hk ε c t))) = Real.sqrt (2 * ε) * circ2 t j := by
    intro j t
    rw [hdef, D.flow_neg_flow, (D.chart q hq).χ.left_inv ((D.chart q hq).hball (hball t)), hLsp]
  refine ⟨fun t => ?_, hsmooth, fun t => ?_, fun t t' htt => ?_, fun t => ?_⟩
  · have hper : circ2 (t + 1) = circ2 t := by
      simp only [circ2, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [hdef, hdef, hper]
  · intro h0
    have hder : ∀ j : Fin 2, deriv (fun t => Real.sqrt (2 * ε) * circ2 t j) t = 0 := by
      intro j
      have hLm : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => L j ((D.chart q hq).χ.symm
          (D.flow (-(f q - ε - c)) x))) (leftLoop D q hq hk ε c t) := by
        have hx : D.flow (-(f q - ε - c)) (leftLoop D q hq hk ε c t) ∈
            (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' := by
          rw [hdef, D.flow_neg_flow]
          exact mem_image_of_mem _ (hball t)
        have h1 := (D.chart q hq).contMDiffAt_symm hx
        have h2 := h1.comp (leftLoop D q hq hk ε c t)
          ((D.contMDiff_flow (-(f q - ε - c))).contMDiffAt)
        have h3 := ((L j).contMDiff.contMDiffAt).comp (leftLoop D q hq hk ε c t) h2
        exact h3.mdifferentiableAt (by simp)
      have hgm : MDifferentiableAt 𝓘(ℝ, ℝ) I (leftLoop D q hq hk ε c) t :=
        (hsmooth t).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp t hLm hgm
      have hfun : ((fun x => L j ((D.chart q hq).χ.symm (D.flow (-(f q - ε - c)) x))) ∘
          leftLoop D q hq hk ε c) = fun t => Real.sqrt (2 * ε) * circ2 t j :=
        funext fun t => hback j t
      rw [hfun, mfderiv_eq_fderiv] at hcomp
      rw [← fderiv_apply_one_eq_deriv]
      have h0' := congrArg (mfderiv I 𝓘(ℝ, ℝ) (fun x => L j ((D.chart q hq).χ.symm
        (D.flow (-(f q - ε - c)) x))) (leftLoop D q hq hk ε c t)) h0
      rw [map_zero] at h0'
      exact (DFunLike.congr_fun hcomp (1 : ℝ)).trans h0'
    have hd0 : HasDerivAt (fun t => Real.sqrt (2 * ε) * circ2 t 0)
        (Real.sqrt (2 * ε) * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi))) t := by
      simp only [hcirc0]
      exact (((hasDerivAt_id t).const_mul (2 * Real.pi)).cos.const_mul _).congr_deriv (by simp only [id]; ring)
    have hd1 : HasDerivAt (fun t => Real.sqrt (2 * ε) * circ2 t 1)
        (Real.sqrt (2 * ε) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) t := by
      simp only [hcirc1]
      exact (((hasDerivAt_id t).const_mul (2 * Real.pi)).sin.const_mul _).congr_deriv (by simp only [id]; ring)
    have e0 := hder 0
    have e1 := hder 1
    rw [hd0.deriv] at e0
    rw [hd1.deriv] at e1
    have hpi : 0 < 2 * Real.pi := by positivity
    have s0 : Real.sin (2 * Real.pi * t) = 0 := by
      rcases mul_eq_zero.1 e0 with h | h
      · exact absurd h hsqrt.ne'
      · rcases mul_eq_zero.1 h with h' | h'
        · linarith
        · exact absurd h' hpi.ne'
    have c0 : Real.cos (2 * Real.pi * t) = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact absurd h hsqrt.ne'
      · rcases mul_eq_zero.1 h with h' | h'
        · exact h'
        · exact absurd h' hpi.ne'
    nlinarith only [s0, c0, Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
  · have hc0 := hback 0 t
    have hc1 := hback 1 t
    rw [htt, hback 0 t'] at hc0
    rw [htt, hback 1 t'] at hc1
    rw [hcirc0, hcirc0] at hc0
    rw [hcirc1, hcirc1] at hc1
    have hcos := mul_left_cancel₀ hsqrt.ne' hc0
    have hsin := mul_left_cancel₀ hsqrt.ne' hc1
    obtain ⟨k, hk'⟩ := Real.cos_eq_cos_iff.1 hcos.symm
    obtain ⟨m, hm⟩ := Real.sin_eq_sin_iff.1 hsin.symm
    have hpi : 0 < Real.pi := Real.pi_pos
    rcases hk' with h | h
    · refine ⟨k, ?_⟩
      have : 2 * Real.pi * (t' - t - k) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · linarith
    · rcases hm with h' | h'
      · refine ⟨m, ?_⟩
        have : 2 * Real.pi * (t' - t - m) = 0 := by linarith
        rcases mul_eq_zero.1 this with h'' | h''
        · linarith
        · linarith
      · exfalso
        have : (2 * (k : ℝ) - (2 * m + 1)) * Real.pi = 0 := by linarith
        rcases mul_eq_zero.1 this with h'' | h''
        · have hkm : (2 * k - (2 * m + 1) : ℤ) = 0 := by exact_mod_cast h''
          omega
        · linarith
  · have hfx := (D.chart q hq).f_chart_of_mem_leftModelSphere hεR (hmem t)
    have hq' := D.f_mem_Ioo q hq
    have hT : 0 ≤ f q - ε - c := by linarith
    have key := D.f_flow_eq_sub_of_avoid_uIcc hf
      (x := (D.chart q hq).χ ((D.chart q hq).sphereParam ε (fun i => circ2 t (Fin.cast hk i))))
      (T := f q - ε - c) (by rw [hfx]; constructor <;> linarith [hq'.2])
      (by rw [hfx]; constructor <;> linarith [hq'.2])
      (fun s hs x hx hmem' => hfree _ (hmem t) s (by rwa [uIcc_of_le hT] at hs) x hx
        (D.smallBall_subset_closedSmallBall x hx hmem'))
      (f q - ε - c) right_mem_uIcc
    rw [hdef, key, hfx]
    ring

theorem isLevelLoop_leftSphereLoop (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (D : GradientLikeStrip I f a b crit) {q : M} (hq : q ∈ crit) (hk : (D.chart q hq).k = 2)
    {ε c : ℝ} (hε : 0 < ε) (hεR : 2 * ε ≤ (D.chart q hq).R ^ 2) (hc : a ≤ c)
    (hcq : c ≤ f q - ε)
    (hfree : ∀ y ∈ (D.chart q hq).leftModelSphere ε, ∀ s ∈ Icc 0 (f q - ε - c),
      ∀ x (hx : x ∈ crit), D.flow s ((D.chart q hq).χ y) ∉ D.closedSmallBall x hx) :
    isLevelLoop I f c (leftLoop D q hq hk ε c) :=
  isLevelLoop_leftLoop hf D hq hk hε hεR hc hcq hfree

end

end DifferentialGeometry.Topology.Morse
