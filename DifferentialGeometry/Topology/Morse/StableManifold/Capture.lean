import DifferentialGeometry.Topology.Morse.Strip.TrajectoryCutoff
import DifferentialGeometry.Topology.Morse.Rearrangement.EqualIndexPosition
import DifferentialGeometry.Topology.Morse.Cancellation.Setup.Isolate

set_option autoImplicit false

open Set Filter Function

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart)

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

private theorem exists_shrinkAll_factor (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (D : GradientLikeStrip I f a b crit) {ρ : ℝ} (hρ : 0 < ρ)
    (hle : ∀ p hp, ρ ≤ (D.chart p hp).r₀) :
    ∃ E : GradientLikeStrip I f a b crit,
      (∀ p hp, (E.chart p hp).χ = (D.chart p hp).χ ∧ (E.chart p hp).k = (D.chart p hp).k ∧
        (E.chart p hp).R = (D.chart p hp).R ∧ (E.chart p hp).R' = (D.chart p hp).R') ∧
      (∀ p hp, (E.chart p hp).r₀ = ρ / 2) ∧ (∀ p hp, E.rm p hp = D.rm p hp) ∧
      (∀ x, (∀ p hp, x ∉ (D.chart p hp).χ '' {y | morseNorm n y ≤ (D.chart p hp).r₀ / 2}) →
        E.V x = D.V x) ∧
      ∃ φ : M → ℝ, Continuous φ ∧ (∃ m M₀, 0 < m ∧ ∀ x, m ≤ φ x ∧ φ x ≤ M₀) ∧
        ∀ x, E.V x = φ x • D.V x := by
  classical
  have _hB : I.Boundaryless := inferInstance
  obtain ⟨E, hE1, hE2, hE3, hE4⟩ := GradientLikeStrip.exists_shrinkAll hf D hρ hle
  have hρ2 : (0 : ℝ) < ρ / 2 := by positivity
  set g : ∀ p ∈ crit, (Fin n → ℝ) → ℝ := fun p hp y =>
    ModelField.theta (ρ / 2) y / ModelField.theta (D.chart p hp).r₀ y - 1 with hg
  have hg_smooth : ∀ p hp, ContDiff ℝ ∞ (g p hp) := fun p hp =>
    ((ModelField.contDiff_theta hρ2).div (ModelField.contDiff_theta (D.chart p hp).hr₀)
      (fun y => (ModelField.theta_pos (D.chart p hp).hr₀ y).ne')).sub contDiff_const
  have hg_zero : ∀ p hp y, ¬ morseNorm n y ≤ (D.chart p hp).r₀ / 2 → g p hp y = 0 := by
    intro p hp y hy
    replace hy := not_le.1 hy
    have h1 := hle p hp
    have h2 := (D.chart p hp).hr₀
    simp only [hg]
    rw [ModelField.theta_eq hρ2 (by linarith), ModelField.theta_eq (D.chart p hp).hr₀ hy.le]
    have h3 : 0 < morseNorm n y := by linarith
    have h4 : (morseNorm n y ^ 2)⁻¹ ≠ 0 := by positivity
    rw [div_self h4, sub_self]
  have hKb : ∀ p hp, {y : Fin n → ℝ | morseNorm n y ≤ (D.chart p hp).r₀ / 2} ⊆
      Metric.ball 0 (D.chart p hp).R' := fun p hp y hy =>
    mem_ball_of_morseNorm_lt (lt_of_le_of_lt hy (by
      linarith [D.r₀_lt_rm p hp, D.rm_lt_R' p hp, (D.chart p hp).hr₀]))
  set φ : M → ℝ := fun x => ∏ p ∈ crit.attach, (1 + (D.chart p.1 p.2).pushFun (g p.1 p.2) x)
    with hφ
  have hφc : Continuous φ := continuous_finsetProd _ fun p _ =>
    continuous_const.add ((D.chart p.1 p.2).contMDiff_pushFun (hg_smooth _ _)
      (isCompact_morseNorm_le _) (hKb _ _) (fun y hy => hg_zero _ _ y hy)).continuous
  have hfac_pos : ∀ p hp x, 0 < 1 + (D.chart p hp).pushFun (g p hp) x := by
    intro p hp x
    by_cases hx : x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [MorseNormalChart.pushFun_apply_chart _ hy]
      simp only [hg, add_sub_cancel]
      exact div_pos (ModelField.theta_pos hρ2 y) (ModelField.theta_pos (D.chart p hp).hr₀ y)
    · rw [MorseNormalChart.pushFun_apply_of_notMem _ hx]
      norm_num
  have hφpos : ∀ x, 0 < φ x := fun x => Finset.prod_pos fun p _ => hfac_pos p.1 p.2 x
  have hφone : ∀ x, (∀ p hp, x ∉ (D.chart p hp).χ '' {y | morseNorm n y ≤ (D.chart p hp).r₀ / 2}) →
      φ x = 1 := by
    intro x h
    refine Finset.prod_eq_one fun p _ => ?_
    rw [MorseNormalChart.pushFun_eq_zero_of_notMem_image (fun y hy => hg_zero _ _ y hy) (h p.1 p.2),
      add_zero]
  have hφhalf : ∀ p hp y, morseNorm n y ≤ (D.chart p hp).r₀ / 2 →
      φ ((D.chart p hp).χ y) = 1 + g p hp y := by
    intro p hp y hy
    have hyb := hKb p hp hy
    simp only [hφ]
    rw [Finset.prod_eq_single (⟨p, hp⟩ : {x // x ∈ crit})]
    · exact congrArg _ (MorseNormalChart.pushFun_apply_chart _ hyb)
    · intro q _ hqp
      have hne : p ≠ q.1 := fun h => hqp (Subtype.ext h.symm)
      rw [MorseNormalChart.pushFun_apply_of_notMem _
        (Set.disjoint_left.1 (D.disjoint p hp q.1 q.2 hne) (mem_image_of_mem _ hyb)), add_zero]
    · intro h
      exact absurd (Finset.mem_attach _ _) h
  refine ⟨E, hE1, hE2, hE3, hE4, φ, hφc, ?_, ?_⟩
  · set K : Set M := ⋃ p : {x // x ∈ crit},
      (D.chart p.1 p.2).χ '' {y | morseNorm n y ≤ (D.chart p.1 p.2).r₀ / 2} with hKdef
    have hK : IsCompact K := isCompact_iUnion fun p => D.isCompact_halfBall p.1 p.2
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφc.continuousOn
    obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn
      (hφc.inv₀ fun x => (hφpos x).ne').continuousOn
    refine ⟨(max C' 1)⁻¹, max C 1, by positivity, fun x => ?_⟩
    by_cases hx : x ∈ K
    · have h1 := hC x hx
      have h2 := hC' x hx
      rw [Real.norm_eq_abs] at h1 h2
      have h3 : (φ x)⁻¹ ≤ max C' 1 := (le_abs_self _).trans (h2.trans (le_max_left _ _))
      refine ⟨?_, (le_abs_self _).trans (h1.trans (le_max_left _ _))⟩
      exact inv_le_of_inv_le₀ (hφpos x) h3
    · have hx' : ∀ p hp, x ∉ (D.chart p hp).χ '' {y | morseNorm n y ≤ (D.chart p hp).r₀ / 2} :=
        fun p hp hxp => hx (mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩)
      rw [hφone x hx']
      exact ⟨inv_le_one_of_one_le₀ (le_max_right _ _), le_max_right _ _⟩
  · intro x
    by_cases h : ∀ p hp, x ∉ (D.chart p hp).χ '' {y | morseNorm n y ≤ (D.chart p hp).r₀ / 2}
    · rw [hφone x h, one_smul]
      exact hE4 x h
    · simp only [not_forall, not_not] at h
      obtain ⟨p, hp, y, hy, rfl⟩ := h
      rw [hφhalf p hp y hy]
      have hy' : morseNorm n y ≤ (D.chart p hp).r₀ / 2 := hy
      have hymr : morseNorm n y < D.rm p hp := by
        linarith [D.r₀_lt_rm p hp, (D.chart p hp).hr₀]
      set d := D.chart p hp with hd
      have hyb : y ∈ Metric.ball (0 : Fin n → ℝ) d.R' := hKb p hp hy
      have hxb : d.χ y ∈ d.χ '' Metric.ball 0 d.R' := mem_image_of_mem _ hyb
      have hinv : ∀ v : TangentSpace I (d.χ y),
          mfderiv 𝓘(ℝ, Fin n → ℝ) I d.χ (d.χ.symm (d.χ y))
            (mfderiv I 𝓘(ℝ, Fin n → ℝ) d.χ.symm (d.χ y) v) = v := by
        intro v
        have hcomp := mfderiv_comp (I' := 𝓘(ℝ, Fin n → ℝ)) (d.χ y)
          (d.mdifferentiableAt_chart (d.symm_mem_ball hxb)) (d.mdifferentiableAt_symm hxb)
        have hev : (d.χ ∘ d.χ.symm) =ᶠ[𝓝 (d.χ y)] id :=
          eventuallyEq_of_mem (d.isOpen_image_ball.mem_nhds hxb) fun x hx => d.symm_image_eq hx
        have h1 := hev.mfderiv_eq (I := I) (I' := I)
        rw [mfderiv_id] at h1
        exact DFunLike.congr_fun (hcomp.symm.trans h1) v
      have hDm := D.model p hp y hymr
      have hEm := E.model p hp y (by rw [hE3 p hp]; exact hymr)
      rw [(hE1 p hp).1, (hE1 p hp).2.1, hE2 p hp] at hEm
      have key : ModelField.modelField d.k (ρ / 2) y =
          (1 + g p hp y) • ModelField.modelField d.k d.r₀ y := by
        rw [ModelField.modelField, ModelField.modelField, smul_smul]
        congr 1
        have := ModelField.theta_pos d.hr₀ y
        simp only [hg]
        rw [add_sub_cancel]
        exact (div_mul_cancel₀ _ this.ne').symm
      refine (hinv _).symm.trans (Eq.trans ?_ (hinv _))
      congr 1
      rw [map_smul, hEm, hDm]
      exact key


theorem exists_mem_stable_cell_of_forall_flow_le (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {c : ℝ} (hcb : c < b) {x : M}
    (hx : a ≤ f x) (hbd : ∀ t, t ≤ 0 → f (D.flow t x) ≤ c) :
    ∃ r, ∃ hr : r ∈ crit, f r ≤ c ∧ ∃ T, T ≤ 0 ∧ D.flow T x ∈ (D.chart r hr).χ ''
      {y | morseNorm n y < D.rm r hr ∧ posPart (D.chart r hr).hk y = 0} := by
  classical
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  have hab : a < b := hf.lt
  let e : M → ℝ := fun p => if hp : p ∈ crit then
    (D.chart p hp).r₀ ^ 2 / 4 + D.rm p hp ^ 2 / 16 else 1
  have he : ∀ p (hp : p ∈ crit), e p = (D.chart p hp).r₀ ^ 2 / 4 + D.rm p hp ^ 2 / 16 :=
    fun p hp => by simp only [e, hp, ↓reduceDIte]
  have hepos : ∀ p (hp : p ∈ crit), 0 < e p := fun p hp => by
    rw [he p hp]
    have := D.rm_pos p hp
    positivity
  have her : ∀ p (hp : p ∈ crit), (D.chart p hp).r₀ ^ 2 < 2 * e p ∧ 8 * e p < D.rm p hp ^ 2 := by
    intro p hp
    have h1 := (D.hrm p hp).1
    have h2 := (D.chart p hp).hr₀
    have h3 : 4 * (D.chart p hp).r₀ ^ 2 < D.rm p hp ^ 2 := by nlinarith only [h1, h2]
    rw [he p hp]
    constructor <;> linarith only [h3]
  have hr'gt : ∀ p (hp : p ∈ crit), (D.chart p hp).r₀ < Real.sqrt (2 * e p) := fun p hp =>
    (Real.lt_sqrt (D.chart p hp).hr₀.le).2 (her p hp).1
  let P : M → Prop := fun z => ∃ r, ∃ hr : r ∈ crit, f r ≤ c ∧ ∃ T, T ≤ 0 ∧
    D.flow T z ∈ (D.chart r hr).χ ''
      {y | morseNorm n y < D.rm r hr ∧ posPart (D.chart r hr).hk y = 0}
  have hPshift : ∀ z s, s ≤ 0 → P (D.flow s z) → P z := by
    rintro z s hs ⟨r, hr, hfr, T, hT, hmem⟩
    refine ⟨r, hr, hfr, s + T, by linarith only [hs, hT], ?_⟩
    rwa [D.flow_flow] at hmem
  have key : ∀ N : ℕ, ∀ z, a < f z → (∀ t, t ≤ 0 → f (D.flow t z) ≤ c) →
      (crit.filter (fun r => f z < f r + e r)).card = N → P z := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro z hz hbdz hN
    have hzc : f z ≤ c := by simpa only [D.flow_zero] using hbdz 0 le_rfl
    have hzb : f z < b := lt_of_le_of_lt hzc hcb
    rcases D.mem_regularFlowDomain_or_exists_throughBall (c := b) (fun p _ => Real.sqrt (2 * e p)) hr'gt
        ⟨hz, hzb⟩ with hΩ | ⟨r, hr, hthr⟩
    · exfalso
      have h1 := GradientLikeStrip.f_flow_eq_sub_of_mem_regularFlowDomain hfs (right_mem_Icc.2 hab.le) hΩ _
        right_mem_uIcc
      have h2 := hbdz (f z - b) (by linarith only [hzc, hcb])
      rw [h1] at h2
      linarith only [h2, hcb]
    · obtain ⟨-, s, hs, hmem⟩ := hthr
      rw [uIcc_of_ge (by linarith)] at hs
      obtain ⟨y, hy, hyx⟩ := hmem
      have hy' : morseNorm n y < Real.sqrt (2 * e r) := hy
      have hysq : morseNorm n y ^ 2 < 2 * e r :=
        (Real.lt_sqrt (ModelField.morseNorm_nonneg y)).1 hy'
      have hsq := DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm_sq_eq_negPart_add_posPart
        (D.chart r hr).hk y
      have hrm0 := D.rm_pos r hr
      have hrm8 := (her r hr).2
      have he0 := hepos r hr
      have hyrm : morseNorm n y < D.rm r hr := by
        apply lt_of_pow_lt_pow_left₀ 2 hrm0.le
        linarith only [hysq, hrm8, he0]
      have hyR : morseNorm n y ≤ (D.chart r hr).R := hyrm.le.trans (D.hrm r hr).2
      have hfy : f (D.flow s z) = morseNormalForm (D.chart r hr).hk (f r) y := by
        rw [← hyx]; exact (D.chart r hr).hnorm y hyR
      have hfzs : f z ≤ f (D.flow s z) := GradientLikeStrip.le_f_flow_of_nonpos hfs z hs.2
      by_cases hv0 : posPart (D.chart r hr).hk y = 0
      · refine ⟨r, hr, ?_, s, hs.2, y, ⟨hyrm, hv0⟩, hyx⟩
        by_contra hlt
        push Not at hlt
        have hr₀ := (D.chart r hr).hr₀
        have hθ₀ : 0 < (morseNorm n y ^ 2 + (D.chart r hr).r₀ ^ 2)⁻¹ := by positivity
        set θ₀ := (morseNorm n y ^ 2 + (D.chart r hr).r₀ ^ 2)⁻¹ with hθ₀def
        have hcr : 0 < f r - c := by linarith only [hlt]
        set m := θ₀ * (2 * (f r - c)) with hmdef
        have hm0 : 0 < m := by positivity
        have har : 0 < f r - a + 1 := by linarith only [hz, hzc, hlt]
        set T := (f r - a + 1) / m with hTdef
        have hT0 : 0 ≤ T := by positivity
        have hstay : ∀ u, u ≤ 0 → D.flow u (D.flow s z) ∈ (D.chart r hr).χ ''
            {w | morseNorm n w ≤ morseNorm n y ∧ posPart (D.chart r hr).hk w = 0} := by
          intro u hu
          rw [← hyx]
          exact GradientLikeStrip.flow_mem_of_posPart_eq_zero hr hyrm hv0 hu
        have hODE : ∀ u ∈ Icc (-T) 0, D.flow u (D.flow s z) ∈ (D.chart r hr).χ ''
            {w | morseNorm n w < D.rm r hr} :=
          fun u hu => image_mono (fun w hw => lt_of_le_of_lt hw.1 hyrm) (hstay u hu.2)
        have hγ := GradientLikeStrip.hasDerivAt_symm_flow_Icc hr hODE
        have hγeq : ∀ u, u ≤ 0 → ∃ w, morseNorm n w ≤ morseNorm n y ∧
            posPart (D.chart r hr).hk w = 0 ∧
            (D.chart r hr).χ.symm (D.flow u (D.flow s z)) = w ∧
            f (D.flow u (D.flow s z)) = morseNormalForm (D.chart r hr).hk (f r) w := by
          intro u hu
          obtain ⟨w, ⟨hw1, hw2⟩, hwx⟩ := hstay u hu
          refine ⟨w, hw1, hw2, ?_, ?_⟩
          · rw [← hwx, (D.chart r hr).χ.left_inv ((D.chart r hr).hsrc w (hw1.trans hyR))]
          · rw [← hwx]; exact (D.chart r hr).hnorm w (hw1.trans hyR)
        have hm : ∀ u ∈ Icc (-T) 0, m ≤ ModelField.theta (D.chart r hr).r₀
            ((D.chart r hr).χ.symm (D.flow u (D.flow s z))) *
            morseNorm n ((D.chart r hr).χ.symm (D.flow u (D.flow s z))) ^ 2 := by
          intro u hu
          obtain ⟨w, hw1, hw2, hwe, hwf⟩ := hγeq u hu.2
          rw [hwe]
          have hth := ModelField.theta_ge_of_le hr₀ hw1
          have hbu : f (D.flow u (D.flow s z)) ≤ c := by
            rw [D.flow_flow]; exact hbdz _ (by linarith only [hu.2, hs.2])
          have hsqw :=
            DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm_sq_eq_negPart_add_posPart
              (D.chart r hr).hk w
          rw [hw2, norm_zero] at hsqw
          rw [hwf, DifferentialGeometry.Topology.Morse.CellAttachment.morseNormalForm_split, hw2,
            norm_zero] at hbu
          have hw2c : 2 * (f r - c) ≤ morseNorm n w ^ 2 := by nlinarith only [hbu, hsqw]
          exact mul_le_mul hth hw2c (by linarith only [hcr]) (ModelField.theta_pos hr₀ w).le
        have hlin := ModelField.nf_le_linear_of_rate (D.chart r hr).hk (f r) hγ hm 0
          ⟨by linarith, le_rfl⟩
        obtain ⟨w0, -, -, hw0e, hw0f⟩ := hγeq 0 le_rfl
        obtain ⟨wT, -, -, hwTe, hwTf⟩ := hγeq (-T) (by linarith)
        rw [hw0e, hwTe, ← hw0f, ← hwTf, D.flow_zero] at hlin
        have hbT : f (D.flow (-T) (D.flow s z)) ≤ c := by
          rw [D.flow_flow]; exact hbdz _ (by linarith [hs.2])
        have hmT : m * (0 - -T) = f r - a + 1 := by
          rw [hTdef]; field_simp; ring
        rw [hmT] at hlin
        linarith
      · have hPN : ‖negPart (D.chart r hr).hk y‖ ^ 2 +
            ‖posPart (D.chart r hr).hk y‖ ^ 2 < 2 * e r := by
          rw [← hsq]; exact hysq
        have hNlt : ‖negPart (D.chart r hr).hk y‖ ^ 2 < 2 * e r :=
          lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hPN
        have hball : 2 * e r + 2 * ‖negPart (D.chart r hr).hk y‖ ^ 2 < D.rm r hr ^ 2 := by
          linarith only [hNlt, (her r hr).2, he0]
        have hnfy : morseNormalForm (D.chart r hr).hk (f r) y < f r + e r := by
          rw [DifferentialGeometry.Topology.Morse.CellAttachment.morseNormalForm_split]
          nlinarith only [hPN, sq_nonneg ‖negPart (D.chart r hr).hk y‖]
        obtain ⟨t, ht0, hft, -, -⟩ :=
          GradientLikeStrip.exists_exit_asc hfs hr (hepos r hr) hball hv0 hnfy.le
        rw [hyx, D.flow_flow] at hft
        have hst : s + -t ≤ 0 := by linarith only [hs.2, ht0]
        have hz' : a < f (D.flow (s + -t) z) :=
          lt_of_lt_of_le hz (GradientLikeStrip.le_f_flow_of_nonpos hfs z hst)
        have hbd' : ∀ u, u ≤ 0 → f (D.flow u (D.flow (s + -t) z)) ≤ c := fun u hu => by
          rw [D.flow_flow]; exact hbdz _ (by linarith only [hu, hst])
        have hsub : crit.filter (fun q => f (D.flow (s + -t) z) < f q + e q) ⊆
            crit.filter (fun q => f z < f q + e q) := by
          intro q
          simp only [Finset.mem_filter]
          rintro ⟨hq, hlt⟩
          exact ⟨hq, lt_of_le_of_lt (GradientLikeStrip.le_f_flow_of_nonpos hfs z hst) hlt⟩
        have hss : crit.filter (fun q => f (D.flow (s + -t) z) < f q + e q) ⊂
            crit.filter (fun q => f z < f q + e q) := by
          rw [Finset.ssubset_iff_of_subset hsub]
          refine ⟨r, ?_, ?_⟩
          · simp only [Finset.mem_filter]
            exact ⟨hr, by linarith⟩
          · simp only [Finset.mem_filter, not_and, not_lt]
            intro _
            rw [hft]
        have hlt := Finset.card_lt_card hss
        rw [hN] at hlt
        exact hPshift z _ hst (ih _ hlt _ hz' hbd' rfl)
  have _ := hcrit
  have hxc : f x ≤ c := by simpa only [D.flow_zero] using hbd 0 le_rfl
  rcases hx.lt_or_eq with hlt | heq
  · exact key _ x hlt hbd rfl
  · have hunit : dfV I f D.V x = -1 :=
      D.unit x ⟨hx, hxc.trans hcb.le⟩ fun p hp hmem =>
        (D.inStrip p hp (D.smallBall_subset_image_ball p hp hmem)).1.ne' heq.symm
    have hd : HasDerivAt (fun s => f (D.flow s x)) (-1) 0 := by
      simpa only [D.flow_zero, hunit] using
        GradientLikeStrip.hasDerivAt_f_flow (D := D) hfs x 0
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope (fun s => f (D.flow s x)) 0 t < 0 :=
      (tendsto_order.1 hd.tendsto_slope).2 0 (by norm_num)
    have h2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), slope (fun s => f (D.flow s x)) 0 t < 0 :=
      h1.filter_mono (nhdsWithin_mono _ fun t (ht : t < 0) => ht.ne)
    obtain ⟨t, ht, ht0⟩ := (h2.and self_mem_nhdsWithin).exists
    have ht0' : t < 0 := ht0
    rw [slope_def_field, sub_zero, D.flow_zero] at ht
    have hft : f x < f (D.flow t x) := by
      have := (div_lt_iff_of_neg ht0').1 ht
      linarith only [this]
    have hbd' : ∀ u, u ≤ 0 → f (D.flow u (D.flow t x)) ≤ c := fun u hu => by
      rw [D.flow_flow]; exact hbd _ (by linarith only [hu, ht0'])
    exact hPshift x t ht0'.le (key _ _ (lt_of_eq_of_lt heq hft) hbd' rfl)


theorem exists_mem_unstable_cell_of_forall_flow_ge (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {c : ℝ} (hac : a < c) {x : M}
    (hx : f x ≤ b) (hbd : ∀ t, 0 ≤ t → c ≤ f (D.flow t x)) :
    ∃ r, ∃ hr : r ∈ crit, c ≤ f r ∧ ∃ T, 0 ≤ T ∧ D.flow T x ∈ (D.chart r hr).χ ''
      {y | morseNorm n y < D.rm r hr ∧ negPart (D.chart r hr).hk y = 0} := by
  classical
  have _hcrit := hcrit
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  set g : M → ℝ := fun p => if hp : p ∈ crit then min (D.chart p hp).r₀ (D.rm p hp / 2) else 1
    with hgdef
  have hgpos : ∀ p, 0 < g p := by
    intro p
    simp only [hgdef]
    split_ifs with hp
    · exact lt_min (D.chart p hp).hr₀ (half_pos (D.rm_pos p hp))
    · exact one_pos
  have hne : (insert (1 : ℝ) (crit.image g)).Nonempty := Finset.insert_nonempty _ _
  set ρ : ℝ := (insert (1 : ℝ) (crit.image g)).min' hne with hρdef
  have hρpos : 0 < ρ := by
    have hmem := Finset.min'_mem _ hne
    rw [← hρdef, Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with h | ⟨p, -, hp⟩
    · rw [h]; exact one_pos
    · rw [← hp]; exact hgpos p
  have hρle : ∀ p hp, ρ ≤ (D.chart p hp).r₀ ∧ ρ ≤ D.rm p hp / 2 := by
    intro p hp
    have h1 : ρ ≤ g p := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hp))
    have h2 : g p = min (D.chart p hp).r₀ (D.rm p hp / 2) := by simp [hgdef, hp]
    rw [h2] at h1
    exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _)⟩
  obtain ⟨E, hEchart, hEr₀, hErm, -, φ, hφc, ⟨m, M₀, hm, hφb⟩, hEV⟩ :=
    exists_shrinkAll_factor hsm D hρpos (fun p hp => (hρle p hp).1)
  have hε : (0 : ℝ) < ρ ^ 2 / 4 := by positivity
  have hεr : ∀ p hp, (E.chart p hp).r₀ ^ 2 < 2 * (ρ ^ 2 / 4) ∧ 8 * (ρ ^ 2 / 4) < E.rm p hp ^ 2 := by
    intro p hp
    rw [hEr₀ p hp, hErm p hp]
    have h1 := (hρle p hp).2
    have h2 := D.rm_pos p hp
    constructor
    · nlinarith
    · nlinarith
  have hfx0 : c ≤ f x := by simpa [GradientLikeStrip.flow_zero] using hbd 0 le_rfl
  have hxI : f x ∈ Icc a b := ⟨hac.le.trans hfx0, hx⟩
  obtain ⟨σ, hσm, hσ0, -, hσ⟩ := GradientLikeStrip.exists_reparam D E hφc hm hφb hEV x
  rcases GradientLikeStrip.trichotomy (D := E) hsm hε hεr hxI with hbot | ⟨r, hr, hcap⟩
  · exfalso
    obtain ⟨t, ht, hlt⟩ := hbot
    have hσt : 0 ≤ σ t := by rw [← hσ0]; exact hσm.monotone ht
    rw [hσ] at hlt
    have := hbd (σ t) hσt
    linarith
  · have hnp : ∀ {k k' : ℕ} (hk : k ≤ n) (hk' : k' ≤ n), k = k' → ∀ y : Fin n → ℝ,
        negPart hk y = 0 → negPart hk' y = 0 := by
      intro k k' hk hk' hkk' y h
      subst hkk'
      exact h
    have hDcap : x ∈ D.captured r hr := by
      obtain ⟨T, y, ⟨hy1, hy2⟩, hyT⟩ := hcap
      refine ⟨σ T, y, ⟨?_, ?_⟩, ?_⟩
      · rw [← hErm r hr]; exact hy1
      · exact hnp _ _ (hEchart r hr).2.1 y hy2
      · rw [← hσ, ← hyT, (hEchart r hr).1]
    refine ⟨r, hr, ?_, ?_⟩
    · refine le_of_forall_pos_lt_add fun η hη => ?_
      obtain ⟨T, hT⟩ := GradientLikeStrip.exists_f_flow_lt_of_mem_captured hDcap hη
      have h1 := GradientLikeStrip.f_flow_antitone (D := D) hsm x (le_max_left T 0)
      have h2 := hbd (max T 0) (le_max_right T 0)
      simp only at h1
      linarith
    · obtain ⟨T₀, hT₀⟩ := GradientLikeStrip.mem_captured_iff_eventually.1 hDcap
      exact ⟨max T₀ 0, le_max_right _ _, hT₀ _ (le_max_left _ _)⟩


end DifferentialGeometry.Topology.Morse
