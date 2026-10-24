import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import DifferentialGeometry.Analysis.ODE.Flow.Defs
import DifferentialGeometry.Analysis.ODE.MaximalSolution
import DifferentialGeometry.Analysis.ODE.Uniqueness

noncomputable section

open Set Filter Function
open scoped Topology ContDiff NNReal

namespace DifferentialGeometry.Analysis.ODE

open DifferentialGeometry.Analysis.ODE.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem isIntegralCurveOn_contDiffOn_one {F : ℝ → E → E} {γ : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hF : Continuous (uncurry F)) (hγ : IsIntegralCurveOn γ F s) :
    ContDiffOn ℝ 1 γ s := by
  have hdiff : DifferentiableOn ℝ γ s := by
    intro t ht
    exact (hγ t ht).differentiableWithinAt
  have hderiv : EqOn (derivWithin γ s) (fun t => F t (γ t)) s := by
    intro t ht
    have hAt : HasDerivAt γ (F t (γ t)) t :=
      (hγ t ht).hasDerivAt (hs.mem_nhds ht)
    rw [derivWithin_of_isOpen hs ht, hAt.deriv]
  have hcont : ContinuousOn (fun t => F t (γ t)) s :=
    hF.comp_continuousOn (continuousOn_id.prodMk hγ.continuousOn)
  rw [contDiffOn_one_iff_derivWithin hs.uniqueDiffOn]
  exact ⟨hdiff, hcont.congr hderiv⟩

private theorem exists_isIntegralCurveOn_Ioo_of_contDiffAt {F : ℝ → E → E} {t₀ : ℝ} {x₀ : E}
    (hF : ContDiffAt ℝ 1 (uncurry F) (t₀, x₀)) :
    ∃ δ : ℝ → E, ∃ ε > (0 : ℝ), δ t₀ = x₀ ∧
      IsIntegralCurveOn δ F (Ioo (t₀ - ε) (t₀ + ε)) := by
  obtain ⟨δ, hδat, hδ₀⟩ := exists_isIntegralCurveAt_of_contDiffAt hF
  rw [IsIntegralCurveAt] at hδat
  obtain ⟨s, hs, hδs⟩ := eventually_iff_exists_mem.mp hδat
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨δ, r / 2, half_pos hr, hδ₀, ?_⟩
  intro t ht
  exact (hδs t (hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    rw [mem_Ioo] at ht
    constructor <;> linarith [ht.1, ht.2]))).hasDerivWithinAt

omit [CompleteSpace E] in
private theorem hasDerivWithinAt_right_of_contDiffOn {F : ℝ → E → E} {γ : ℝ → E}
    {a b : ℝ} (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hF : Continuous (uncurry F))
    (hode : ∀ t ∈ Ioo a b, HasDerivAt γ (F t (γ t)) t) :
    HasDerivWithinAt γ (F b (γ b)) (Icc a b) b := by
  have hdiff : DifferentiableOn ℝ γ (Ioo a b) :=
    (hγ.differentiableOn (by norm_num)).mono Ioo_subset_Icc_self
  have hcont : ContinuousWithinAt γ (Ioo a b) b :=
    (hγ.continuousOn b ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self
  have hderivEq : ∀ t ∈ Ioo a b, deriv γ t = F t (γ t) := by
    intro t ht
    exact (hode t ht).deriv
  have hγbt : Tendsto γ (𝓝[<] b) (𝓝 (γ b)) :=
    hcont.mono_left (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hab))
  have hpair : Tendsto (fun t => (t, γ t)) (𝓝[<] b) (𝓝 (b, γ b)) := by
    simpa only [id_eq, nhds_prod_eq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk hγbt
  have hFcomp : Tendsto (fun t => F t (γ t)) (𝓝[<] b) (𝓝 (F b (γ b))) := by
    change Tendsto (fun t => uncurry F (t, γ t)) (𝓝[<] b) (𝓝 (uncurry F (b, γ b)))
    exact hF.continuousAt.tendsto.comp hpair
  have hderivEq' : (fun t => F t (γ t)) =ᶠ[𝓝[<] b] fun t => deriv γ t := by
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact (hderivEq t ht).symm
  have hderivTend : Tendsto (fun t => deriv γ t) (𝓝[<] b) (𝓝 (F b (γ b))) :=
    hFcomp.congr' hderivEq' 
  exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont (Ioo_mem_nhdsLT hab)
    hderivTend).mono (fun _ ht => ht.2)

omit [CompleteSpace E] in
private theorem hasDerivWithinAt_left_of_contDiffOn {F : ℝ → E → E} {γ : ℝ → E}
    {a b : ℝ} (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hF : Continuous (uncurry F))
    (hode : ∀ t ∈ Ioo a b, HasDerivAt γ (F t (γ t)) t) :
    HasDerivWithinAt γ (F a (γ a)) (Icc a b) a := by
  have hdiff : DifferentiableOn ℝ γ (Ioo a b) :=
    (hγ.differentiableOn (by norm_num)).mono Ioo_subset_Icc_self
  have hcont : ContinuousWithinAt γ (Ioo a b) a :=
    (hγ.continuousOn a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self
  have hderivEq : ∀ t ∈ Ioo a b, deriv γ t = F t (γ t) := by
    intro t ht
    exact (hode t ht).deriv
  have hγat : Tendsto γ (𝓝[>] a) (𝓝 (γ a)) :=
    hcont.mono_left (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hab))
  have hpair : Tendsto (fun t => (t, γ t)) (𝓝[>] a) (𝓝 (a, γ a)) := by
    simpa only [id_eq, nhds_prod_eq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk hγat
  have hFcomp : Tendsto (fun t => F t (γ t)) (𝓝[>] a) (𝓝 (F a (γ a))) := by
    change Tendsto (fun t => uncurry F (t, γ t)) (𝓝[>] a) (𝓝 (uncurry F (a, γ a)))
    exact hF.continuousAt.tendsto.comp hpair
  have hderivEq' : (fun t => F t (γ t)) =ᶠ[𝓝[>] a] fun t => deriv γ t := by
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact (hderivEq t ht).symm
  have hderivTend : Tendsto (fun t => deriv γ t) (𝓝[>] a) (𝓝 (F a (γ a))) :=
    hFcomp.congr' hderivEq' 
  exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont (Ioo_mem_nhdsGT hab)
    hderivTend).mono (fun _ ht => ht.1)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem tendsto_of_lipschitzOn_Ioo_of_tendsto_seq {c : ℝ} {C : ℝ≥0}
    {γ : ℝ → E} {v : ℕ → ℝ} {y : E}
    (hLip : LipschitzOnWith (α := ℝ) (β := E) C γ (Ioo (0 : ℝ) c)) (hv : ∀ n, v n ∈ Ioo (0 : ℝ) c)
    (hvt : Tendsto v atTop (𝓝 c))
    (hγv : Tendsto (fun n => γ (v n)) atTop (𝓝 y)) :
    Tendsto γ (𝓝[<] c) (𝓝 y) := by
  rw [Metric.tendsto_nhds] at hγv ⊢
  intro ε hε
  have hC : (0 : ℝ) ≤ C := C.coe_nonneg
  have hε2 : 0 < ε / 2 := half_pos hε
  have hevγ : ∀ᶠ n in atTop, dist (γ (v n)) y < ε / 2 := hγv (ε / 2) hε2
  have hevprod : ∀ᶠ n in atTop, (C : ℝ) * (c - v n) < ε / 2 := by
    have hlim : Tendsto (fun n => (C : ℝ) * (c - v n)) atTop (𝓝 0) := by
      simpa [sub_self] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (C : ℝ)) atTop (𝓝 (C : ℝ))).mul
          ((tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).sub hvt))
    exact hlim.eventually (Iio_mem_nhds hε2)
  obtain ⟨n, hnγ, hnp⟩ := (hevγ.and hevprod).exists
  filter_upwards [Ioo_mem_nhdsLT (hv n).2] with t ht
  have htI : t ∈ Ioo 0 c := ⟨(hv n).1.trans ht.1, ht.2⟩
  have hdist := hLip.dist_le_mul t htI (v n) (hv n)
  have hdist' : dist (γ t) (γ (v n)) ≤ (C : ℝ) * (c - v n) := by
    refine hdist.trans ?_
    gcongr
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2]
  have htri := dist_triangle (γ t) (γ (v n)) y
  linarith

theorem exists_contDiffOn_extension_of_hasDerivAt_on_Ioo {F : ℝ → E → E} {a b : ℝ}
    {γ : ℝ → E} (hab : a < b) (hF : ContDiff ℝ 2 (uncurry F))
    (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hode : ∀ t ∈ Ioo a b, HasDerivAt γ (F t (γ t)) t) :
    ∃ α : ℝ → E, ∃ e > (0 : ℝ),
      EqOn α γ (Icc a b) ∧ ContDiffOn ℝ 1 α (Ioo (a - e) (b + e)) ∧
      ∀ t ∈ Ioo (a - e) (b + e), HasDerivAt α (F t (α t)) t := by
  classical
  have hFcont : Continuous (uncurry F) := hF.continuous
  have hF1 : ContDiffOn ℝ 1 (uncurry F) (univ ×ˢ (univ : Set E)) :=
    (hF.of_le (by norm_num)).contDiffOn
  have hγa := hasDerivWithinAt_left_of_contDiffOn hab hγ hFcont hode
  have hγb := hasDerivWithinAt_right_of_contDiffOn hab hγ hFcont hode
  obtain ⟨δa, ra, hra, hδa0, hδa⟩ :=
    exists_isIntegralCurveOn_Ioo_of_contDiffAt (hF.contDiffAt.of_le (by norm_num) :
      ContDiffAt ℝ 1 (uncurry F) (a, γ a))
  obtain ⟨δb, rb, hrb, hδb0, hδb⟩ :=
    exists_isIntegralCurveOn_Ioo_of_contDiffAt (hF.contDiffAt.of_le (by norm_num) :
      ContDiffAt ℝ 1 (uncurry F) (b, γ b))
  have hδaC1 : ContDiffOn ℝ 1 δa (Ioo (a - ra) (a + ra)) :=
    isIntegralCurveOn_contDiffOn_one isOpen_Ioo hFcont hδa
  have hδbC1 : ContDiffOn ℝ 1 δb (Ioo (b - rb) (b + rb)) :=
    isIntegralCurveOn_contDiffOn_one isOpen_Ioo hFcont hδb
  let e : ℝ := min (ra / 2) (min (rb / 2) ((b - a) / 4))
  have he : 0 < e := by
    dsimp only [e]
    exact lt_min (half_pos hra) (lt_min (half_pos hrb) (by linarith))
  have hea : e < ra := by
    have h : e ≤ ra / 2 := min_le_left _ _
    linarith
  have heb : e < rb := by
    have h : e ≤ rb / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have heab : e < b - a := by
    have h : e ≤ (b - a) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hγIccA : IsIntegralCurveOn γ F (Icc a (a + e)) := by
    intro t ht
    by_cases hta : t = a
    · subst t
      exact hγa.mono (Icc_subset_Icc_right (by linarith))
    · have htIoo : t ∈ Ioo a b := by
        refine ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ?_⟩
        linarith [ht.2, heab]
      exact (hode t htIoo).hasDerivWithinAt
  have hγIccB : IsIntegralCurveOn γ F (Icc (b - e) b) := by
    intro t ht
    by_cases htb : t = b
    · subst t
      exact hγb.mono (Icc_subset_Icc_left (by linarith))
    · have htIoo : t ∈ Ioo a b := by
        refine ⟨?_, lt_of_le_of_ne ht.2 htb⟩
        linarith [ht.1, heab]
      exact (hode t htIoo).hasDerivWithinAt
  have hδaIcc : IsIntegralCurveOn δa F (Icc a (a + e)) := by
    apply hδa.mono
    intro t ht
    exact ⟨by linarith [ht.1, hea], by linarith [ht.2, hea]⟩
  have hδbIcc : IsIntegralCurveOn δb F (Icc (b - e) b) := by
    apply hδb.mono
    intro t ht
    exact ⟨by linarith [ht.1, heb], by linarith [ht.2, heb]⟩
  have hδaγ : EqOn δa γ (Icc a (a + e)) := by
    apply IsIntegralCurveOn.eqOn_of_contDiffOn hδaIcc hγIccA ordConnected_Icc
    · exact hF1.mono (prod_mono_left (subset_univ _))
    · exact left_mem_Icc.mpr (by linarith)
    · rw [hδa0]
  have hδbγ : EqOn δb γ (Icc (b - e) b) := by
    apply IsIntegralCurveOn.eqOn_of_contDiffOn hδbIcc hγIccB ordConnected_Icc
    · exact hF1.mono (prod_mono_left (subset_univ _))
    · exact right_mem_Icc.mpr (by linarith)
    · rw [hδb0]
  let α : ℝ → E := fun t => if t < a then δa t else if t ≤ b then γ t else δb t
  have hαδa : EqOn α δa (Ioo (a - e) (a + e)) := by
    intro t ht
    by_cases hta : t < a
    · simp only [α, ite_eq_left hta]
    · have htI : t ∈ Icc a (a + e) := ⟨le_of_not_gt hta, ht.2.le⟩
      have htb : t ≤ b := by linarith [ht.2, heab]
      simp only [α, ite_eq_right hta, ite_eq_left htb]
      exact (hδaγ htI).symm
  have hαδb : EqOn α δb (Ioo (b - e) (b + e)) := by
    intro t ht
    by_cases htb : t ≤ b
    · have htI : t ∈ Icc (b - e) b := ⟨ht.1.le, htb⟩
      have hta' : ¬ t < a := by
        have h1 : a < b - e := by linarith [heab]
        exact not_lt.mpr (h1.le.trans ht.1.le)
      simp only [α, ite_eq_right hta', ite_eq_left htb]
      exact (hδbγ htI).symm
    · have htb' : b < t := not_le.mp htb
      have hta : a ≤ t := (hab.trans htb').le
      simp only [α, ite_eq_right (not_lt.mpr hta), ite_eq_right htb]
  have hαγ : EqOn α γ (Icc a b) := by
    intro t ht
    by_cases hta : t < a
    · linarith [ht.1, hta]
    · simp only [α, ite_eq_right hta, ite_eq_left ht.2]
  refine ⟨α, e, he, hαγ, ?_, ?_⟩
  · intro t ht
    by_cases hta : t < a
    · have htδ : t ∈ Ioo (a - ra) (a + ra) :=
        ⟨by linarith [ht.1, hta, hea], by linarith [ht.2, hta, hea]⟩
      have hαeq : α =ᶠ[𝓝 t] δa :=
        hαδa.eventuallyEq_of_mem
          (Ioo_mem_nhds (by linarith [ht.1, hta, hea]) (by linarith [ht.2, hta, hea]))
      exact ((hδaC1.contDiffAt (isOpen_Ioo.mem_nhds htδ)).congr_of_eventuallyEq
        hαeq).contDiffWithinAt
    · by_cases htb : t ≤ b
      · by_cases hteqA : t = a
        · subst t
          have hαeq : α =ᶠ[𝓝 a] δa :=
            hαδa.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) (by linarith))
          exact ((hδaC1.contDiffAt (Ioo_mem_nhds (by linarith) (by linarith))).congr_of_eventuallyEq
            hαeq).contDiffWithinAt
        · by_cases hteqB : t = b
          · subst t
            have hαeq : α =ᶠ[𝓝 b] δb :=
              hαδb.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) (by linarith))
            exact ((hδbC1.contDiffAt (Ioo_mem_nhds (by linarith) (by linarith))).congr_of_eventuallyEq
              hαeq).contDiffWithinAt
          · have htIoo : t ∈ Ioo a b :=
              ⟨lt_of_le_of_ne (le_of_not_gt hta) (Ne.symm hteqA),
                lt_of_le_of_ne htb hteqB⟩
            have hαeq : α =ᶠ[𝓝 t] γ := by
              filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with r hr
              exact hαγ ⟨hr.1.le, hr.2.le⟩
            exact ((hγ.contDiffAt (Icc_mem_nhds htIoo.1 htIoo.2)).congr_of_eventuallyEq
              hαeq).contDiffWithinAt
      · have htb' : b < t := not_le.mp htb
        have htδ : t ∈ Ioo (b - rb) (b + rb) :=
          ⟨by linarith [ht.1, htb', heb], by linarith [ht.2, htb', heb]⟩
        have hαeq : α =ᶠ[𝓝 t] δb :=
          hαδb.eventuallyEq_of_mem
            (Ioo_mem_nhds (by linarith [ht.1, htb', heb]) (by linarith [ht.2, htb', heb]))
        exact ((hδbC1.contDiffAt (isOpen_Ioo.mem_nhds htδ)).congr_of_eventuallyEq
          hαeq).contDiffWithinAt
  · intro t ht
    by_cases hta : t < a
    · have htδ : t ∈ Ioo (a - ra) (a + ra) :=
        ⟨by linarith [ht.1, hta, hea], by linarith [ht.2, hta, hea]⟩
      have hαeq : α =ᶠ[𝓝 t] δa :=
        hαδa.eventuallyEq_of_mem
          (Ioo_mem_nhds (by linarith [ht.1, hta, hea]) (by linarith [ht.2, hta, hea]))
      have hδt : HasDerivAt δa (F t (δa t)) t :=
        (hδa t htδ).hasDerivAt (isOpen_Ioo.mem_nhds htδ)
      have hαt : α t = δa t := hαeq.self_of_nhds
      rw [hαt]
      exact hδt.congr_of_eventuallyEq hαeq
    · by_cases htb : t ≤ b
      · by_cases hteqA : t = a
        · subst t
          have hαeq : α =ᶠ[𝓝 a] δa :=
            hαδa.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) (by linarith))
          have haδ : a ∈ Ioo (a - ra) (a + ra) := ⟨by linarith, by linarith⟩
          have hδt : HasDerivAt δa (F a (δa a)) a :=
            (hδa a haδ).hasDerivAt (isOpen_Ioo.mem_nhds haδ)
          have hαt : α a = δa a := hαeq.self_of_nhds
          rw [hαt]
          exact hδt.congr_of_eventuallyEq hαeq
        · by_cases hteqB : t = b
          · subst t
            have hαeq : α =ᶠ[𝓝 b] δb :=
              hαδb.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) (by linarith))
            have hbδ : b ∈ Ioo (b - rb) (b + rb) := ⟨by linarith, by linarith⟩
            have hδt : HasDerivAt δb (F b (δb b)) b :=
              (hδb b hbδ).hasDerivAt (isOpen_Ioo.mem_nhds hbδ)
            have hαt : α b = δb b := hαeq.self_of_nhds
            rw [hαt]
            exact hδt.congr_of_eventuallyEq hαeq
          · have htIoo : t ∈ Ioo a b :=
              ⟨lt_of_le_of_ne (le_of_not_gt hta) (Ne.symm hteqA),
                lt_of_le_of_ne htb hteqB⟩
            have hαeq : α =ᶠ[𝓝 t] γ := by
              filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with r hr
              exact hαγ ⟨hr.1.le, hr.2.le⟩
            have hγt : HasDerivAt γ (F t (γ t)) t := hode t htIoo
            have hαt : α t = γ t := hαeq.self_of_nhds
            rw [hαt]
            exact hγt.congr_of_eventuallyEq hαeq
      · have htb' : b < t := not_le.mp htb
        have htδ : t ∈ Ioo (b - rb) (b + rb) :=
          ⟨by linarith [ht.1, htb', heb], by linarith [ht.2, htb', heb]⟩
        have hαeq : α =ᶠ[𝓝 t] δb :=
          hαδb.eventuallyEq_of_mem
            (Ioo_mem_nhds (by linarith [ht.1, htb', heb]) (by linarith [ht.2, htb', heb]))
        have hδt : HasDerivAt δb (F t (δb t)) t :=
          (hδb t htδ).hasDerivAt (isOpen_Ioo.mem_nhds htδ)
        have hαt : α t = δb t := hαeq.self_of_nhds
        rw [hαt]
        exact hδt.congr_of_eventuallyEq hαeq

theorem IsMaximalIntegralCurveOn.mem_of_isCompact_range_of_deriv_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : ℝ → X → X} (hF : ContDiff ℝ 1 (Function.uncurry F))
    {U : Set ℝ} (hU : IsOpen U) (h0 : 0 ∈ U)
    {γ : ℝ → X} (hmax : IsMaximalIntegralCurveOn γ F U univ)
    {B Q : ℝ} (hB : 0 ≤ B)
    (_hrange : IsCompact (γ '' (U ∩ Set.Icc 0 B)))
    (hspeed : ∀ s ∈ U ∩ Set.Icc 0 B, ‖deriv γ s‖ ≤ Q) :
    B ∈ U := by
  classical
  by_cases hB0 : B = 0
  · simpa [hB0] using h0
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  by_contra hBnot
  let S : Set ℝ := U ∩ Icc 0 B
  have hSne : S.Nonempty := ⟨0, h0, ⟨le_rfl, hB⟩⟩
  have hSbdd : BddAbove S := ⟨B, fun x hx => hx.2.2⟩
  let c : ℝ := sSup S
  have hc_le_B : c ≤ B := csSup_le hSne fun x hx => hx.2.2
  have h0_le_c : 0 ≤ c := le_csSup hSbdd ⟨h0, ⟨le_rfl, hB⟩⟩
  have hcpos : 0 < c := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
    let t : ℝ := min (δ / 2) (B / 2)
    have htpos : 0 < t := lt_min (half_pos hδ) (half_pos hBpos)
    have htU : t ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]
      linarith [min_le_left t (B / 2), min_le_left (δ / 2) (B / 2)]
    have htB : t ≤ B := by
      have h : t ≤ B / 2 := min_le_right _ _
      linarith
    have htS : t ∈ S := ⟨htU, htpos.le, htB⟩
    have htle : t ≤ c := le_csSup hSbdd htS
    linarith
  have hcnotU : c ∉ U := by
    intro hcU
    by_cases hcB : c = B
    · exact hBnot (hcB ▸ hcU)
    · have hcltB : c < B := lt_of_le_of_ne hc_le_B hcB
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hcU)
      let d : ℝ := min (δ / 2) ((B - c) / 2)
      have hdpos : 0 < d := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hcltB))
      have hcdU : c + d ∈ U := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hdpos]
        linarith [min_le_left d ((B - c) / 2), min_le_left (δ / 2) ((B - c) / 2)]
      have hcdS : c + d ∈ S := by
        refine ⟨hcdU, ?_, ?_⟩
        · linarith
        · have h : d ≤ (B - c) / 2 := min_le_right _ _
          linarith
      have hle : c + d ≤ c := le_csSup hSbdd hcdS
      linarith
  have hIooU : Ioo (0 : ℝ) c ⊆ U := by
    intro t ht
    obtain ⟨s, hsS, hts⟩ := exists_lt_of_lt_csSup hSne ht.2
    exact hmax.ordConnected.out h0 hsS.1 ⟨ht.1.le, hts.le⟩
  have hU_lt_c : ∀ t ∈ U, t < c := by
    intro t ht
    by_contra htc
    have hct : c ≤ t := le_of_not_gt htc
    by_cases htB : t ≤ B
    · have htpos : 0 < t := lt_of_lt_of_le hcpos hct
      have htS : t ∈ S := ⟨ht, htpos.le, htB⟩
      have htle : t ≤ c := le_csSup hSbdd htS
      exact hcnotU (le_antisymm htle hct ▸ ht)
    · have hBt : B < t := not_le.mp htB
      have hBU : B ∈ U := hmax.ordConnected.out h0 ht ⟨hB, hBt.le⟩
      exact hBnot hBU
  have hdiffAt : ∀ t ∈ Ioo (0 : ℝ) c, DifferentiableAt ℝ γ t := by
    intro t ht
    have htU : t ∈ U := hIooU ht
    exact ((hmax.isIntegralCurveOn t htU).hasDerivAt (hU.mem_nhds htU)).differentiableAt
  let C : ℝ≥0 := ⟨max Q 0, le_max_right _ _⟩
  have hbound : ∀ t ∈ Ioo (0 : ℝ) c, ‖deriv γ t‖₊ ≤ C := by
    intro t ht
    rw [← NNReal.coe_le_coe]
    change ‖deriv γ t‖ ≤ max Q 0
    exact (hspeed t ⟨hIooU ht, ⟨ht.1.le, ht.2.le.trans hc_le_B⟩⟩).trans (le_max_left Q 0)
  have hLip : LipschitzOnWith (α := ℝ) (β := X) C γ (Ioo (0 : ℝ) c) :=
    (convex_Ioo (0 : ℝ) c).lipschitzOnWith_of_nnnorm_deriv_le hdiffAt hbound
  obtain ⟨u, _humono, hutend, huS⟩ := exists_seq_tendsto_sSup hSne hSbdd
  have hu_pos : ∀ᶠ n in atTop, 0 < u n :=
    hutend.eventually (Ioi_mem_nhds hcpos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu_pos
  let v : ℕ → ℝ := fun n => u (n + N)
  have hv_tend : Tendsto v atTop (𝓝 c) :=
    hutend.comp (tendsto_add_atTop_nat N)
  have hv_mem : ∀ n, v n ∈ Ioo (0 : ℝ) c := by
    intro n
    have hun : u (n + N) ∈ S := huS (n + N)
    have hpos : 0 < u (n + N) := hN (n + N) (Nat.le_add_left N n)
    have hle : u (n + N) ≤ c := le_csSup hSbdd hun
    exact ⟨hpos, lt_of_le_of_ne hle (by
      intro hc
      exact hcnotU (hc ▸ hun.1))⟩
  have hv_cauchy : CauchySeq v := hv_tend.cauchySeq
  have hγv_cauchy : CauchySeq (γ ∘ v) := by
    apply hLip.cauchySeq_comp hv_cauchy
    rintro _ ⟨n, rfl⟩
    exact hv_mem n
  obtain ⟨y, hγv_tend⟩ := cauchySeq_tendsto_of_complete hγv_cauchy
  have hγlim : Tendsto γ (𝓝[<] c) (𝓝 y) :=
    tendsto_of_lipschitzOn_Ioo_of_tendsto_seq (E := X) (c := c) (C := C)
      (γ := γ) (v := v) (y := y) hLip hv_mem hv_tend hγv_tend
  let γ' : ℝ → X := fun t => if t = c then y else γ t
  have hγ'eq : γ' =ᶠ[𝓝[<] c] γ := by
    filter_upwards [Ioo_mem_nhdsLT hcpos] with t ht
    simp only [γ', ite_eq_right (ne_of_lt ht.2)]
  have hγ'lim : Tendsto γ' (𝓝[<] c) (𝓝 y) :=
    hγlim.congr' hγ'eq.symm
  have hdiff' : DifferentiableOn ℝ γ' (Ioo (0 : ℝ) c) := by
    intro t ht
    have hteq : t ≠ c := ne_of_lt ht.2
    exact ((hdiffAt t ht).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simp only [γ', ite_eq_right (ne_of_lt hs.2)])).differentiableWithinAt
  have hderivEq' : ∀ t ∈ Ioo (0 : ℝ) c, deriv γ' t = F t (γ' t) := by
    intro t ht
    have hteq : t ≠ c := ne_of_lt ht.2
    have hval : γ' t = γ t := by simp only [γ', ite_eq_right hteq]
    have heq : γ' =ᶠ[𝓝 t] γ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simp only [γ', ite_eq_right (ne_of_lt hs.2)]
    have hγt : HasDerivAt γ (F t (γ t)) t :=
      (hmax.isIntegralCurveOn t (hIooU ht)).hasDerivAt (hU.mem_nhds (hIooU ht))
    have hγ't : HasDerivAt γ' (F t (γ t)) t := hγt.congr_of_eventuallyEq heq
    rw [hγ't.deriv, hval]
  have hsrcIoo : 𝓝[Ioo (0 : ℝ) c] c = 𝓝[<] c := by
    let s : Set ℝ := Ioo (c / 2) (c + 1)
    have hcs : c ∈ s := ⟨by linarith, by linarith⟩
    have hsets : Ioo (0 : ℝ) c ∩ s = Iio c ∩ s := by
      ext x
      simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      constructor
      · rintro ⟨⟨_, hxc⟩, hx2, -⟩
        exact ⟨hxc, hx2, by linarith⟩
      · rintro ⟨hxc, hx2, -⟩
        exact ⟨⟨by linarith, hxc⟩, hx2, by linarith⟩
    exact (nhdsWithin_eq_nhdsWithin hcs isOpen_Ioo hsets).trans rfl
  have hcont' : ContinuousWithinAt γ' (Ioo (0 : ℝ) c) c := by
    change Tendsto γ' (𝓝[Ioo (0 : ℝ) c] c) (𝓝 (γ' c))
    rw [hsrcIoo]
    simpa only [γ', ite_eq_left rfl] using hγ'lim
  have hpair : Tendsto (fun t => (t, γ' t)) (𝓝[<] c) (𝓝 (c, y)) := by
    simpa only [id_eq, nhds_prod_eq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk hγ'lim
  have hFcomp : Tendsto (fun t => F t (γ' t)) (𝓝[<] c) (𝓝 (F c y)) := by
    change Tendsto (fun t => uncurry F (t, γ' t)) (𝓝[<] c) (𝓝 (uncurry F (c, y)))
    exact (hF.continuous.continuousAt.tendsto).comp hpair
  have hderivTend : Tendsto (fun t => deriv γ' t) (𝓝[<] c) (𝓝 (F c y)) := by
    have heq : (fun t => F t (γ' t)) =ᶠ[𝓝[<] c] fun t => deriv γ' t := by
      filter_upwards [Ioo_mem_nhdsLT hcpos] with t ht
      exact (hderivEq' t ht).symm
    exact hFcomp.congr' heq
  have hleft : HasDerivWithinAt γ' (F c y) (Iic c) c :=
    hasDerivWithinAt_Iic_of_tendsto_deriv hdiff' hcont' (Ioo_mem_nhdsLT hcpos) hderivTend
  obtain ⟨δ, ε, hε, hδc, hδ⟩ :=
    exists_isIntegralCurveOn_Ioo_of_contDiffAt (hF.contDiffAt.of_le (by norm_num) :
      ContDiffAt ℝ 1 (uncurry F) (c, y))
  let ε' : ℝ := min (ε / 2) (c / 2)
  have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos hcpos)
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  have hε'_le_c : ε' ≤ c / 2 := min_le_right _ _
  let L : Set ℝ := U ∪ Ioo (c - ε') (c + ε')
  let ζ : ℝ → X := fun t => if t ≤ c then γ' t else δ t
  have hLpre : IsPreconnected L := by
    have hUpre : IsPreconnected U := isPreconnected_iff_ordConnected.mpr hmax.ordConnected
    have hIpre : IsPreconnected (Ioo (c - ε') (c + ε')) := isPreconnected_Ioo
    have hinter : (U ∩ Ioo (c - ε') (c + ε')).Nonempty := by
      refine ⟨c - ε' / 2, ?_, ?_⟩
      · apply hIooU
        exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    exact IsPreconnected.union' (s := U) (t := Ioo (c - ε') (c + ε')) hinter hUpre hIpre
  have hL : L.OrdConnected := isPreconnected_iff_ordConnected.mp hLpre
  have hδc' : δ c = y := hδc
  have hζ_on : IsIntegralCurveOn ζ F L := by
    intro t ht
    by_cases htc : t < c
    · have htU : t ∈ U := by
        rcases ht with htU | htL
        · exact htU
        · exact hIooU ⟨by linarith [htL.1, hε'_le_c], htc⟩
      have hγt : HasDerivWithinAt γ (F t (γ t)) U t := hmax.isIntegralCurveOn t htU
      have hUnhds : U ∈ 𝓝[L] t := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds htU)
      have hγL : HasDerivWithinAt γ (F t (γ t)) L t := hγt.mono_of_mem_nhdsWithin hUnhds
      have heq : ζ =ᶠ[𝓝[L] t] γ := by
        filter_upwards [Filter.Eventually.filter_mono inf_le_left (Iio_mem_nhds htc)] with s hs
        simp only [ζ, ite_eq_left hs.le]
        simp only [γ', ite_eq_right (ne_of_lt hs)]
      have hval : ζ t = γ t := by simp only [ζ, ite_eq_left htc.le, γ', ite_eq_right (ne_of_lt htc)]
      rw [hval]
      exact hγL.congr_of_eventuallyEq heq hval
    · by_cases hteq : t = c
      · subst t
        have hleft' : HasDerivWithinAt ζ (F c y) (Iic c) c := by
          refine HasDerivWithinAt.congr_of_eventuallyEq hleft ?_ ?_
          · filter_upwards [self_mem_nhdsWithin] with s hs
            by_cases hsc : s = c
            · subst s
              change (if c ≤ c then γ' c else δ c) = (if c = c then y else γ c)
              simp [γ']
            · have hsc' : s < c := lt_of_le_of_ne hs hsc
              change (if s ≤ c then γ' s else δ s) = (if s = c then y else γ s)
              rw [ite_eq_left hsc'.le, ite_eq_right hsc]
              simp [γ', hsc]
          · change (if c ≤ c then γ' c else δ c) = γ' c
            simp
        have hright : HasDerivWithinAt ζ (F c y) (Ici c) c := by
          have hδc_mem : c ∈ Ioo (c - ε) (c + ε) := ⟨by linarith, by linarith⟩
          have hδAt : HasDerivAt δ (F c (δ c)) c :=
            (hδ c hδc_mem).hasDerivAt (isOpen_Ioo.mem_nhds hδc_mem)
          have hrightδ : HasDerivWithinAt δ (F c y) (Ici c) c := by
            simpa only [hδc'] using hδAt.hasDerivWithinAt
          refine HasDerivWithinAt.congr_of_eventuallyEq hrightδ ?_ ?_
          · filter_upwards [self_mem_nhdsWithin] with s hs
            by_cases hsc : s = c
            · subst s
              change (if c ≤ c then γ' c else δ c) = δ c
              simp [γ', hδc]
            · have hlt : c < s := lt_of_le_of_ne hs (Ne.symm hsc)
              change (if s ≤ c then γ' s else δ s) = δ s
              rw [ite_eq_right (not_le.mpr hlt)]
          · change (if c ≤ c then γ' c else δ c) = δ c
            simp [γ', hδc]
        have hunion : HasDerivWithinAt ζ (F c y) univ c := by
          simpa only [Iic_union_Ici] using hleft'.union hright
        rw [show ζ c = y by simp [ζ, γ']]
        exact hunion.mono (subset_univ L)
      · have hct : c < t := lt_of_le_of_ne (le_of_not_gt htc) (Ne.symm hteq)
        have htL : t ∈ Ioo (c - ε') (c + ε') := by
          rcases ht with htU | htL
          · exact False.elim (not_lt_of_ge (hU_lt_c t htU).le hct)
          · exact htL
        have hδt : HasDerivWithinAt δ (F t (δ t)) (Ioo (c - ε) (c + ε)) t := by
          apply hδ
          exact ⟨by linarith [htL.1, hε'_le], by linarith [htL.2, hε'_le]⟩
        have hδfull : HasDerivAt δ (F t (δ t)) t :=
          hδt.hasDerivAt (isOpen_Ioo.mem_nhds ⟨by linarith [htL.1, hε'_le], by linarith [htL.2, hε'_le]⟩)
        have heq : ζ =ᶠ[𝓝[L] t] δ := by
          filter_upwards [Filter.Eventually.filter_mono inf_le_left (Ioi_mem_nhds hct)] with s hs
          simp only [ζ, ite_eq_right (not_le.mpr hs)]
        have hval : ζ t = δ t := by simp only [ζ, ite_eq_right (not_le.mpr hct)]
        rw [hval]
        exact hδfull.hasDerivWithinAt.congr_of_eventuallyEq heq hval
  have hUsubL : U ⊆ L := subset_union_left
  have hLsubU : L ⊆ U := hmax.maximal hL (subset_univ L) hUsubL hζ_on (by
    intro t ht
    have htc : t < c := hU_lt_c t ht
    simp only [ζ, ite_eq_left htc.le, γ', ite_eq_right (ne_of_lt htc)])
  have hcL : c ∈ L := by
    right
    exact ⟨by linarith, by linarith⟩
  exact hcnotU (hLsubU hcL)

end DifferentialGeometry.Analysis.ODE
