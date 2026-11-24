module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

@[expose] public section

open Set

namespace DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integralCurve_eqOn_Icc_of_locallyLipschitzOn
    {f : ℝ → E → E} {γ η : ℝ → E} {a b t₀ : ℝ}
    (hf : LocallyLipschitzOn (Icc a b ×ˢ (univ : Set E)) (Function.uncurry f))
    (hγ : IsIntegralCurveOn γ f (Icc a b)) (hη : IsIntegralCurveOn η f (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (hinit : γ t₀ = η t₀) : EqOn γ η (Icc a b) := by
  let S : Set (ℝ × E) := (fun t => (t, γ t)) '' Icc a b ∪
    (fun t => (t, η t)) '' Icc a b
  have hS : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hγ.continuousOn)).union
      (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hη.continuousOn))
  have hsub : S ⊆ Icc a b ×ˢ (univ : Set E) := by
    rintro p (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> exact ⟨ht, mem_univ _⟩
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS (hf.mono hsub)
  let s : ℝ → Set E := fun t => {v | (t, v) ∈ S}
  have hLip (t : ℝ) : LipschitzOnWith K (f t) (s t) := by
    intro v hv w hw
    simpa only [Function.uncurry_apply_pair, Prod.edist_eq, edist_self, zero_max] using hK hv hw
  have hγmem (t : ℝ) (ht : t ∈ Icc a b) : γ t ∈ s t :=
    Or.inl ⟨t, ht, rfl⟩
  have hηmem (t : ℝ) (ht : t ∈ Icc a b) : η t ∈ s t :=
    Or.inr ⟨t, ht, rfl⟩
  rw [← Icc_union_Icc_eq_Icc ht₀.1 ht₀.2]
  refine EqOn.union ?_ ?_
  · have hI : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
    exact ODE_solution_unique_of_mem_Icc_left
      (fun t _ => hLip t) (hγ.continuousOn.mono hI)
      (fun t ht => (hγ t (hI (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans ht₀.2⟩))
      (fun t ht => hγmem t (hI (Ioc_subset_Icc_self ht))) (hη.continuousOn.mono hI)
      (fun t ht => (hη t (hI (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans ht₀.2⟩))
      (fun t ht => hηmem t (hI (Ioc_subset_Icc_self ht))) hinit
  · have hI : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    exact ODE_solution_unique_of_mem_Icc_right
      (fun t _ => hLip t) (hγ.continuousOn.mono hI)
      (fun t ht => (hγ t (hI (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans ht.1, ht.2⟩))
      (fun t ht => hγmem t (hI (Ico_subset_Icc_self ht))) (hη.continuousOn.mono hI)
      (fun t ht => (hη t (hI (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans ht.1, ht.2⟩))
      (fun t ht => hηmem t (hI (Ico_subset_Icc_self ht))) hinit

theorem IsIntegralCurveOn.eqOn_of_locallyLipschitzOn
    {f : ℝ → E → E} {γ η : ℝ → E} {J : Set ℝ} {t₀ : ℝ}
    (hγ : IsIntegralCurveOn γ f J) (hη : IsIntegralCurveOn η f J)
    (hJ : J.OrdConnected) (hf : LocallyLipschitzOn (J ×ˢ (univ : Set E)) (Function.uncurry f))
    (ht₀ : t₀ ∈ J) (hinit : γ t₀ = η t₀) : EqOn γ η J := by
  intro t ht
  have hsub : uIcc t₀ t ⊆ J := hJ.uIcc_subset ht₀ ht
  exact integralCurve_eqOn_Icc_of_locallyLipschitzOn
    (hf.mono (prod_mono_left hsub)) (hγ.mono hsub) (hη.mono hsub)
    left_mem_uIcc hinit right_mem_uIcc

theorem IsIntegralCurveOn.eqOn_of_contDiffOn
    {f : ℝ → E → E} {γ η : ℝ → E} {J : Set ℝ} {t₀ : ℝ}
    (hγ : IsIntegralCurveOn γ f J) (hη : IsIntegralCurveOn η f J)
    (hJ : J.OrdConnected) (hf : ContDiffOn ℝ 1 (Function.uncurry f) (J ×ˢ (univ : Set E)))
    (ht₀ : t₀ ∈ J) (hinit : γ t₀ = η t₀) : EqOn γ η J :=
  IsIntegralCurveOn.eqOn_of_locallyLipschitzOn hγ hη hJ
    (hf.locallyLipschitzOn ((convex_iff_ordConnected.mpr hJ).prod convex_univ)) ht₀ hinit

end DifferentialGeometry.Analysis.ODE

section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_eqOn_Icc_of_hasDerivAt_of_contDiffAt
    {v : ℝ → E → E} {f g : ℝ → E} {a b : ℝ} (hab : a < b)
    (hv : ContDiffAt ℝ 1 (Function.uncurry v) (b, f b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (v t (f t)) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (v t (g t)) t)
    (hfb : ContinuousWithinAt f (Iic b) b)
    (hgb : ContinuousWithinAt g (Iic b) b)
    (hfg : f b = g b) :
    ∃ c ∈ Ioo a b, EqOn f g (Icc c b) := by
  have hf_rhs : ContinuousWithinAt (fun t => v t (f t)) (Iic b) b :=
    hv.continuousAt.tendsto.comp (continuousWithinAt_id.prodMk hfb).tendsto
  have hg_rhs : ContinuousWithinAt (fun t => v t (g t)) (Iic b) b := by
    have hv' : ContinuousAt (Function.uncurry v) (b, g b) := by
      simpa only [hfg] using hv.continuousAt
    exact hv'.tendsto.comp (continuousWithinAt_id.prodMk hgb).tendsto
  have hfd : HasDerivWithinAt f (v b (f b)) (Iic b) b := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo a b)
      (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
      (hfb.mono (Ioo_subset_Iio_self.trans Iio_subset_Iic_self)) (Ioo_mem_nhdsLT hab) ?_
    exact (hf_rhs.mono Iio_subset_Iic_self).tendsto.congr'
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hab)
        fun t ht => (hf t ht).deriv).symm
  have hgd : HasDerivWithinAt g (v b (g b)) (Iic b) b := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo a b)
      (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
      (hgb.mono (Ioo_subset_Iio_self.trans Iio_subset_Iic_self)) (Ioo_mem_nhdsLT hab) ?_
    exact (hg_rhs.mono Iio_subset_Iic_self).tendsto.congr'
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hab)
        fun t ht => (hg t ht).deriv).symm
  obtain ⟨K, U, hU, hLip⟩ := hv.exists_lipschitzOnWith
  have hfgU : ∀ᶠ t in 𝓝[≤] b, (t, f t) ∈ U ∧ (t, g t) ∈ U := by
    apply Filter.Eventually.and
    · exact (continuousWithinAt_id.prodMk hfb).tendsto hU
    · apply (continuousWithinAt_id.prodMk hgb).tendsto
      simpa only [hfg, id_eq] using hU
  obtain ⟨c₀, hc₀, hc₀U⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp hfgU
  let c := (max a c₀ + b) / 2
  have hm : max a c₀ < b := max_lt hab hc₀
  have hac : a < c := by dsimp [c]; linarith [le_max_left a c₀]
  have hc₀c : c₀ ≤ c := by dsimp [c]; linarith [le_max_right a c₀]
  have hcb : c < b := by dsimp [c]; linarith
  have hUsub : ∀ t ∈ Icc c b, (t, f t) ∈ U ∧ (t, g t) ∈ U :=
    fun t ht => hc₀U ⟨hc₀c.trans ht.1, ht.2⟩
  let s : ℝ → Set E := fun t => {z | (t, z) ∈ U}
  have hLip' (t : ℝ) : LipschitzOnWith K (v t) (s t) := by
    intro z hz w hw
    simpa only [Function.uncurry_apply_pair, Prod.edist_eq, edist_self, zero_max]
      using hLip hz hw
  have hfc : ContinuousOn f (Icc c b) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with htb | rfl
    · exact (hf t ⟨hac.trans_le ht.1, htb⟩).continuousAt.continuousWithinAt
    · exact hfb.mono Icc_subset_Iic_self
  have hgc : ContinuousOn g (Icc c b) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with htb | rfl
    · exact (hg t ⟨hac.trans_le ht.1, htb⟩).continuousAt.continuousWithinAt
    · exact hgb.mono Icc_subset_Iic_self
  have hfd' : ∀ t ∈ Ioc c b, HasDerivWithinAt f (v t (f t)) (Iic t) t := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with htb | rfl
    · exact (hf t ⟨hac.trans ht.1, htb⟩).hasDerivWithinAt
    · exact hfd
  have hgd' : ∀ t ∈ Ioc c b, HasDerivWithinAt g (v t (g t)) (Iic t) t := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with htb | rfl
    · exact (hg t ⟨hac.trans ht.1, htb⟩).hasDerivWithinAt
    · exact hgd
  refine ⟨c, ⟨hac, hcb⟩, ?_⟩
  exact ODE_solution_unique_of_mem_Icc_left (fun t _ => hLip' t) hfc hfd'
    (fun t ht => (hUsub t (Ioc_subset_Icc_self ht)).1) hgc hgd'
    (fun t ht => (hUsub t (Ioc_subset_Icc_self ht)).2) hfg

end DifferentialGeometry.Analysis.ODE

end

namespace DifferentialGeometry.Analysis.ODE

open Set Filter
open scoped Topology Manifold ContDiff

private theorem Icc_subset_of_isClosed_of_step {Q : Set ℝ} (hQ : IsClosed Q) {T : ℝ}
    (h0 : (0 : ℝ) ∈ Q)
    (hstep : ∀ t ∈ Ico (0 : ℝ) T, Icc 0 t ⊆ Q → Q ∈ 𝓝[>] t) : Icc 0 T ⊆ Q := by
  set S : Set ℝ := {t | Icc 0 t ⊆ Q} with hS
  have hsub : Icc 0 T ⊆ S := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · have : S ∩ Icc 0 T = Icc 0 T ∩ ⋂ l ∈ Icc (0 : ℝ) 1, (fun t => l * t) ⁻¹' Q := by
        ext t
        simp only [hS, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_preimage]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h2, fun l hl => h1 ⟨by nlinarith [hl.1, h2.1], by nlinarith [hl.2, h2.1]⟩⟩
        · rintro ⟨h2, h1⟩
          refine ⟨fun u hu => ?_, h2⟩
          rcases eq_or_lt_of_le h2.1 with ht | ht
          · have hu0 : u = 0 := by rw [← ht] at hu; exact le_antisymm hu.2 hu.1
            rw [hu0]; exact h0
          · have := h1 (u / t) ⟨div_nonneg hu.1 ht.le, (div_le_one ht).2 hu.2⟩
            rwa [div_mul_cancel₀ u ht.ne'] at this
      rw [this]
      exact isClosed_Icc.inter
        (isClosed_biInter fun l _ => hQ.preimage (continuous_const.mul continuous_id))
    · change Icc (0 : ℝ) 0 ⊆ Q
      rw [Icc_self]; exact singleton_subset_iff.2 h0
    · rintro t ⟨htS, htI⟩
      have hQt := hstep t htI htS
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hQt
      refine mem_nhdsGT_iff_exists_Ioc_subset.2 ⟨u, hu, fun t' ht' => ?_⟩
      change Icc 0 t' ⊆ Q
      intro s hs
      rcases le_or_gt s t with hst | hst
      · exact htS ⟨hs.1, hst⟩
      · exact hsub ⟨hst, hs.2.trans ht'.2⟩
  exact fun t ht => hsub ht ⟨ht.1, le_rfl⟩

private theorem integralCurve_eq_on_Icc_of_agree_on_open_core
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
    {V₁ V₂ W : (x : M) → TangentSpace I x}
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (fun x => (⟨x, W x⟩ : TangentBundle I M)))
    {U : Set M} (hU : IsOpen U) (hV₁ : ∀ x ∈ U, V₁ x = W x)
    (hV₂ : ∀ x ∈ U, V₂ x = W x) {γ₁ γ₂ : ℝ → M}
    (hγ₁ : IsMIntegralCurve γ₁ V₁) (hγ₂ : IsMIntegralCurve γ₂ V₂) (h0 : γ₁ 0 = γ₂ 0) {T : ℝ}
    (hmem : ∀ s ∈ Ico 0 T, γ₁ s ∈ U) : ∀ s ∈ Icc 0 T, γ₂ s = γ₁ s := by
  have hQ : IsClosed {s : ℝ | γ₂ s = γ₁ s} := isClosed_eq hγ₂.continuous hγ₁.continuous
  refine Icc_subset_of_isClosed_of_step hQ (by simp [h0]) fun t ht hIcc => ?_
  have hxt : γ₂ t = γ₁ t := hIcc (right_mem_Icc.2 ht.1)
  have hc₁ : IsMIntegralCurveAt γ₁ W t := by
    have hev : ∀ᶠ s in 𝓝 t, γ₁ s ∈ U :=
      hγ₁.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (hmem t ht))
    filter_upwards [hev] with s hs
    have := hγ₁ s
    rwa [hV₁ _ hs] at this
  have hc₂ : IsMIntegralCurveAt γ₂ W t := by
    have hev : ∀ᶠ s in 𝓝 t, γ₂ s ∈ U :=
      hγ₂.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (hxt ▸ hmem t ht))
    filter_upwards [hev] with s hs
    have := hγ₂ s
    rwa [hV₂ _ hs] at this
  have heq := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
    hW.contMDiffAt hc₁ hc₂ hxt.symm
  exact nhdsWithin_le_nhds (heq.mono fun s hs => hs.symm)

theorem integralCurve_eq_on_Icc_of_agree_on_open
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
    {V₁ V₂ : (x : M) → TangentSpace I x}
    (hV₁ : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (fun x => (⟨x, V₁ x⟩ : TangentBundle I M)))
    {U : Set M} (hU : IsOpen U) (hV : ∀ x ∈ U, V₁ x = V₂ x) {γ₁ γ₂ : ℝ → M}
    (hγ₁ : IsMIntegralCurve γ₁ V₁) (hγ₂ : IsMIntegralCurve γ₂ V₂) (h0 : γ₁ 0 = γ₂ 0) {T : ℝ}
    (hmem : ∀ s ∈ Ico 0 T, γ₁ s ∈ U) : ∀ s ∈ Icc 0 T, γ₂ s = γ₁ s :=
  integralCurve_eq_on_Icc_of_agree_on_open_core hV₁ hU (fun _ _ => rfl)
    (fun x hx => (hV x hx).symm) hγ₁ hγ₂ h0 hmem

end DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Analysis.ODE

open Set Filter
open scoped Topology Manifold ContDiff

theorem integralCurve_eq_on_Icc_of_agree_on_open_of_contMDiff_right
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
    {V₁ V₂ : (x : M) → TangentSpace I x}
    (hV₂ : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (fun x => (⟨x, V₂ x⟩ : TangentBundle I M)))
    {U : Set M} (hU : IsOpen U) (hV : ∀ x ∈ U, V₁ x = V₂ x) {γ₁ γ₂ : ℝ → M}
    (hγ₁ : IsMIntegralCurve γ₁ V₁) (hγ₂ : IsMIntegralCurve γ₂ V₂) (h0 : γ₁ 0 = γ₂ 0) {T : ℝ}
    (hmem : ∀ s ∈ Ico 0 T, γ₁ s ∈ U) : ∀ s ∈ Icc 0 T, γ₂ s = γ₁ s :=
  integralCurve_eq_on_Icc_of_agree_on_open_core hV₂ hU (fun x hx => hV x hx)
    (fun _ _ => rfl) hγ₁ hγ₂ h0 hmem

end DifferentialGeometry.Analysis.ODE
