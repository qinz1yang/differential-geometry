module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

theorem hasDerivAt_integral_sqrt {Φ : ℝ × ℝ → ℝ} {a b s₀ ε : ℝ}
    (hab : a ≤ b) (hε : 0 < ε)
    (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (s₀ - ε) (s₀ + ε) ×ˢ Set.Ioo (a - ε) (b + ε)))
    (hpos : ∀ t ∈ Set.Icc a b, 0 < Φ (s₀, t)) :
    HasDerivAt (fun s => ∫ t in a..b, Real.sqrt (Φ (s, t)))
      (∫ t in a..b, fderiv ℝ Φ (s₀, t) (1, 0) / (2 * Real.sqrt (Φ (s₀, t)))) s₀ := by
  classical
  let S : Set (ℝ × ℝ) := Set.Ioo (s₀ - ε) (s₀ + ε) ×ˢ Set.Ioo (a - ε) (b + ε)
  have hSopen : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  let W : Set (ℝ × ℝ) := S ∩ {p | 0 < Φ p}
  have hWopen : IsOpen W := hΦ.continuousOn.isOpen_inter_preimage hSopen isOpen_Ioi
  have hslice_sub : ({s₀} : Set ℝ) ×ˢ Set.Icc a b ⊆ W := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    change s = s₀ at hs
    subst s
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, hpos t ht⟩
  obtain ⟨U, V, hUopen, _hVopen, hU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hWopen hslice_sub
  have hs₀U : s₀ ∈ U := hU rfl
  obtain ⟨η, hη, hballU⟩ := Metric.isOpen_iff.mp hUopen s₀ hs₀U
  let δ : ℝ := min η (ε / 2) / 2
  have hδpos : 0 < δ := by positivity
  have hδη : δ < η := by
    have hmin : 0 < min η (ε / 2) := lt_min hη (by positivity)
    have hle : min η (ε / 2) ≤ η := min_le_left _ _
    dsimp [δ]
    linarith
  have hδε : δ < ε / 2 := by
    have hmin : 0 < min η (ε / 2) := lt_min hη (by positivity)
    have hle : min η (ε / 2) ≤ ε / 2 := min_le_right _ _
    dsimp [δ]
    linarith
  let K : Set (ℝ × ℝ) := Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.Icc a b
  have hKcompact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty :=
    ⟨(s₀, a), ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hab⟩⟩⟩
  have hKU : ∀ p ∈ K, p.1 ∈ U := by
    intro p hp
    apply hballU
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : s₀ - δ ≤ p.1 := hp.1.1
    have h2 : p.1 ≤ s₀ + δ := hp.1.2
    rw [abs_lt]
    constructor <;> linarith
  have hKV : ∀ p ∈ K, p.2 ∈ V := fun p hp => hV hp.2
  have hKsubS : K ⊆ S := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hs.1, hs.2, ht.1, ht.2, hδε]
  have hposK : ∀ p ∈ K, 0 < Φ p := by
    intro p hp
    exact (hUV ⟨hKU p hp, hKV p hp⟩).2
  have hcontΦK : ContinuousOn Φ K := hΦ.continuousOn.mono hKsubS
  obtain ⟨pmin, hpminK, hmin⟩ := hKcompact.exists_isMinOn hKne hcontΦK
  let c : ℝ := Real.sqrt (Φ pmin)
  have hcpos : 0 < c := Real.sqrt_pos.mpr (hposK pmin hpminK)
  have hcle : ∀ p ∈ K, c ≤ Real.sqrt (Φ p) := by
    intro p hp
    exact Real.sqrt_le_sqrt (isMinOn_iff.mp hmin p hp)
  have hdercont : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ Φ p) K :=
    (hΦ.continuousOn_fderiv_of_isOpen hSopen le_rfl).mono hKsubS
  obtain ⟨qmax, hqmaxK, hqmax⟩ := hKcompact.exists_isMaxOn hKne hdercont.norm
  let M : ℝ := ‖fderiv ℝ Φ qmax‖
  have hMnonneg : 0 ≤ M := norm_nonneg _
  let C : ℝ := M / (2 * c)
  have hCnonneg : 0 ≤ C := by positivity
  have hslice_deriv : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ), ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun u : ℝ => Real.sqrt (Φ (u, t)))
        (fderiv ℝ Φ (s, t) (1, 0) / (2 * Real.sqrt (Φ (s, t)))) s := by
    intro s hs t ht
    have hpK : (s, t) ∈ K := ⟨⟨hs.1.le, hs.2.le⟩, ht⟩
    have hpS : (s, t) ∈ S := hKsubS hpK
    have hdiff : DifferentiableAt ℝ Φ (s, t) :=
      (hΦ.differentiableOn_one).differentiableAt (hSopen.mem_nhds hpS)
    have hpath : HasFDerivAt (fun u : ℝ => (u, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
      hasFDerivAt_prodMk_left s t
    have hcomp : HasFDerivAt (Φ ∘ fun u : ℝ => (u, t))
        ((fderiv ℝ Φ (s, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) s :=
      hdiff.hasFDerivAt.comp s hpath
    have hder := hcomp.hasDerivAt
    have hsliceΦ : HasDerivAt (fun u : ℝ => Φ (u, t))
        (fderiv ℝ Φ (s, t) (1, 0)) s := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using hder
    exact HasDerivAt.sqrt hsliceΦ (ne_of_gt (hposK (s, t) hpK))
  have hderiv_bound : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ), ∀ t ∈ Set.Icc a b,
      ‖fderiv ℝ Φ (s, t) (1, 0) / (2 * Real.sqrt (Φ (s, t)))‖ ≤ C := by
    intro s hs t ht
    have hpK : (s, t) ∈ K := ⟨⟨hs.1.le, hs.2.le⟩, ht⟩
    have hval : ‖fderiv ℝ Φ (s, t) (1, 0)‖ ≤ M := by
      calc ‖fderiv ℝ Φ (s, t) (1, 0)‖ ≤ ‖fderiv ℝ Φ (s, t)‖ := by
            simpa using ContinuousLinearMap.le_opNorm (fderiv ℝ Φ (s, t)) (1, 0)
        _ ≤ M := isMaxOn_iff.mp hqmax (s, t) hpK
    have hden_ge : 2 * c ≤ 2 * Real.sqrt (Φ (s, t)) := by
      linarith [hcle (s, t) hpK]
    have hden_pos : 0 < 2 * Real.sqrt (Φ (s, t)) := by
      have hle := hcle (s, t) hpK
      linarith
    rw [norm_div]
    simp only [Real.norm_eq_abs, abs_of_nonneg (le_of_lt hden_pos)]
    change ‖fderiv ℝ Φ (s, t) (1, 0)‖ / (2 * Real.sqrt (Φ (s, t))) ≤ M / (2 * c)
    rw [div_le_div_iff₀ hden_pos (by positivity : 0 < 2 * c)]
    calc
      ‖fderiv ℝ Φ (s, t) (1, 0)‖ * (2 * c) ≤ M * (2 * c) :=
        mul_le_mul_of_nonneg_right hval (by positivity)
      _ ≤ M * (2 * Real.sqrt (Φ (s, t))) :=
        mul_le_mul_of_nonneg_left hden_ge hMnonneg
  have hlip : ∀ t ∈ Set.Icc a b,
      LipschitzOnWith C.toNNReal (fun s : ℝ => Real.sqrt (Φ (s, t)))
        (Set.Ioo (s₀ - δ) (s₀ + δ)) := by
    intro t ht
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (𝕜 := ℝ) _ _ (convex_Ioo _ _)
    · intro s hs
      exact (hslice_deriv s hs t ht).differentiableAt
    · intro s hs
      have hderiv_eq : deriv (fun u : ℝ => Real.sqrt (Φ (u, t))) s =
          fderiv ℝ Φ (s, t) (1, 0) / (2 * Real.sqrt (Φ (s, t))) :=
        (hslice_deriv s hs t ht).deriv
      have hbound := hderiv_bound s hs t ht
      rw [hderiv_eq]
      change ‖fderiv ℝ Φ (s, t) (1, 0) / (2 * Real.sqrt (Φ (s, t)))‖₊ ≤ C.toNNReal
      rw [show ‖fderiv ℝ Φ (s, t) (1, 0) / (2 * Real.sqrt (Φ (s, t)))‖₊ =
          Real.toNNReal ‖fderiv ℝ Φ (s, t) (1, 0) /
            (2 * Real.sqrt (Φ (s, t)))‖ by
        rw [Real.toNNReal_of_nonneg (norm_nonneg _)]
        rfl]
      exact Real.toNNReal_le_toNNReal hbound
  have hcont_slice : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ),
      ContinuousOn (fun t : ℝ => Real.sqrt (Φ (s, t))) (Set.Icc a b) := by
    intro s hs
    have hmaps : MapsTo (fun t : ℝ => (s, t)) (Set.Icc a b) S := by
      intro t ht
      exact hKsubS ⟨⟨hs.1.le, hs.2.le⟩, ht⟩
    have hpath : ContinuousOn (fun t : ℝ => (s, t)) (Set.Icc a b) :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact Real.continuous_sqrt.comp_continuousOn (hΦ.continuousOn.comp hpath hmaps)
  have hF_meas : ∀ᶠ s in 𝓝 s₀,
      AEStronglyMeasurable (fun t : ℝ => Real.sqrt (Φ (s, t)))
        (volume.restrict (Set.uIoc a b)) := by
    filter_upwards [Ioo_mem_nhds (a := s₀ - δ) (b := s₀ + δ) (by linarith) (by linarith)] with s hs
    exact ((hcont_slice s hs).mono (by
      rw [Set.uIoc_of_le hab]
      exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
  have hs₀Ioo : s₀ ∈ Set.Ioo (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have hF_int : IntervalIntegrable (fun t : ℝ => Real.sqrt (Φ (s₀, t))) volume a b :=
    (hcont_slice s₀ hs₀Ioo).intervalIntegrable_of_Icc hab
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => fderiv ℝ Φ (s₀, t) (1, 0) / (2 * Real.sqrt (Φ (s₀, t))))
      (volume.restrict (Set.uIoc a b)) := by
    have hmaps : MapsTo (fun t : ℝ => (s₀, t)) (Set.Icc a b) K := by
      intro t ht
      exact ⟨⟨by linarith, by linarith⟩, ht⟩
    have hpath : ContinuousOn (fun t : ℝ => (s₀, t)) (Set.Icc a b) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hnum : ContinuousOn (fun t : ℝ => fderiv ℝ Φ (s₀, t) (1, 0)) (Set.Icc a b) := by
      have hcomp : ContinuousOn (fun t : ℝ => fderiv ℝ Φ (s₀, t)) (Set.Icc a b) :=
        hdercont.comp hpath hmaps
      exact hcomp.clm_apply continuousOn_const
    have hden : ContinuousOn (fun t : ℝ => 2 * Real.sqrt (Φ (s₀, t))) (Set.Icc a b) :=
      continuousOn_const.mul (hcont_slice s₀ hs₀Ioo)
    have hquot : ContinuousOn
        (fun t : ℝ => fderiv ℝ Φ (s₀, t) (1, 0) / (2 * Real.sqrt (Φ (s₀, t))))
        (Set.Icc a b) := by
      refine hnum.div hden ?_
      intro t ht
      have hpK : (s₀, t) ∈ K := ⟨⟨by linarith, by linarith⟩, ht⟩
      have hc := hcle (s₀, t) hpK
      exact ne_of_gt (by linarith)
    exact (hquot.mono (by
      rw [Set.uIoc_of_le hab]
      exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
  have h_lipsch : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
      LipschitzOnWith (Real.nnabs C)
        (fun s : ℝ => Real.sqrt (Φ (s, t))) (Set.Ioo (s₀ - δ) (s₀ + δ)) := by
    filter_upwards with t ht
    rw [Set.uIoc_of_le hab] at ht
    have h := hlip t ⟨le_of_lt ht.1, ht.2⟩
    have hnn : Real.nnabs C = C.toNNReal := by
      ext
      simp only [Real.coe_nnabs, Real.coe_toNNReal _ hCnonneg, abs_of_nonneg hCnonneg]
    simpa only [hnn] using h
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
      HasDerivAt (fun s : ℝ => Real.sqrt (Φ (s, t)))
        (fderiv ℝ Φ (s₀, t) (1, 0) / (2 * Real.sqrt (Φ (s₀, t)))) s₀ := by
    filter_upwards with t ht
    rw [Set.uIoc_of_le hab] at ht
    exact hslice_deriv s₀ hs₀Ioo t ⟨le_of_lt ht.1, ht.2⟩
  have hs : Set.Ioo (s₀ - δ) (s₀ + δ) ∈ 𝓝 s₀ :=
    Ioo_mem_nhds (a := s₀ - δ) (b := s₀ + δ) (by linarith) (by linarith)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume) (a := a) (b := b) (F := fun s t => Real.sqrt (Φ (s, t)))
    (F' := fun t => fderiv ℝ Φ (s₀, t) (1, 0) / (2 * Real.sqrt (Φ (s₀, t))))
    (x₀ := s₀) (bound := fun _ => C) (s := Set.Ioo (s₀ - δ) (s₀ + δ)) hs hF_meas hF_int
    hF'_meas h_lipsch intervalIntegrable_const h_diff).2

end
