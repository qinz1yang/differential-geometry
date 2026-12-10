module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Map
public import DifferentialGeometry.Analysis.Calculus.ParametricIntegral

public section

universe u v w

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Integration.Measure.Parametric

theorem hasFDerivAt_integral_compactOn
    {X V W : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [T2Space X] [SecondCountableTopology X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set V} (hU : IsOpen U)
    (F : V → X → W) (F' : V → X → (V →L[ℝ] W))
    (hF : ContinuousOn (fun p : V × X => F p.1 p.2) (U ×ˢ (Set.univ : Set X)))
    (hF' : ContinuousOn (fun p : V × X => F' p.1 p.2) (U ×ˢ (Set.univ : Set X)))
    (hdiff : ∀ u : V, u ∈ U → ∀ x : X,
      HasFDerivAt (fun v : V => F v x) (F' u x) u)
    (u : V) (hu : u ∈ U) :
    HasFDerivAt (fun v : V => ∫ x, F v x ∂μ) (∫ x, F' u x ∂μ) u := by
  have hslice (v : V) (hv : v ∈ U) : Continuous (F v) := by
    rw [← continuousOn_univ]
    exact hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x _ => ⟨hv, mem_univ x⟩)
  have hslice' : Continuous (F' u) := by
    rw [← continuousOn_univ]
    exact hF'.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x _ => ⟨hu, mem_univ x⟩)
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (univ : Set X)).exists_bound_of_continuousOn
    hslice'.continuousOn
  let A := (U ×ˢ (univ : Set X)) ∩
    (fun p : V × X => ‖F' p.1 p.2‖) ⁻¹' Iio (C + 1)
  have hA : IsOpen A :=
    hF'.norm.isOpen_inter_preimage (hU.prod isOpen_univ) isOpen_Iio
  have hsub : ({u} : Set V) ×ˢ (univ : Set X) ⊆ A := by
    rintro ⟨v, x⟩ ⟨rfl, hx⟩
    exact ⟨⟨hu, hx⟩, (hC x hx).trans_lt (lt_add_one C)⟩
  obtain ⟨S, T, hS, _, huS, hT, hST⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hA hsub
  have hnear : S ∩ U ∈ 𝓝 u :=
    (hS.inter hU).mem_nhds ⟨singleton_subset_iff.mp huS, hu⟩
  have hmeas : ∀ᶠ v in 𝓝 u, AEStronglyMeasurable (F v) μ := by
    filter_upwards [hnear] with v hv
    exact (hslice v hv.2).aestronglyMeasurable
  have hint : Integrable (F u) μ :=
    integrableOn_univ.mp ((hslice u hu).continuousOn.integrableOn_compact isCompact_univ)
  have hbound : ∀ᵐ x ∂μ, ∀ v ∈ S ∩ U, ‖F' v x‖ ≤ C + 1 := by
    filter_upwards [] with x
    intro v hv
    exact le_of_lt (hST (show (v, x) ∈ S ×ˢ T from ⟨hv.1, hT (mem_univ x)⟩)).2
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hnear hmeas hint
    hslice'.aestronglyMeasurable hbound (integrable_const (C + 1))
    (Filter.Eventually.of_forall fun x v hv => hdiff v hv.2 x)

theorem hasFDerivAt_integral_compact
    {X V W : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [T2Space X] [SecondCountableTopology X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure X) [IsFiniteMeasure μ]
    (F : V → X → W) (F' : V → X → (V →L[ℝ] W))
    (hF : Continuous (fun p : V × X => F p.1 p.2))
    (hF' : Continuous (fun p : V × X => F' p.1 p.2))
    (hdiff : ∀ u : V, ∀ x : X,
      HasFDerivAt (fun v : V => F v x) (F' u x) u)
    (u : V) :
    HasFDerivAt (fun v : V => ∫ x, F v x ∂μ) (∫ x, F' u x ∂μ) u := by
  exact hasFDerivAt_integral_compactOn μ isOpen_univ F F' hF.continuousOn hF'.continuousOn
    (fun v _ x => hdiff v x) u (mem_univ u)

theorem fderiv_integral_compact
    {X V W : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [T2Space X] [SecondCountableTopology X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure X) [IsFiniteMeasure μ]
    (F : V → X → W) (F' : V → X → (V →L[ℝ] W))
    (hF : Continuous (fun p : V × X => F p.1 p.2))
    (hF' : Continuous (fun p : V × X => F' p.1 p.2))
    (hdiff : ∀ u : V, ∀ x : X,
      HasFDerivAt (fun v : V => F v x) (F' u x) u)
    (u : V) :
    fderiv ℝ (fun v : V => ∫ x, F v x ∂μ) u = ∫ x, F' u x ∂μ :=
  (hasFDerivAt_integral_compact μ F F' hF hF' hdiff u).fderiv

theorem continuous_fderiv_integral_compact
    {X V W : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [T2Space X] [SecondCountableTopology X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure X) [IsFiniteMeasure μ]
    (F : V → X → W) (F' : V → X → (V →L[ℝ] W))
    (F'' : V → X → (V →L[ℝ] (V →L[ℝ] W)))
    (hF : Continuous (fun p : V × X => F p.1 p.2))
    (hF' : Continuous (fun p : V × X => F' p.1 p.2))
    (hF'' : Continuous (fun p : V × X => F'' p.1 p.2))
    (hdiff : ∀ u : V, ∀ x : X,
      HasFDerivAt (fun v : V => F v x) (F' u x) u)
    (hdiff' : ∀ u : V, ∀ x : X,
      HasFDerivAt (fun v : V => F' v x) (F'' u x) u) :
    Continuous (fun u : V => fderiv ℝ (fun v : V => ∫ x, F v x ∂μ) u) := by
  let D : V → (V →L[ℝ] W) := fun u => ∫ x, F' u x ∂μ
  have hDdiff : Differentiable ℝ D := by
    intro u
    exact (hasFDerivAt_integral_compact μ F' F'' hF' hF'' hdiff' u).differentiableAt
  have hEq : (fun u : V => fderiv ℝ (fun v : V => ∫ x, F v x ∂μ) u) = D := by
    funext u
    exact fderiv_integral_compact μ F F' hF hF' hdiff u
  rw [hEq]
  exact hDdiff.continuous

private theorem contDiffOn_integral_subtype_of_isCompact_nat
    {V : Type u} {X : Type w} {F : Type (max u v)}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) {K : Set X} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] {U : Set V} {Ω : Set (V × X)}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hsub : U ×ˢ K ⊆ Ω)
    {f : V × X → F} (hf : ContDiffOn ℝ n f Ω) :
    ContDiffOn ℝ n (fun v => ∫ s : K, f (v, s) ∂μ) U := by
  let μX : Measure X := Measure.map (Subtype.val : K → X) μ
  have hval : MeasurableEmbedding (Subtype.val : K → X) :=
    MeasurableEmbedding.subtype_coe hK.measurableSet
  have : IsFiniteMeasure (μX.restrict K) := inferInstance
  have h := DifferentialGeometry.Analysis.contDiffOn_integral_of_isCompact n hK μX hU hΩ hsub hf
  refine h.congr ?_
  intro v _
  have hae : ∀ᵐ x ∂μX, x ∈ K := by
    have hrange : range (Subtype.val : K → X) = K := Subtype.range_coe
    exact hrange ▸ ae_map_mem_range (f := (Subtype.val : K → X))
      (by rw [Subtype.range_coe]; exact hK.measurableSet) hval.measurable.aemeasurable
  have hrestrict : μX.restrict K = μX := Measure.restrict_eq_self_of_ae_mem hae
  rw [show (∫ s in K, f (v, s) ∂μX) = ∫ s, f (v, s) ∂(μX.restrict K) from rfl, hrestrict]
  exact (hval.integral_map (fun x : X => f (v, x))).symm

theorem contDiffOn_integral_subtype_of_isCompact
    {V : Type u} {X : Type w} {F : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞) {K : Set X} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] {U : Set V} {Ω : Set (V × X)}
    (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hsub : U ×ˢ K ⊆ Ω) {f : V × X → F}
    (hf : ContDiffOn ℝ n f Ω) :
    ContDiffOn ℝ n (fun v => ∫ s : K, f (v, s) ∂μ) U := by
  suffices hnat : ∀ m : ℕ, (m : ℕ∞) ≤ n → ContDiffOn ℝ m
      (fun v => ∫ s : K, f (v, s) ∂μ) U by
    cases n using ENat.recTopCoe with
    | top => exact contDiffOn_infty.mpr (fun m => hnat m le_top)
    | coe m => exact hnat m le_rfl
  intro m hm
  let L : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  have hlift : ContDiffOn ℝ m (fun z => L.symm (f z)) Ω :=
    L.symm.contDiff.comp_contDiffOn (hf.of_le (by exact_mod_cast hm))
  have hi := contDiffOn_integral_subtype_of_isCompact_nat m hK μ hU hΩ hsub hlift
  have h := L.contDiff.comp_contDiffOn hi
  apply h.congr
  intro x _
  simp only [Function.comp_apply, ← L.integral_comp_comm, L.apply_symm_apply]

end DifferentialGeometry.Analysis.Integration.Measure.Parametric

namespace DifferentialGeometry.Analysis.Integration.Measure

open Filter MeasureTheory Set
open scoped _root_.Topology ContDiff

private theorem hasDerivAt_integral_compactOn_scalar
    {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] {T : Set ℝ} (hT : IsOpen T)
    (f d : ℝ → X → ℝ)
    (hf : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (T ×ˢ univ))
    (hd : ContinuousOn (fun p : ℝ × X => d p.1 p.2) (T ×ˢ univ))
    (hderiv : ∀ t ∈ T, ∀ x, HasDerivAt (fun s => f s x) (d t x) t)
    {t : ℝ} (ht : t ∈ T) :
    HasDerivAt (fun s => ∫ x, f s x ∂μ) (∫ x, d t x ∂μ) t := by
  let L : ℝ → X → ℝ →L[ℝ] ℝ := fun s x =>
    ContinuousLinearMap.toSpanSingleton ℝ (d s x)
  have hL : ContinuousOn (fun p : ℝ × X => L p.1 p.2) (T ×ˢ univ) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp_continuousOn hd
  have hI : Integrable (L t) μ := by
    have hc : Continuous (L t) := by
      rw [← continuousOn_univ]
      exact hL.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x _ => ⟨ht, mem_univ x⟩)
    exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  have hh := (DifferentialGeometry.Analysis.Integration.Measure.Parametric.hasFDerivAt_integral_compactOn μ hT f L hf hL
    (fun s hs x => (hderiv s hs x).hasFDerivAt) t ht).hasDerivAt
  rw [ContinuousLinearMap.integral_apply hI] at hh
  simpa only [L, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hh

private theorem hasDerivAt_slice
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set (ℝ × X)} (hΩ : IsOpen Ω) {f : ℝ × X → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {t : ℝ} {z : X} (hp : (t, z) ∈ Ω) :
    HasDerivAt (fun s => f (s, z)) (fderiv ℝ f (t, z) (1, 0)) t := by
  have h := ((hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : X)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  exact h.comp_hasDerivAt t h2

private theorem hasDerivAt_deriv_integral_subtype_of_contDiffOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
    {K : Set X} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ]
    {T : Set ℝ} {Ω : Set (ℝ × X)}
    (hT : IsOpen T) (hΩ : IsOpen Ω) (hsub : T ×ˢ K ⊆ Ω)
    {f : ℝ × X → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    Integrable (fun z : K => deriv (fun t => f (t, z)) t₀) μ ∧
    Integrable (fun z : K => deriv (deriv (fun t => f (t, z))) t₀) μ ∧
    (∀ t ∈ T, HasDerivAt (fun s => ∫ z : K, f (s, z) ∂μ)
      (∫ z : K, deriv (fun s => f (s, z)) t ∂μ) t) ∧
      HasDerivAt (deriv (fun t => ∫ z : K, f (t, z) ∂μ))
        (∫ z : K, deriv (deriv (fun t => f (t, z))) t₀ ∂μ) t₀ := by
  let D1 : ℝ × X → ℝ := fun p => fderiv ℝ f p (1, 0)
  let D2 : ℝ × X → ℝ := fun p => fderiv ℝ D1 p (1, 0)
  have hD1 : ContDiffOn ℝ ∞ D1 Ω :=
    (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hD2 : ContDiffOn ℝ ∞ D2 Ω :=
    (hD1.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hd (t : ℝ) (ht : t ∈ T) (z : X) (hz : z ∈ K) :
      HasDerivAt (fun s => f (s, z)) (D1 (t, z)) t :=
    hasDerivAt_slice hΩ hf (hsub ⟨ht, hz⟩)
  have hd1 (t : ℝ) (ht : t ∈ T) (z : X) (hz : z ∈ K) :
      HasDerivAt (fun s => D1 (s, z)) (D2 (t, z)) t :=
    hasDerivAt_slice hΩ hD1 (hsub ⟨ht, hz⟩)
  have hD1eq (t : ℝ) (ht : t ∈ T) (z : X) (hz : z ∈ K) :
      deriv (fun s => f (s, z)) t = D1 (t, z) := (hd t ht z hz).deriv
  have hD2eq (z : X) (hz : z ∈ K) :
      deriv (deriv (fun t => f (t, z))) t₀ = D2 (t₀, z) := by
    have heq : deriv (fun t => f (t, z)) =ᶠ[𝓝 t₀] fun t => D1 (t, z) := by
      filter_upwards [hT.mem_nhds ht₀] with t ht
      exact hD1eq t ht z hz
    exact ((hd1 t₀ ht₀ z hz).congr_of_eventuallyEq heq).deriv
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hint2 : Integrable (fun z : K => deriv (deriv (fun t => f (t, z))) t₀) μ := by
    have hc : ContinuousOn (fun z : K => D2 (t₀, z)) univ :=
      hD2.continuousOn.comp (continuousOn_const.prodMk continuous_subtype_val.continuousOn)
        (fun z _ => hsub ⟨ht₀, z.property⟩)
    have h := hc.integrableOn_of_subset_isCompact (μ := μ) isCompact_univ
      MeasurableSet.univ subset_rfl (measure_lt_top μ univ).ne
    rw [IntegrableOn, Measure.restrict_univ] at h
    exact h.congr (Eventually.of_forall (fun z => (hD2eq z z.property).symm))
  have hint1 : Integrable (fun z : K => deriv (fun t => f (t, z)) t₀) μ := by
    have hc : ContinuousOn (fun z : K => D1 (t₀, z)) univ :=
      hD1.continuousOn.comp (continuousOn_const.prodMk continuous_subtype_val.continuousOn)
        (fun z _ => hsub ⟨ht₀, z.property⟩)
    have h := hc.integrableOn_of_subset_isCompact (μ := μ) isCompact_univ
      MeasurableSet.univ subset_rfl (measure_lt_top μ univ).ne
    rw [IntegrableOn, Measure.restrict_univ] at h
    exact h.congr (Eventually.of_forall (fun z => (hD1eq t₀ ht₀ z z.property).symm))
  have hc : ContinuousOn (fun p : ℝ × K => f (p.1, (p.2 : X))) (T ×ˢ univ) :=
    hf.continuousOn.comp (by fun_prop) (fun p hp => hsub ⟨hp.1, p.2.property⟩)
  have hc1 : ContinuousOn (fun p : ℝ × K => D1 (p.1, (p.2 : X))) (T ×ˢ univ) :=
    hD1.continuousOn.comp (by fun_prop) (fun p hp => hsub ⟨hp.1, p.2.property⟩)
  have hc2 : ContinuousOn (fun p : ℝ × K => D2 (p.1, (p.2 : X))) (T ×ˢ univ) :=
    hD2.continuousOn.comp (by fun_prop) (fun p hp => hsub ⟨hp.1, p.2.property⟩)
  have hfirst (t : ℝ) (ht : t ∈ T) :
      HasDerivAt (fun s => ∫ z : K, f (s, z) ∂μ) (∫ z : K, D1 (t, z) ∂μ) t := by
    let L : ℝ → K → ℝ →L[ℝ] ℝ := fun s z => ContinuousLinearMap.toSpanSingleton ℝ (D1 (s, z))
    have hL : ContinuousOn (fun p : ℝ × K => L p.1 p.2) (T ×ˢ univ) :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp_continuousOn hc1
    have hI : Integrable (L t) μ := by
      have hcont : Continuous (L t) := by
        rw [continuous_iff_continuousAt]
        intro z
        exact (hL.continuousAt ((hT.prod isOpen_univ).mem_nhds ⟨ht, mem_univ z⟩)).comp
          (continuousAt_const.prodMk continuousAt_id)
      exact integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ)
    have hh := (DifferentialGeometry.Analysis.Integration.Measure.Parametric.hasFDerivAt_integral_compactOn
      (X := K) (V := ℝ) (W := ℝ) μ (U := T) hT
      (fun s (z : K) => f (s, z)) L hc hL
      (fun s hs z => (hd s hs z z.property).hasFDerivAt) t ht).hasDerivAt
    rw [ContinuousLinearMap.integral_apply hI] at hh
    simpa only [L, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hh
  have hsecond : HasDerivAt (fun t => ∫ z : K, D1 (t, z) ∂μ)
      (∫ z : K, D2 (t₀, z) ∂μ) t₀ := by
    let L : ℝ → K → ℝ →L[ℝ] ℝ := fun s z => ContinuousLinearMap.toSpanSingleton ℝ (D2 (s, z))
    have hL : ContinuousOn (fun p : ℝ × K => L p.1 p.2) (T ×ˢ univ) :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp_continuousOn hc2
    have hI : Integrable (L t₀) μ := by
      have hcont : Continuous (L t₀) := by
        rw [continuous_iff_continuousAt]
        intro z
        exact (hL.continuousAt ((hT.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ z⟩)).comp
          (continuousAt_const.prodMk continuousAt_id)
      exact integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ)
    have hh := (DifferentialGeometry.Analysis.Integration.Measure.Parametric.hasFDerivAt_integral_compactOn
      (X := K) (V := ℝ) (W := ℝ) μ (U := T) hT
      (fun s (z : K) => D1 (s, z)) L hc1 hL
      (fun s hs z => (hd1 s hs z z.property).hasFDerivAt) t₀ ht₀).hasDerivAt
    rw [ContinuousLinearMap.integral_apply hI] at hh
    simpa only [L, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hh
  have heq : deriv (fun t => ∫ z : K, f (t, z) ∂μ) =ᶠ[𝓝 t₀]
      fun t => ∫ z : K, D1 (t, z) ∂μ := by
    filter_upwards [hT.mem_nhds ht₀] with t ht
    exact (hfirst t ht).deriv
  have hsecond' := hsecond.congr_of_eventuallyEq heq
  have hcoeff (t : ℝ) (ht : t ∈ T) : (∫ z : K, D1 (t, z) ∂μ) =
      ∫ z : K, deriv (fun s => f (s, z)) t ∂μ :=
    integral_congr_ae (Eventually.of_forall (fun z => (hD1eq t ht z z.property).symm))
  have hcoeff2 : (∫ z : K, D2 (t₀, z) ∂μ) =
      ∫ z : K, deriv (deriv (fun t => f (t, z))) t₀ ∂μ :=
    integral_congr_ae (Eventually.of_forall (fun z => (hD2eq z z.property).symm))
  refine ⟨hint1, hint2, ?_, ?_⟩
  · intro t ht
    have h := hfirst t ht
    rw [hcoeff t ht] at h
    exact h
  · rw [hcoeff2] at hsecond'
    exact hsecond'

theorem hasDerivAt_deriv_setIntegral_of_contDiffOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
    (μ : Measure X) {K : Set X} (hK : IsCompact K) [IsFiniteMeasure (μ.restrict K)]
    {T : Set ℝ} {Ω : Set (ℝ × X)}
    (hT : IsOpen T) (hΩ : IsOpen Ω) (hsub : T ×ˢ K ⊆ Ω)
    {f : ℝ × X → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IntegrableOn (fun x => deriv (fun t => f (t, x)) t₀) K μ ∧
    IntegrableOn (fun x => deriv (deriv (fun t => f (t, x))) t₀) K μ ∧
    (∀ t ∈ T, HasDerivAt (fun s => ∫ x in K, f (s, x) ∂μ)
      (∫ x in K, deriv (fun s => f (s, x)) t ∂μ) t) ∧
      HasDerivAt (deriv (fun t => ∫ x in K, f (t, x) ∂μ))
        (∫ x in K, deriv (deriv (fun t => f (t, x))) t₀ ∂μ) t₀ := by
  let μK : Measure K := Measure.comap (Subtype.val : K → X) μ
  have hval : MeasurableEmbedding (Subtype.val : K → X) :=
    MeasurableEmbedding.subtype_coe hK.measurableSet
  have hμK : μK = Measure.comap (Subtype.val : K → X) (μ.restrict K) := by
    ext s hs
    dsimp only [μK]
    rw [Measure.comap_apply _ Subtype.coe_injective (fun s hs => hval.measurableSet_image.2 hs) μ hs,
      Measure.comap_apply _ Subtype.coe_injective (fun s hs => hval.measurableSet_image.2 hs)
        (μ.restrict K) hs,
      Measure.restrict_apply' hK.measurableSet,
      Set.inter_eq_left.mpr (by rintro _ ⟨a, _, rfl⟩; exact a.property)]
  have : IsFiniteMeasure μK := by
    rw [hμK]
    infer_instance
  obtain ⟨hi1, hi2, hfirst, hsecond⟩ :=
    hasDerivAt_deriv_integral_subtype_of_contDiffOn hK μK hT hΩ hsub hf ht₀
  have hInt (g : X → ℝ) : (∫ x : K, g x ∂μK) = ∫ x in K, g x ∂μ :=
    integral_subtype_comap hK.measurableSet g
  have hi1' : IntegrableOn (fun x => deriv (fun t => f (t, x)) t₀) K μ := by
    refine (integrableOn_iff_comap_subtypeVal (f := fun x => deriv (fun t => f (t, x)) t₀)
      hK.measurableSet).2 ?_
    change Integrable (fun z : K => deriv (fun t => f (t, z)) t₀) μK
    exact hi1
  have hi2' : IntegrableOn (fun x => deriv (deriv (fun t => f (t, x))) t₀) K μ := by
    refine (integrableOn_iff_comap_subtypeVal
      (f := fun x => deriv (deriv (fun t => f (t, x))) t₀) hK.measurableSet).2 ?_
    change Integrable (fun z : K => deriv (deriv (fun t => f (t, z))) t₀) μK
    exact hi2
  refine ⟨hi1', hi2', ?_, ?_⟩
  · intro t ht
    have h := hfirst t ht
    have hfun : (fun s => ∫ z : K, f (s, z) ∂μK) = (fun s => ∫ z in K, f (s, z) ∂μ) :=
      funext (fun s => hInt (fun x => f (s, x)))
    rw [hfun, hInt (fun x => deriv (fun s => f (s, x)) t)] at h
    exact h
  · have hfun : (fun t => ∫ z : K, f (t, z) ∂μK) = (fun t => ∫ z in K, f (t, z) ∂μ) :=
      funext (fun t => hInt (fun x => f (t, x)))
    rw [hfun, hInt (fun x => deriv (deriv (fun t => f (t, x))) t₀)] at hsecond
    exact hsecond

end DifferentialGeometry.Analysis.Integration.Measure

end
