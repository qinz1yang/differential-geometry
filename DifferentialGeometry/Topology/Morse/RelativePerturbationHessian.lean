module

public import DifferentialGeometry.Topology.Morse.RegularZeroTangent
public import DifferentialGeometry.Topology.Morse.RelativePerturbationZeroLocus
public import DifferentialGeometry.Topology.Morse.CriticalPoints

public section

set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Morse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

omit [FiniteDimensional ℝ E] in
private theorem surjective_kernel_projection_iff
    {P B T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup T] [NormedSpace ℝ T] (D : (P × E) →L[ℝ] B) (L : T →L[ℝ] (P × E))
    (hL : L.toLinearMap.range = D.ker) (hP : Surjective (D.comp (ContinuousLinearMap.inl ℝ P E))) :
    Surjective ((ContinuousLinearMap.fst ℝ P E).comp L) ↔
      Surjective (D.comp (ContinuousLinearMap.inr ℝ P E)) := by
  have hsplit (p : P) (e : E) : D (p,e) = D (p,0) + D (0,e) := by
    rw [← map_add]
    simp
  constructor
  · intro hπ b
    obtain ⟨p,hp⟩ := hP b
    obtain ⟨t,ht⟩ := hπ p
    have hz : D (L t) = 0 := by
      apply (LinearMap.mem_ker).mp
      rw [← hL]
      exact ⟨t,rfl⟩
    refine ⟨-(L t).2,?_⟩
    change D (0,-(L t).2) = b
    have hh : D (p,(L t).2) = 0 := by simpa only [show p = (L t).1 from ht.symm] using hz
    rw [hsplit] at hh
    change D (p,0) = b at hp
    have hn : D (0,-(L t).2) = -(D (0,(L t).2)) := by rw [← map_neg]; simp only [Prod.neg_mk, neg_zero]
    rw [hn]
    exact neg_eq_iff_add_eq_zero.mpr (by simpa only [hp, add_comm] using hh)
  · intro he p
    obtain ⟨e,he⟩ := he (-D (p,0))
    have hmem : (p,e) ∈ L.toLinearMap.range := by
      rw [hL]
      change D (p,e) = 0
      change D (0,e) = -D (p,0) at he
      rw [hsplit,he,add_neg_cancel]
    obtain ⟨t,ht⟩ := hmem
    exact ⟨t,congrArg Prod.fst ht⟩

theorem range_mfderiv_perturbationZero_inclusion {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (q : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0}) :
    let _ := perturbationZeroChartedSpace hf hφ
    LinearMap.range (show (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) × E) from
      mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, (Fin n → ℝ) × E)
        (Subtype.val : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
          perturbationDifferential f φ q = 0} → (Fin n → ℝ) × E) q).toLinearMap =
      (fderiv ℝ (perturbationDifferential f φ) q.val).ker := by
  let hr := fun q (hq : q ∈ regularPerturbationDomain φ) (_ : perturbationDifferential f φ q = 0) =>
    surjective_fderiv_perturbationDifferential hf hφ q hq.2
  let C := regularZeroChartedSpace (isOpen_regularPerturbationDomain hφ)
    ((contDiff_perturbationDifferential hf hφ).of_le (by simp)).contDiffOn hr
  have hh : ∀ (d : ℕ) (hd : Module.finrank ℝ ((Fin n → ℝ) × E) -
      Module.finrank ℝ (E →L[ℝ] ℝ) = d),
      let _ : ChartedSpace (Fin d → ℝ)
        {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0} := hd ▸ C
      LinearMap.range (show (Fin d → ℝ) →L[ℝ] ((Fin n → ℝ) × E) from
        mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, (Fin n → ℝ) × E)
          (Subtype.val : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
            perturbationDifferential f φ q = 0} → (Fin n → ℝ) × E) q).toLinearMap =
        (fderiv ℝ (perturbationDifferential f φ) q.val).ker := by
    intro d hd
    cases hd
    exact range_mfderiv_regularZero_inclusion _ _ _ q
  exact hh n (perturbationZero_finrank (E := E) (n := n))

omit [FiniteDimensional ℝ E] in
theorem fderiv_fderiv_finitePerturbation {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (q : (Fin n → ℝ) × E) :
    fderiv ℝ (fderiv ℝ (finitePerturbation f φ q.1)) q.2 =
      (fderiv ℝ (perturbationDifferential f φ) q).comp
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) E) := by
  exact (((contDiff_perturbationDifferential hf hφ).differentiable (by simp) q).hasFDerivAt.comp
    q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv

omit [FiniteDimensional ℝ E] in
theorem fderiv_perturbationDifferential_comp_inl {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (q : (Fin n → ℝ) × E) :
    (fderiv ℝ (perturbationDifferential f φ) q).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) E) =
      parameterDifferential (I := 𝓘(ℝ, E)) φ q.2 := by
  have hd := ((contDiff_perturbationDifferential hf hφ).differentiable (by simp) q).hasFDerivAt
  have hh := hd.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)
  exact hh.unique
    (hasFDerivAt_perturbationDifferential_parameter (hf.differentiable (by simp) q.2)
      (fun i => (hφ i).differentiable (by simp) q.2) q.1)

theorem regular_perturbationZero_projection_iff {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (q : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0}) :
    let _ := perturbationZeroChartedSpace hf hφ
    Surjective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      (fun y : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
        perturbationDifferential f φ q = 0} => y.val.1) q) ↔
      Bijective (fderiv ℝ (fderiv ℝ (finitePerturbation f φ q.val.1)) q.val.2) := by
  let _ := perturbationZeroChartedSpace hf hφ
  let P := Fin n → ℝ
  let Z := {q : P × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0}
  let L : P →L[ℝ] (P × E) := mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P × E) (Subtype.val : Z → P × E) q
  let D := fderiv ℝ (perturbationDifferential f φ) q.val
  let H := fderiv ℝ (fderiv ℝ (finitePerturbation f φ q.val.1)) q.val.2
  let DP : P →L[ℝ] P := mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) (fun y : Z => y.val.1) q
  have hL : L.toLinearMap.range = D.ker := range_mfderiv_perturbationZero_inclusion hf hφ q
  have hDP : DP = (ContinuousLinearMap.fst ℝ P E).comp L :=
    ((ContinuousLinearMap.fst ℝ P E).hasMFDerivAt.comp q
      ((contMDiff_perturbationZero_inclusion hf hφ).mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv
  have hH : H = D.comp (ContinuousLinearMap.inr ℝ P E) := fderiv_fderiv_finitePerturbation hf hφ q.val
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq).symm
  have hbij : Bijective H ↔ Surjective H :=
    ⟨fun h => h.2, fun h => ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr h,h⟩⟩
  change Surjective DP ↔ Bijective H
  rw [hDP,hbij,hH]
  apply surjective_kernel_projection_iff D L hL
  change Surjective ((fderiv ℝ (perturbationDifferential f φ) q.val).comp
    (ContinuousLinearMap.inl ℝ (Fin n → ℝ) E))
  rw [fderiv_perturbationDifferential_comp_inl hf hφ q.val]
  exact q.property.1.2

private theorem fderiv_slice_left
    {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : V × E → F} {v : V} {x : E} (hD : DifferentiableAt ℝ D (v, x)) :
    fderiv ℝ (fun v' => D (v', x)) v =
      (fderiv ℝ D (v, x)).comp (ContinuousLinearMap.inl ℝ V E) := by
  have hcomp := (hD.hasFDerivAt.comp v
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) v x)).fderiv
  change fderiv ℝ (D ∘ (fun v' => (v', x))) v = _
  exact hcomp

private theorem fderiv_slice_right
    {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : V × E → F} {v : V} {x : E} (hD : DifferentiableAt ℝ D (v, x)) :
    fderiv ℝ (fun x' => D (v, x')) x =
      (fderiv ℝ D (v, x)).comp (ContinuousLinearMap.inr ℝ V E) := by
  have hcomp := (hD.hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) v x)).fderiv
  change fderiv ℝ (D ∘ (fun x' => (v, x'))) x = _
  exact hcomp

private theorem ae_bijective_hessian_of_surjective_parameterDeriv_model
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    [MeasurableSpace V] [BorelSpace V]
    (μ : MeasureTheory.Measure V) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    {F : V × E → ℝ} (hF : ContDiff ℝ ∞ F)
    {K : Set E} (hK : IsCompact K)
    (hsurj : ∀ x ∈ K, ∀ v, Surjective
      (fderiv ℝ (fun v' => fderiv ℝ (fun z => F (v', z)) x) v)) :
    ∀ᵐ v ∂μ, ∀ x ∈ K, fderiv ℝ (fun z => F (v, z)) x = 0 →
      Bijective (fderiv ℝ (fderiv ℝ (fun z => F (v, z))) x) := by
  let D : V × E → (E →L[ℝ] ℝ) := fun q => fderiv ℝ (fun z => F (q.1, z)) q.2
  have hF' : ContDiff ℝ ∞ (Function.uncurry fun q : V × E => fun z : E => F (q.1, z)) :=
    hF.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  have hD : ContDiff ℝ ∞ D := hF'.fderiv contDiff_snd (by simp)
  have hDfderiv : ContDiff ℝ ∞ (fderiv ℝ D) := hD.fderiv_right (m := ∞) (by simp)
  let P : V × E → (V →L[ℝ] (E →L[ℝ] ℝ)) :=
    fun q => (fderiv ℝ D q).comp (ContinuousLinearMap.inl ℝ V E)
  have hP : Continuous P := by
    rw [continuous_clm_apply]
    intro v'
    exact (continuous_clm_apply.mp hDfderiv.continuous) (ContinuousLinearMap.inl ℝ V E v')
  let U : Set (V × E) := {q | Surjective (P q)}
  have hU : IsOpen U := ContinuousLinearMap.isOpen_setOf_surjective.preimage hP
  have hKU : ∀ v, ({v} ×ˢ K) ⊆ U := by
    intro v q hq
    have hq1 : q.1 = v := hq.1
    have hxK : q.2 ∈ K := hq.2
    have hq' : (v, q.2) = q := by ext <;> simp [hq1]
    rw [← hq']
    change Surjective (P (v, q.2))
    have heq : P (v, q.2) = fderiv ℝ (fun v' => fderiv ℝ (fun z => F (v', z)) q.2) v := by
      rw [show P (v, q.2) = (fderiv ℝ D (v, q.2)).comp
        (ContinuousLinearMap.inl ℝ V E) from rfl]
      rw [← fderiv_slice_left (D := D) (v := v) (x := q.2)
        (hD.differentiable (by simp) (v, q.2))]
    simpa [heq] using hsurj q.2 hxK v
  have hcover' : ∀ v : V, ∃ (B : Set V) (W : Set E), IsOpen B ∧ IsOpen W ∧ v ∈ B ∧
      K ⊆ W ∧ B ×ˢ W ⊆ U := by
    intro v
    obtain ⟨B, W, hB, hW, hvB, hKW, hBW⟩ :=
      generalized_tube_lemma (isCompact_singleton (x := v)) hK hU (by
        rintro ⟨v', x⟩ ⟨hv', hxK⟩
        have hv'v : v' = v := by simpa using hv'
        rw [hv'v]
        exact hKU v ⟨rfl, hxK⟩)
    exact ⟨B, W, hB, hW, by simpa using hvB, hKW, hBW⟩
  choose B W hB hW hvB hKW hBW using hcover'
  obtain ⟨t, htcount, htcover⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun v => B v) (fun v => (hB v).mem_nhds (hvB v))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq).symm
  have hloc : ∀ v₀ : V, ∀ᵐ v ∂μ, v ∈ B v₀ → ∀ x ∈ W v₀,
      D (v, x) = 0 → Bijective (fderiv ℝ (fun y => D (v, y)) x) := by
    intro v₀
    have hreg : ∀ q ∈ B v₀ ×ˢ W v₀, D q = 0 → Surjective (fderiv ℝ D q) := by
      intro q hq hq0
      have hqU : q ∈ U := hBW v₀ hq
      have hPq : Surjective (P q) := hqU
      intro y
      obtain ⟨v', hv'⟩ := hPq y
      refine ⟨(v', 0), ?_⟩
      simpa [P] using hv'
    have hae := ae_regularValue_of_regular_on_open (S := B v₀ ×ˢ W v₀) (μ := μ)
      (hdim := hdim) ((hB v₀).prod (hW v₀)) hD hreg
    filter_upwards [hae] with v hv hvB x hxW hx
    have hsurjH : Surjective (fderiv ℝ (fun y => D (v, y)) x) := hv x ⟨hvB, hxW⟩ hx
    refine ⟨?_, hsurjH⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurjH
  have hall_t : ∀ᵐ v ∂μ, ∀ v₀ : t, v ∈ B v₀ →
      ∀ x ∈ W v₀, D (v, x) = 0 → Bijective (fderiv ℝ (fun y => D (v, y)) x) := by
    have : Countable t := htcount.to_subtype
    exact MeasureTheory.ae_all_iff.mpr (fun v₀ : t => hloc v₀)
  have hall : ∀ᵐ v ∂μ, ∀ v₀ ∈ t, v ∈ B v₀ →
      ∀ x ∈ W v₀, D (v, x) = 0 → Bijective (fderiv ℝ (fun y => D (v, y)) x) :=
    hall_t.mono (fun v hv v₀ hv₀ => hv ⟨v₀, hv₀⟩)
  filter_upwards [hall] with v hv x hxK hcrit
  have hvcover : v ∈ ⋃ v₀ ∈ t, B v₀ := by rw [htcover]; exact Set.mem_univ v
  obtain ⟨v₀, hv₀t, hvB⟩ := Set.mem_iUnion₂.mp hvcover
  have hxD : D (v, x) = 0 := hcrit
  have hbij := hv v₀ hv₀t hvB x (hKW v₀ hxK) hxD
  simpa [D] using hbij

private theorem bijective_hessian_of_isNondegenerate_model {f : E → ℝ} {x : E}
    (hf : ContDiff ℝ ∞ f)
    (hnd : DifferentialGeometry.Topology.Morse.IsNondegenerateCriticalPointAt (𝓘(ℝ, E)) f x) :
    Bijective (fderiv ℝ (fderiv ℝ f) x) := by
  have hcont : ContDiffAt ℝ 2 f x := (hf.contDiffAt).of_le (by norm_num)
  have hinj : Injective (fderiv ℝ (fderiv ℝ f) x) :=
    (DifferentialGeometry.Topology.Morse.isNondegenerateCriticalPointAt_model_iff hcont).mp hnd |>.2
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

theorem ae_isNondegenerateCriticalPointAt_of_surjective_parameterDeriv
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    [MeasurableSpace V] [BorelSpace V]
    (μ : MeasureTheory.Measure V) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    {Phi : V → E → ℝ} (hPhi : ContDiff ℝ ∞ (Function.uncurry Phi))
    {K : Set E} (hK : IsCompact K)
    (hsurj : ∀ x ∈ K, ∀ v, Surjective
      (fderiv ℝ (fun v' => fderiv ℝ (Phi v') x) v)) :
    ∀ᵐ v ∂μ, ∀ x ∈ K, fderiv ℝ (Phi v) x = 0 →
      DifferentialGeometry.Topology.Morse.IsNondegenerateCriticalPointAt
        (𝓘(ℝ, E)) (Phi v) x := by
  filter_upwards [ae_bijective_hessian_of_surjective_parameterDeriv_model
    (μ := μ) hPhi hK hsurj] with v hv x hxK hcrit
  have hPhiV : ContDiff ℝ ∞ (fun x => Phi v x) := by
    have hcomp : ContDiff ℝ ∞ (fun x => Function.uncurry Phi (v, x)) := by
      simpa only [Function.comp_def, id_eq] using
        hPhi.comp (contDiff_const.prodMk contDiff_id)
    have hEq : (fun x => Function.uncurry Phi (v, x)) = fun x => Phi v x := rfl
    rwa [hEq] at hcomp
  have hcont : ContDiffAt ℝ 2 (Phi v) x :=
    hPhiV.contDiffAt.of_le (by norm_num)
  exact (DifferentialGeometry.Topology.Morse.isNondegenerateCriticalPointAt_model_iff
    hcont).mpr ⟨hcrit, (hv x hxK hcrit).1⟩

theorem ae_nondegenerate_finitePerturbation {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    [MeasurableSpace (Fin n → ℝ)] [BorelSpace (Fin n → ℝ)]
    (μ : MeasureTheory.Measure (Fin n → ℝ)) [MeasureTheory.Measure.IsAddHaarMeasure μ] :
    ∀ᵐ p ∂μ, ∀ x : E, Surjective (parameterDifferential (I := 𝓘(ℝ, E)) φ x) →
      fderiv ℝ (finitePerturbation f φ p) x = 0 →
      Bijective (fderiv ℝ (fderiv ℝ (finitePerturbation f φ p)) x) := by
  let Phi : (Fin n → ℝ) → E → ℝ := fun v x => finitePerturbation f φ v x
  have hPhi : ContDiff ℝ ∞ (Function.uncurry Phi) := by
    change ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × E =>
      f q.2 + ∑ i, q.1 i * φ i q.2)
    refine (hf.comp contDiff_snd).add (ContDiff.sum (fun i _ => ?_))
    exact ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_fst).mul ((hφ i).comp contDiff_snd)
  let U : Set E := {x | Surjective (parameterDifferential (I := 𝓘(ℝ, E)) φ x)}
  have hU : IsOpen U := isOpen_regularPerturbationBase hφ
  have hlocal : ∀ x : U, ∃ K : Set E, IsCompact K ∧ x.val ∈ interior K ∧ K ⊆ U := by
    intro x
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds x.2)
    refine ⟨Metric.closedBall x.val (ε / 2), isCompact_closedBall x.val (ε / 2), ?_, ?_⟩
    · exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (half_pos hε))
    · exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  choose K hK hxK hKU using hlocal
  let B : U → Set U := fun x => {y | y.val ∈ interior (K x)}
  have hB (x : U) : B x ∈ nhds x := by
    rw [mem_nhds_subtype]
    exact ⟨interior (K x), isOpen_interior.mem_nhds (hxK x), fun y hy => hy⟩
  obtain ⟨t, htcount, htcover⟩ := TopologicalSpace.countable_cover_nhds (f := B) hB
  have hKae : ∀ x : U, ∀ᵐ p ∂μ, ∀ y ∈ K x,
      fderiv ℝ (finitePerturbation f φ p) y = 0 →
      Bijective (fderiv ℝ (fderiv ℝ (finitePerturbation f φ p)) y) := by
    intro x
    have hsurj : ∀ y ∈ K x, ∀ v : Fin n → ℝ, Surjective
        (fderiv ℝ (fun v' => fderiv ℝ (Phi v') y) v) := by
      intro y hy v
      have hbase : Surjective (parameterDifferential (I := 𝓘(ℝ, E)) φ y) := hKU x hy
      have hderiv : fderiv ℝ (fun v' => fderiv ℝ (Phi v') y) v =
          parameterDifferential (I := 𝓘(ℝ, E)) φ y := by
        have h := hasFDerivAt_perturbationDifferential_parameter
          (hf.differentiable (by simp) y) (fun i => (hφ i).differentiable (by simp) y) v
        exact h.fderiv
      rw [hderiv]
      exact hbase
    filter_upwards [ae_isNondegenerateCriticalPointAt_of_surjective_parameterDeriv
      (μ := μ) hPhi (K := K x) (hK x) hsurj] with p hp y hy hc
    have hPhiP : ContDiff ℝ ∞ (Phi p) := by
      have hpair : ContDiff ℝ ∞ (fun y : E => (p, y)) :=
        contDiff_const.prodMk (contDiff_id : ContDiff ℝ ∞ (fun y : E => y))
      have h := hPhi.comp hpair
      convert h using 1
      ext y
      rfl
    exact bijective_hessian_of_isNondegenerate_model hPhiP (hp y hy hc)
  have hcount : Countable t := htcount.to_subtype
  have hall : ∀ᵐ p ∂μ, ∀ x : t, ∀ y ∈ K x.val,
      fderiv ℝ (finitePerturbation f φ p) y = 0 →
      Bijective (fderiv ℝ (fderiv ℝ (finitePerturbation f φ p)) y) :=
    MeasureTheory.ae_all_iff.mpr (fun x : t => hKae x.val)
  filter_upwards [hall] with p hp y hySurj hc
  have hyU : y ∈ U := hySurj
  have hcover : (⟨y, hyU⟩ : U) ∈ ⋃ x ∈ t, B x := by
    rw [htcover]
    exact mem_univ _
  obtain ⟨x, hxt, hyB⟩ := Set.mem_iUnion₂.mp hcover
  exact hp ⟨x, hxt⟩ y (interior_subset hyB) hc

theorem exists_relative_nondegenerate_finitePerturbation {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (n : ℕ) (φ : Fin n → E → ℝ),
      (∀ i, ContDiff ℝ ∞ (φ i) ∧ HasCompactSupport (φ i) ∧ tsupport (φ i) ⊆ U) ∧
      (∃ N : Set E, IsOpen N ∧ Uᶜ ⊆ N ∧ ∀ p, EqOn (finitePerturbation f φ p) f N) ∧
      ∀ᵐ p ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)), ∀ x ∈ K,
        fderiv ℝ (finitePerturbation f φ p) x = 0 →
        Bijective (fderiv ℝ (fderiv ℝ (finitePerturbation f φ p)) x) := by
  obtain ⟨n,φ,hφ,_,hdom⟩ := exists_supported_regularPerturbationDomain hK hU hKU
  have hfix := exists_open_finitePerturbation_eq (f := f) (φ := φ) (fun i => (hφ i).2.2)
  refine ⟨n,φ,hφ,hfix,?_⟩
  let Phi : (Fin n → ℝ) → E → ℝ := fun v x => finitePerturbation f φ v x
  have hPhi : ContDiff ℝ ∞ (Function.uncurry Phi) := by
    change ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × E =>
      f q.2 + ∑ i, q.1 i * φ i q.2)
    refine (hf.comp contDiff_snd).add (ContDiff.sum (fun i _ => ?_))
    exact ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_fst).mul ((hφ i).1.comp contDiff_snd)
  have hsurj : ∀ x ∈ K, ∀ v : Fin n → ℝ, Surjective
      (fderiv ℝ (fun v' => fderiv ℝ (Phi v') x) v) := by
    intro x hx v
    have hbase : Surjective (parameterDifferential (I := 𝓘(ℝ, E)) φ x) :=
      (hdom (show ((0 : Fin n → ℝ), x) ∈
        (Set.univ ×ˢ K : Set ((Fin n → ℝ) × E)) from ⟨Set.mem_univ _, hx⟩)).2
    have hderiv : fderiv ℝ (fun v' => fderiv ℝ (Phi v') x) v =
        parameterDifferential (I := 𝓘(ℝ, E)) φ x := by
      have h := hasFDerivAt_perturbationDifferential_parameter
        (hf.differentiable (by simp) x) (fun i => (hφ i).1.differentiable (by simp) x) v
      exact h.fderiv
    rw [hderiv]
    exact hbase
  filter_upwards [ae_isNondegenerateCriticalPointAt_of_surjective_parameterDeriv
    (μ := (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))) hPhi hK hsurj]
    with p hp x hx hc
  have hPhiP : ContDiff ℝ ∞ (Phi p) := by
    have hpair : ContDiff ℝ ∞ (fun x : E => (p, x)) :=
      contDiff_const.prodMk (contDiff_id : ContDiff ℝ ∞ (fun x : E => x))
    have h := hPhi.comp hpair
    convert h using 1
    ext x
    rfl
  exact bijective_hessian_of_isNondegenerate_model hPhiP (hp x hx hc)

theorem exists_arbitrarily_small_relative_nondegenerate_finitePerturbation
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (n : ℕ) (φ : Fin n → E → ℝ),
      (∀ i, ContDiff ℝ ∞ (φ i) ∧ HasCompactSupport (φ i) ∧ tsupport (φ i) ⊆ U) ∧
      (∃ N : Set E, IsOpen N ∧ Uᶜ ⊆ N ∧ ∀ p, EqOn (finitePerturbation f φ p) f N) ∧
      ∀ ε : ℝ, 0 < ε → ∃ p : Fin n → ℝ, ‖p‖ < ε ∧ ∀ x ∈ K,
        fderiv ℝ (finitePerturbation f φ p) x = 0 →
        Bijective (fderiv ℝ (fderiv ℝ (finitePerturbation f φ p)) x) := by
  obtain ⟨n,φ,hφ,hfix,hae⟩ := exists_relative_nondegenerate_finitePerturbation hf hK hU hKU
  refine ⟨n,φ,hφ,hfix,fun ε hε => ?_⟩
  obtain ⟨p,hp,hreg⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) 0 hε).ne'
    (MeasureTheory.ae_restrict_of_ae hae)
  exact ⟨p,by simpa only [Metric.mem_ball, dist_zero_right] using hp,hreg⟩

end DifferentialGeometry.Morse
