module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Def
public import DifferentialGeometry.Topology.Morse.Handle.Partners.GeneralPosition

@[expose] public section

set_option autoImplicit false

open Set Filter
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

def levelProj (i₀ : Fin n) (v : Fin n → ℝ) : Fin n → ℝ := v - v i₀ • Pi.single i₀ (1 : ℝ)

theorem dimH_affine_zeros_le {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {S : Submodule ℝ F}
    {Z : Set E} (hZ : IsOpen Z) {Φ₀ : E → F} (hΦ₀ : ContDiffOn ℝ 1 Φ₀ Z)
    {L : E → P →L[ℝ] F} (hL : ContDiffOn ℝ 1 L Z)
    (hrange : ∀ z ∈ Z, LinearMap.range (L z : P →ₗ[ℝ] F) = S) :
    dimH {w : P | ∃ z ∈ Z, Φ₀ z + L z w = 0} ≤
      ((Module.finrank ℝ E + Module.finrank ℝ P - Module.finrank ℝ S : ℕ) : ENNReal) := by
  classical
  have key : ∀ z₀ ∈ Z, ∃ N ∈ 𝓝[Z] z₀, dimH {w : P | ∃ z ∈ N ∩ Z, Φ₀ z + L z w = 0} ≤
      ((Module.finrank ℝ E + Module.finrank ℝ P - Module.finrank ℝ S : ℕ) : ENNReal) := by
    intro z₀ hz₀
    obtain ⟨T, hT⟩ := S.exists_isCompl
    let π : F →L[ℝ] S := LinearMap.toContinuousLinearMap (S.projectionOnto T hT)
    have hπS : ∀ x : S, π (x : F) = x := fun x => Submodule.projectionOnto_apply_left hT x
    let K₀ : Submodule ℝ P := LinearMap.ker (L z₀ : P →ₗ[ℝ] F)
    obtain ⟨C, hC⟩ := K₀.exists_isCompl
    let A : E → C →L[ℝ] S := fun z => (π.comp (L z)).comp C.subtypeL
    have hA1 : ∀ z ∈ Z, ContDiffAt ℝ 1 A z := fun z hz =>
      (contDiffAt_const.clm_comp (hL.contDiffAt (hZ.mem_nhds hz))).clm_comp contDiffAt_const
    have hK₀ : Module.finrank ℝ K₀ + Module.finrank ℝ S = Module.finrank ℝ P := by
      have h := LinearMap.finrank_range_add_finrank_ker (L z₀ : P →ₗ[ℝ] F)
      rw [hrange z₀ hz₀] at h
      change Module.finrank ℝ S + Module.finrank ℝ K₀ = _ at h
      omega
    have hCd : Module.finrank ℝ C = Module.finrank ℝ S := by
      have h := Submodule.finrank_add_eq_of_isCompl hC
      omega
    have hAinj : Function.Injective (A z₀) := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hmem : L z₀ (c : P) ∈ S := by
        rw [← hrange z₀ hz₀]; exact LinearMap.mem_range_self _ _
      have h1 : π (L z₀ (c : P)) = ⟨L z₀ (c : P), hmem⟩ := hπS ⟨_, hmem⟩
      have h2 : π (L z₀ (c : P)) = 0 := hc
      have h3 : L z₀ (c : P) = 0 := by
        have := h1.symm.trans h2
        simpa using congrArg Subtype.val this
      have hcK : (c : P) ∈ K₀ := h3
      have := hC.disjoint.le_bot ⟨hcK, c.2⟩
      exact Subtype.ext ((Submodule.mem_bot ℝ).1 this)
    let e₀ : C ≃L[ℝ] S :=
      (LinearMap.linearEquivOfInjective (A z₀ : C →ₗ[ℝ] S) hAinj hCd).toContinuousLinearEquiv
    have he₀ : (e₀ : C →L[ℝ] S) = A z₀ := by ext; rfl
    have hAc : ContinuousOn A Z := fun z hz => (hA1 z hz).continuousAt.continuousWithinAt
    let N : Set E := Z ∩ A ⁻¹' Set.range (ContinuousLinearEquiv.toContinuousLinearMap)
    have hNo : IsOpen N := hAc.isOpen_inter_preimage hZ ContinuousLinearEquiv.isOpen
    refine ⟨N, mem_nhdsWithin_of_mem_nhds (hNo.mem_nhds ⟨hz₀, e₀, he₀⟩), ?_⟩
    let ψ : E × K₀ → P := fun q =>
      (q.2 : P) - C.subtypeL ((A q.1).inverse (π (Φ₀ q.1 + L q.1 (q.2 : P))))
    have hsub : {w : P | ∃ z ∈ N ∩ Z, Φ₀ z + L z w = 0} ⊆ ψ '' (N ×ˢ Set.univ) := by
      rintro w ⟨z, ⟨hzN, -⟩, hw⟩
      have hwt : w ∈ K₀ ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨k, hk, c, hc, hkc⟩ := Submodule.mem_sup.1 hwt
      refine ⟨(z, ⟨k, hk⟩), ⟨hzN, Set.mem_univ _⟩, ?_⟩
      obtain ⟨e, he⟩ := hzN.2
      have hAz : A z = (e : C →L[ℝ] S) := he.symm
      have hπ : π (Φ₀ z + L z k) = -(A z ⟨c, hc⟩) := by
        have h0 : Φ₀ z + L z k = -(L z c) := by
          rw [← hkc, map_add] at hw
          rw [eq_neg_iff_add_eq_zero, add_assoc]; exact hw
        rw [h0, map_neg]; rfl
      simp only [ψ]
      rw [hπ, hAz, ContinuousLinearMap.inverse_equiv]
      simp only [map_neg, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        sub_neg_eq_add]
      exact hkc
    have hlip : ∀ q ∈ N ×ˢ (Set.univ : Set K₀), ∃ K, ∃ t ∈ 𝓝[N ×ˢ Set.univ] q,
        LipschitzOnWith K ψ t := by
      rintro ⟨z, u⟩ ⟨hzN, -⟩
      obtain ⟨e, he⟩ := hzN.2
      have hz : z ∈ Z := hzN.1
      have hinv : ContDiffAt ℝ 1 (fun z => (A z).inverse) z := by
        have h := contDiffAt_map_inverse (n := 1) e
        have he' : (e : C →L[ℝ] S) = A z := he
        rw [he'] at h
        exact h.comp z (hA1 z hz)
      have hψ : ContDiffAt ℝ 1 ψ (z, u) := by
        have hsnd : ContDiffAt ℝ 1 (fun q : E × K₀ => (q.2 : P)) (z, u) :=
          (K₀.subtypeL.contDiff.comp contDiff_snd).contDiffAt
        have hΦ : ContDiffAt ℝ 1 (fun q : E × K₀ => Φ₀ q.1) (z, u) :=
          (hΦ₀.contDiffAt (hZ.mem_nhds hz)).comp (z, u) contDiffAt_fst
        have hLq : ContDiffAt ℝ 1 (fun q : E × K₀ => L q.1) (z, u) :=
          (hL.contDiffAt (hZ.mem_nhds hz)).comp (z, u) contDiffAt_fst
        have hIq : ContDiffAt ℝ 1 (fun q : E × K₀ => (A q.1).inverse) (z, u) :=
          hinv.comp (z, u) contDiffAt_fst
        exact hsnd.sub (contDiffAt_const.clm_apply
          (hIq.clm_apply (contDiffAt_const.clm_apply (hΦ.add (hLq.clm_apply hsnd)))))
      obtain ⟨K, t, ht, hK⟩ := hψ.exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
    calc dimH {w : P | ∃ z ∈ N ∩ Z, Φ₀ z + L z w = 0}
        ≤ dimH (ψ '' (N ×ˢ Set.univ)) := dimH_mono hsub
      _ ≤ dimH (N ×ˢ (Set.univ : Set K₀)) := dimH_image_le_of_locally_lipschitzOn hlip
      _ ≤ dimH (Set.univ : Set (E × K₀)) := dimH_mono (Set.subset_univ _)
      _ = ((Module.finrank ℝ (E × K₀) : ℕ) : ENNReal) := Real.dimH_univ_eq_finrank _
      _ = ((Module.finrank ℝ E + Module.finrank ℝ P - Module.finrank ℝ S : ℕ) : ENNReal) := by
        rw [Module.finrank_prod]
        congr 1
        omega
  choose! Nf hNf hdim using key
  obtain ⟨t, htZ, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hNf
  calc dimH {w : P | ∃ z ∈ Z, Φ₀ z + L z w = 0}
      ≤ dimH (⋃ x ∈ t, {w : P | ∃ z ∈ Nf x ∩ Z, Φ₀ z + L z w = 0}) := by
        apply dimH_mono
        rintro w ⟨z, hz, hw⟩
        obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov hz)
        exact Set.mem_iUnion₂.2 ⟨x, hx, z, ⟨hzx, hz⟩, hw⟩
    _ = ⨆ x ∈ t, dimH {w : P | ∃ z ∈ Nf x ∩ Z, Φ₀ z + L z w = 0} := dimH_bUnion htc _
    _ ≤ _ := iSup₂_le fun x hx => hdim x (htZ hx)

theorem dimH_whitney_bad_params_lt (h6 : 6 ≤ n) (i₀ : Fin n) {Y A : Set (Fin 2 → ℝ)}
    (hY : IsOpen Y) (hA : IsOpen A) (hAY : A ⊆ Y) {G₀ : (Fin 2 → ℝ) → (Fin n → ℝ)}
    (hG₀ : ContDiffOn ℝ ∞ G₀ Y) {β : (Fin 2 → ℝ) → ℝ} (hβ : ContDiff ℝ ∞ β) (hβA : EqOn β 1 A)
    {d : ℕ} (hd : d + 3 < n) {ι : Type} [Countable ι] {U : ι → Set (Fin d → ℝ)}
    {g : ι → (Fin d → ℝ) → (Fin n → ℝ)} (hU : ∀ i, IsOpen (U i))
    (hg : ∀ i, ContDiffOn ℝ 1 (g i) (U i)) :
    dimH ({w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) | ∃ y ∈ A, ¬ Function.Injective
        (fderiv ℝ (fun y' => G₀ y' + β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)) y)} ∪
      {w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) | ∃ y ∈ A, ∃ y' ∈ Y, y' ≠ y ∧
        G₀ y + β y • levelProj i₀ (w.1 + ∑ k, y k • w.2 k) =
          G₀ y' + β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)} ∪
      {w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) | ∃ y ∈ A, ∃ i, ∃ u ∈ U i,
        G₀ y + β y • levelProj i₀ (w.1 + ∑ k, y k • w.2 k) = g i u}) <
      Module.finrank ℝ ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hG1 : ContDiffOn ℝ 1 G₀ Y := hG₀.of_le (by exact_mod_cast le_top)
  have hβ1 : ContDiff ℝ 1 β := hβ.of_le (by exact_mod_cast le_top)
  let ℓL : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.id ℝ (Fin n → ℝ) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀).smulRight
      (Pi.single i₀ (1 : ℝ) : Fin n → ℝ)
  have hℓ : ∀ x, levelProj i₀ x = ℓL x := fun x => by
    simp [ℓL, levelProj]
  let S : Submodule ℝ (Fin n → ℝ) := LinearMap.range (ℓL : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have hS : n - 1 ≤ Module.finrank ℝ S := by
    have h := LinearMap.finrank_range_add_finrank_ker (ℓL : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    have hker : LinearMap.ker (ℓL : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ≤
        ℝ ∙ (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) := by
      intro x hx
      rw [LinearMap.mem_ker] at hx
      rw [Submodule.mem_span_singleton]
      refine ⟨x i₀, ?_⟩
      have hx' : levelProj i₀ x = 0 := by rw [hℓ]; exact hx
      simp only [levelProj, sub_eq_zero] at hx'
      exact hx'.symm
    have h1 : Module.finrank ℝ (LinearMap.ker (ℓL : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) ≤ 1 :=
      (Submodule.finrank_mono hker).trans (finrank_span_singleton (by simp)).le
    rw [Module.finrank_fin_fun] at h
    change Module.finrank ℝ S + _ = n at h
    omega
  let Mc : ℝ → (Fin 2 → ℝ) → ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
    fun c c' => c • ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin 2 → Fin n → ℝ) +
      ∑ k, c' k • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin n → ℝ) k).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin 2 → Fin n → ℝ))
  have hMc : ∀ c c' w, Mc c c' w = c • w.1 + ∑ k, c' k • w.2 k := by
    intro c c' w
    simp [Mc]
  have hrange : ∀ (c : ℝ) (c' : Fin 2 → ℝ), (c ≠ 0 ∨ c' ≠ 0) →
      LinearMap.range ((ℓL.comp (Mc c c') :
        ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) →L[ℝ] (Fin n → ℝ)) :
        ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) = S := by
    intro c c' hc
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      exact ⟨Mc c c' w, rfl⟩
    · rintro _ ⟨x, rfl⟩
      rcases hc with hc | hc
      · refine ⟨(c⁻¹ • x, 0), ?_⟩
        simp [hMc, smul_smul, hc]
      · obtain ⟨k, hk⟩ : ∃ k, c' k ≠ 0 := by
          by_contra h
          push Not at h
          exact hc (funext h)
        refine ⟨(0, Pi.single k ((c' k)⁻¹ • x)), ?_⟩
        simp [hMc, Pi.single_apply, smul_smul, hk]
  have hLsmooth : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E → ℝ)
      (c' : E → Fin 2 → ℝ), ContDiff ℝ 1 c → ContDiff ℝ 1 c' →
      ContDiff ℝ 1 (fun z => ℓL.comp (Mc (c z) (c' z))) := by
    intro E _ _ c c' hc hc'
    refine contDiff_const.clm_comp ?_
    exact (hc.smul contDiff_const).add
      (ContDiff.sum fun k _ => ((contDiff_pi.1 hc') k).smul contDiff_const)
  have hP : Module.finrank ℝ ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) = 3 * n := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype]
    simp
    ring
  have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {Z : Set E}, IsOpen Z → ∀ {Φ₀ : E → (Fin n → ℝ)}, ContDiffOn ℝ 1 Φ₀ Z →
      ∀ {c : E → ℝ} {c' : E → Fin 2 → ℝ}, ContDiff ℝ 1 c → ContDiff ℝ 1 c' →
      (∀ z ∈ Z, c z ≠ 0 ∨ c' z ≠ 0) →
      dimH {w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) | ∃ z ∈ Z,
        Φ₀ z + ℓL (Mc (c z) (c' z) w) = 0} ≤
        ((Module.finrank ℝ E + 2 * n + 1 : ℕ) : ENNReal) := by
    intro E _ _ _ Z hZ Φ₀ hΦ₀ c c' hc hc' hcc
    have h := dimH_affine_zeros_le (S := S) hZ hΦ₀ (hLsmooth c c' hc hc').contDiffOn
      (fun z hz => hrange _ _ (hcc z hz))
    refine h.trans ?_
    rw [hP]
    exact_mod_cast (by omega)
  have hE4 : Module.finrank ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) = 4 := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
  have hEd : Module.finrank ℝ ((Fin 2 → ℝ) × (Fin d → ℝ)) = 2 + d := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  rw [hP, dimH_union, dimH_union, max_lt_iff, max_lt_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hD : ContDiffOn ℝ 1 (fderiv ℝ G₀) Y := hG₀.fderiv_of_isOpen hY (WithTop.coe_le_coe.2 le_top)
    have hΦ : ContDiffOn ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => fderiv ℝ G₀ z.1 z.2)
        (A ×ˢ {u | u ≠ 0}) :=
      (hD.comp contDiffOn_fst (fun z hz => hAY hz.1)).clm_apply contDiffOn_snd
    refine lt_of_le_of_lt (dimH_mono ?_) ((key (hA.prod isOpen_ne) hΦ (contDiff_const (c := (0 : ℝ))) contDiff_snd
      (fun z hz => Or.inr hz.2)).trans_lt ?_)
    · rintro w ⟨y, hy, hni⟩
      have hy' : y ∈ Y := hAY hy
      have hGd : DifferentiableAt ℝ G₀ y :=
        (hG1.differentiableOn one_ne_zero).differentiableAt (hY.mem_nhds hy')
      let T : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ) :=
        ∑ k, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k).smulRight (ℓL (w.2 k))
      have hT : ∀ u, T u = ∑ k, u k • ℓL (w.2 k) := by
        intro u
        simp [T]
      have hev : (fun y' => G₀ y' + β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)) =ᶠ[𝓝 y]
          (fun y' => G₀ y' + (ℓL w.1 + T y')) := by
        filter_upwards [hA.mem_nhds hy] with y' hy''
        rw [hβA hy'', Pi.one_apply, one_smul, hℓ, map_add, map_sum, hT]
        simp [map_smul]
      have hfd : fderiv ℝ (fun y' => G₀ y' + β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)) y =
          fderiv ℝ G₀ y + T := by
        rw [hev.fderiv_eq]
        exact (hGd.hasFDerivAt.add (T.hasFDerivAt.const_add _)).fderiv
      rw [hfd, injective_iff_map_eq_zero] at hni
      push Not at hni
      obtain ⟨u, hu, hu0⟩ := hni
      refine ⟨(y, u), ⟨hy, hu0⟩, ?_⟩
      rw [hMc]
      simp only [map_sum, map_smul, zero_smul, zero_add]
      rw [add_apply, hT] at hu
      simpa using hu
    · rw [hE4]
      exact_mod_cast (by omega)
  · have hZ : IsOpen {z : (Fin 2 → ℝ) × (Fin 2 → ℝ) | z.1 ∈ A ∧ z.2 ∈ Y ∧ z.2 ≠ z.1} :=
      (hA.preimage continuous_fst).inter
        ((hY.preimage continuous_snd).inter (isOpen_ne_fun continuous_snd continuous_fst))
    have hΦ : ContDiffOn ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => G₀ z.1 - G₀ z.2)
        {z : (Fin 2 → ℝ) × (Fin 2 → ℝ) | z.1 ∈ A ∧ z.2 ∈ Y ∧ z.2 ≠ z.1} :=
      (hG1.comp contDiffOn_fst (fun z hz => hAY hz.1)).sub
        (hG1.comp contDiffOn_snd (fun z hz => hz.2.1))
    have hc : ContDiff ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => β z.1 - β z.2) :=
      (hβ1.comp contDiff_fst).sub (hβ1.comp contDiff_snd)
    have hc' : ContDiff ℝ 1
        (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => β z.1 • z.1 - β z.2 • z.2) :=
      ((hβ1.comp contDiff_fst).smul contDiff_fst).sub ((hβ1.comp contDiff_snd).smul contDiff_snd)
    have hcc : ∀ z ∈ {z : (Fin 2 → ℝ) × (Fin 2 → ℝ) | z.1 ∈ A ∧ z.2 ∈ Y ∧ z.2 ≠ z.1},
        β z.1 - β z.2 ≠ 0 ∨ β z.1 • z.1 - β z.2 • z.2 ≠ 0 := by
      rintro z ⟨h1, h2, h3⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨ha, hb⟩ := hcon
      have hb1 : β z.1 = 1 := hβA h1
      have hb2 : β z.2 = 1 := by linarith [sub_eq_zero.1 ha]
      rw [hb1, hb2, one_smul, one_smul, sub_eq_zero] at hb
      exact h3 hb.symm
    refine lt_of_le_of_lt (dimH_mono ?_) ((key hZ hΦ hc hc' hcc).trans_lt ?_)
    · rintro w ⟨y, hy, y', hy', hne, heq⟩
      refine ⟨(y, y'), ⟨hy, hy', hne⟩, ?_⟩
      rw [hMc]
      rw [hℓ, hℓ] at heq
      simp only [map_add, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two] at heq ⊢
      linear_combination (norm := module) heq
    · rw [hE4]
      exact_mod_cast (by omega)
  · refine lt_of_le_of_lt (dimH_mono (t := ⋃ i, {w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) |
      ∃ z ∈ A ×ˢ U i, (G₀ z.1 - g i z.2) + ℓL (Mc (β z.1) (β z.1 • z.1) w) = 0}) ?_) ?_
    · rintro w ⟨y, hy, i, u, hu, heq⟩
      refine Set.mem_iUnion.2 ⟨i, (y, u), ⟨hy, hu⟩, ?_⟩
      rw [hMc]
      rw [hℓ] at heq
      simp only [map_add, map_smul, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two] at heq ⊢
      linear_combination (norm := module) heq
    · rw [dimH_iUnion]
      refine lt_of_le_of_lt (iSup_le fun i => key (hA.prod (hU i))
        ((hG1.comp contDiffOn_fst (fun z hz => hAY hz.1)).sub
          ((hg i).comp contDiffOn_snd (fun z hz => hz.2)))
        (hβ1.comp contDiff_fst) ((hβ1.comp contDiff_fst).smul contDiff_fst)
        (fun z hz => Or.inl (by rw [hβA hz.1]; exact one_ne_zero))) ?_
      rw [hEd]
      exact_mod_cast (by omega)

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ}

omit [T2Space M] [I.Boundaryless] in
theorem eventually_locallyInjective_of_immersion {m : ℕ} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {W : Set (Fin m → ℝ)} (hW : IsOpen W)
    {Hf : (Fin m → ℝ) → P → M}
    (hH : ContMDiffOn 𝓘(ℝ, (Fin m → ℝ) × P) I ∞ (fun q : (Fin m → ℝ) × P => Hf q.1 q.2)
      (W ×ˢ univ))
    {y₀ : Fin m → ℝ} (hy₀ : y₀ ∈ W)
    (himm : Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I (fun y => Hf y 0) y₀)) :
    ∃ δ > 0, ∀ᶠ w in 𝓝 (0 : P), ∀ y ∈ Metric.ball y₀ δ,
      Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I (fun y' => Hf y' w) y) ∧
      ∀ y' ∈ Metric.ball y₀ δ, Hf y w = Hf y' w → y = y' := by
  classical
  set x₀ : M := Hf y₀ 0 with hx₀
  set Hf' : (Fin m → ℝ) × P → M := fun q => Hf q.1 q.2 with hHf'
  let F : (Fin m → ℝ) × P → (Fin n → ℝ) := fun q => extChartAt I x₀ (Hf q.1 q.2)
  let S : Set ((Fin m → ℝ) × P) := (W ×ˢ univ) ∩ Hf' ⁻¹' (chartAt H x₀).source
  have hWo : IsOpen (W ×ˢ (univ : Set P)) := hW.prod isOpen_univ
  have hSo : IsOpen S := hH.continuousOn.isOpen_inter_preimage hWo (chartAt H x₀).open_source
  have hFS : ContDiffOn ℝ ∞ F S := by
    have h1 : ContMDiffOn 𝓘(ℝ, (Fin m → ℝ) × P) 𝓘(ℝ, Fin n → ℝ) ∞ F S :=
      (contMDiffOn_extChartAt (I := I) (x := x₀)).comp (hH.mono inter_subset_left)
        (fun q hq => hq.2)
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hq₀ : ((y₀, (0 : P)) : (Fin m → ℝ) × P) ∈ S :=
    ⟨⟨hy₀, mem_univ _⟩, mem_chart_source H x₀⟩
  let D : (Fin m → ℝ) × P → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) := fun q =>
    (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ (Fin m → ℝ) P)
  have hDc : ContinuousAt D (y₀, 0) :=
    ((hFS.continuousOn_fderiv_of_isOpen hSo (by simp)).continuousAt
      (hSo.mem_nhds hq₀)).clm_comp continuousAt_const
  have hDer : ∀ y w, ((y, w) : (Fin m → ℝ) × P) ∈ S →
      HasFDerivAt (fun y' => F (y', w)) (D (y, w)) y := by
    intro y w hS
    have hd : DifferentiableAt ℝ F (y, w) :=
      ((hFS.differentiableOn (by simp)) _ hS).differentiableAt (hSo.mem_nhds hS)
    exact HasFDerivAt.comp (g := F) y hd.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) y w)
  have hmf : ∀ y w, ((y, w) : (Fin m → ℝ) × P) ∈ S →
      D (y, w) = (mfderiv I 𝓘(ℝ, Fin n → ℝ) (extChartAt I x₀) (Hf y w)).comp
        (mfderiv 𝓘(ℝ, Fin m → ℝ) I (fun y' => Hf y' w) y) := by
    intro y w hS
    have hat : ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × P) I ∞ Hf' (y, w) :=
      hH.contMDiffAt (hWo.mem_nhds hS.1)
    have hpair : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, (Fin m → ℝ) × P) ∞
        (fun y' : Fin m → ℝ => ((y', w) : (Fin m → ℝ) × P)) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    have hg : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) I (fun y' => Hf y' w) y :=
      ((ContMDiffAt.comp y hat hpair.contMDiffAt).mdifferentiableAt (by simp))
    have hφ : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) (extChartAt I x₀) (Hf y w) :=
      mdifferentiableAt_extChartAt hS.2
    rw [← (hDer y w hS).fderiv]
    have hc := mfderiv_comp y hφ hg
    rw [mfderiv_eq_fderiv] at hc
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hc v
  set L := D (y₀, 0) with hL
  have hLinj : Function.Injective L := by
    rw [hL, hmf y₀ 0 hq₀]
    have hinv := isInvertible_mfderiv_extChartAt (I := I) (x := x₀) (y := x₀)
      (mem_extChartAt_source (I := I) x₀)
    obtain ⟨e, he⟩ := hinv
    have hAinj : Function.Injective
        (mfderiv I 𝓘(ℝ, Fin n → ℝ) (extChartAt I x₀) (Hf y₀ 0)) := by
      rw [← he]; exact e.injective
    intro a b hab
    exact himm (hAinj hab)
  obtain ⟨K, hK0, hanti⟩ := (LinearMap.injective_iff_antilipschitz (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))).mp hLinj
  have hKpos : (0 : ℝ) < K := hK0
  have hK : ∀ v, ‖v‖ ≤ K * ‖L v‖ := by
    intro v
    have := hanti.le_mul_dist v 0
    simpa [dist_zero_right] using this
  set ε : ℝ := 1 / (2 * K) with hε
  have hεpos : 0 < ε := by positivity
  have hzero : ∀ v : Fin m → ℝ, ‖L v‖ ≤ ε * ‖v‖ → v = 0 := by
    intro v hv
    have h1 := hK v
    have h2 : (K : ℝ) * ‖L v‖ ≤ K * (ε * ‖v‖) := mul_le_mul_of_nonneg_left hv hKpos.le
    have h3 : (K : ℝ) * (ε * ‖v‖) = ‖v‖ / 2 := by
      rw [hε]; field_simp
    have h4 : ‖v‖ ≤ 0 := by linarith [norm_nonneg v]
    exact norm_le_zero_iff.mp h4
  have hev : ∀ᶠ q in 𝓝 ((y₀, (0 : P)) : (Fin m → ℝ) × P), q ∈ S ∧ ‖D q - L‖ < ε := by
    filter_upwards [hSo.mem_nhds hq₀, hDc (Metric.ball_mem_nhds L hεpos)] with q hq hq'
    exact ⟨hq, by simpa [dist_eq_norm] using hq'⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : P) hρ] with w hw
  have hmem : ∀ y ∈ Metric.ball y₀ ρ, ((y, w) : (Fin m → ℝ) × P) ∈ Metric.ball (y₀, (0 : P)) ρ := by
    intro y hy
    rw [← ball_prod_same]
    exact ⟨hy, hw⟩
  intro y hy
  obtain ⟨hyS, hyD⟩ := hball _ (hmem y hy)
  refine ⟨?_, ?_⟩
  · have hDinj : Function.Injective (D (y, w)) := by
      intro a b hab
      have hv : D (y, w) (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have : a - b = 0 := by
        apply hzero
        have : L (a - b) = (L - D (y, w)) (a - b) := by
          simp [hv]
        rw [this]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_right hyD.le (norm_nonneg _)
      exact sub_eq_zero.mp this
    have hc := hmf y w hyS
    intro a b hab
    apply hDinj
    exact (DFunLike.congr_fun hc a).trans ((congrArg
      (mfderiv I 𝓘(ℝ, Fin n → ℝ) (extChartAt I x₀) (Hf y w)) hab).trans
        (DFunLike.congr_fun hc b).symm)
  · intro y' hy' heq
    have hmv : ‖(F (y', w) - L y') - (F (y, w) - L y)‖ ≤ ε * ‖y' - y‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun z => F (z, w) - L z) (f' := fun z => D (z, w) - L) ?_ ?_
        (convex_ball y₀ ρ) hy hy'
      · intro z hz
        exact ((hDer z w (hball _ (hmem z hz)).1).sub L.hasFDerivAt).hasFDerivWithinAt
      · intro z hz
        exact (hball _ (hmem z hz)).2.le
    have hFeq : F (y, w) = F (y', w) := by
      simp only [F]; rw [heq]
    have : y' - y = 0 := by
      apply hzero
      rw [map_sub]
      rw [hFeq] at hmv
      have : F (y', w) - L y' - (F (y', w) - L y) = -(L y' - L y) := by abel
      rw [this, norm_neg] at hmv
      exact hmv
    exact (sub_eq_zero.mp this).symm

omit [I.Boundaryless] in
theorem eventually_isInjImmersionOn {m : ℕ} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {W : Set (Fin m → ℝ)} (hW : IsOpen W)
    {Hf : (Fin m → ℝ) → P → M}
    (hH : ContMDiffOn 𝓘(ℝ, (Fin m → ℝ) × P) I ∞ (fun q : (Fin m → ℝ) × P => Hf q.1 q.2)
      (W ×ˢ univ))
    {Q : Set (Fin m → ℝ)} (hQ : IsCompact Q) (hQW : Q ⊆ W)
    (hemb : isInjImmersionOn I (fun y => Hf y 0) Q) :
    ∀ᶠ w in 𝓝 (0 : P), isInjImmersionOn I (fun y => Hf y w) Q := by
  have hg : ∀ y ∈ W, ContinuousAt (fun q : (Fin m → ℝ) × P => Hf q.1 q.2) (y, 0) := by
    intro y hy
    exact hH.continuousOn.continuousAt (prod_mem_nhds (hW.mem_nhds hy) univ_mem)
  have key : ∀ x ∈ Q ×ˢ Q, ∀ᶠ z in 𝓝 ((0 : P), x),
      Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I (fun y => Hf y z.1) z.2.1) ∧
        (Hf z.2.1 z.1 = Hf z.2.2 z.1 → z.2.1 = z.2.2) := by
    rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    obtain ⟨δ, hδ, hev⟩ :=
      eventually_locallyInjective_of_immersion hW hH (hQW hy₁) (hemb.1 y₁ hy₁)
    have hball : ∀ᶠ x : (Fin m → ℝ) × (Fin m → ℝ) in 𝓝 (y₁, y₂),
        x.1 ∈ Metric.ball y₁ δ := by
      have : Metric.ball y₁ δ ∈ 𝓝 y₁ := Metric.ball_mem_nhds y₁ hδ
      exact (continuous_fst.continuousAt (x := (y₁, y₂))).preimage_mem_nhds this
    have h1 := hev.prod_mk hball
    rw [← nhds_prod_eq] at h1
    by_cases hyy : y₁ = y₂
    · subst hyy
      have hball2 : ∀ᶠ x : (Fin m → ℝ) × (Fin m → ℝ) in 𝓝 (y₁, y₁),
          x.2 ∈ Metric.ball y₁ δ := by
        have : Metric.ball y₁ δ ∈ 𝓝 y₁ := Metric.ball_mem_nhds y₁ hδ
        exact (continuous_snd.continuousAt (x := (y₁, y₁))).preimage_mem_nhds this
      have h2 := (Filter.Eventually.of_forall (fun _ => trivial) : ∀ᶠ _w in 𝓝 (0 : P), True).prod_mk hball2
      rw [← nhds_prod_eq] at h2
      filter_upwards [h1, h2] with z hz1 hz2
      exact ⟨(hz1.1 z.2.1 hz1.2).1, fun heq => (hz1.1 z.2.1 hz1.2).2 z.2.2 hz2.2 heq⟩
    · have hc : ContinuousAt (fun z : P × ((Fin m → ℝ) × (Fin m → ℝ)) =>
          (Hf z.2.1 z.1, Hf z.2.2 z.1)) ((0 : P), (y₁, y₂)) := by
        refine ContinuousAt.prodMk ?_ ?_
        · exact (hg y₁ (hQW hy₁)).comp (x := ((0 : P), (y₁, y₂)))
            (f := fun z : P × ((Fin m → ℝ) × (Fin m → ℝ)) => (z.2.1, z.1)) (by fun_prop)
        · exact (hg y₂ (hQW hy₂)).comp (x := ((0 : P), (y₁, y₂)))
            (f := fun z : P × ((Fin m → ℝ) × (Fin m → ℝ)) => (z.2.2, z.1)) (by fun_prop)
      have hoff : (Hf y₁ 0, Hf y₂ 0) ∈ (Set.diagonal M)ᶜ := by
        intro h
        exact hyy (hemb.2 hy₁ hy₂ h)
      have h2 := hc.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hoff)
      filter_upwards [h1, h2] with z hz1 hz2
      refine ⟨(hz1.1 z.2.1 hz1.2).1, fun heq => ?_⟩
      exact absurd heq hz2
  have hall := (hQ.prod hQ).eventually_forall_of_forall_eventually
    (P := fun (w : P) (x : (Fin m → ℝ) × (Fin m → ℝ)) =>
      Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I (fun y => Hf y w) x.1) ∧
        (Hf x.1 w = Hf x.2 w → x.1 = x.2)) key
  filter_upwards [hall] with w hw
  refine ⟨fun y hy => (hw (y, y) ⟨hy, hy⟩).1, ?_⟩
  intro y hy y' hy' heq
  exact (hw (y, y') ⟨hy, hy'⟩).2 heq

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
theorem exists_whitney_perturbation_family (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {W : Set (Fin 2 → ℝ)} (hW : IsOpen W) {h : (Fin 2 → ℝ) → M}
    (hsm : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h W) (hlev : ∀ y ∈ W, f (h y) = c)
    (ψ : OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin n)
    (hψ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ ψ.source)
    (hψs : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm ψ.target)
    (hψf : ∀ y ∈ ψ.source, f (ψ y) = c + y i₀)
    {C N : Set (Fin 2 → ℝ)} (hC : IsCompact C) (hN : IsOpen N) (hCN : C ⊆ N)
    (hNc : IsCompact (closure N)) (hNW : closure N ⊆ W)
    (hNψ : ∀ y ∈ closure N, h y ∈ ψ.target)
    {𝒪 : Set ((Fin 2 → ℝ) × M)} (h𝒪 : IsOpen 𝒪) (hgraph : ∀ y ∈ W, (y, h y) ∈ 𝒪) :
    ∃ (Hf : (Fin 2 → ℝ) → (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) → M) (β : (Fin 2 → ℝ) → ℝ)
      (A : Set (Fin 2 → ℝ)) (r : ℝ), 0 < r ∧
      ContMDiffOn 𝓘(ℝ, (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ))) I ∞
        (fun q : (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) => Hf q.1 q.2) (W ×ˢ univ) ∧
      (∀ y, Hf y 0 = h y) ∧ (∀ y ∈ W, ∀ w, f (Hf y w) = c) ∧
      (∀ y w, y ∉ N → Hf y w = h y) ∧
      (∀ w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ), ‖w‖ < r → ∀ y ∈ W, (y, Hf y w) ∈ 𝒪) ∧
      (∀ w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ), ‖w‖ < r → ∀ y, h y ∈ ψ.target →
        Hf y w ∈ ψ.target ∧
        ψ.symm (Hf y w) = ψ.symm (h y) + β y • levelProj i₀ (w.1 + ∑ k, y k • w.2 k)) ∧
      ContDiff ℝ ∞ β ∧ IsOpen A ∧ C ⊆ A ∧ A ⊆ N ∧ EqOn β 1 A ∧ (∀ y, y ∉ N → β y = 0) := by
  classical
  have _hf := hf
  obtain ⟨B, hBo, hCB, hBN⟩ := normal_exists_closure_subset hC.isClosed hN hCN
  obtain ⟨A, hAo, hCA, hAB⟩ := normal_exists_closure_subset hC.isClosed hBo hCB
  obtain ⟨β, hβ, -, hβ0, hβ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
    hBo.isClosed_compl (isClosed_closure (s := A))
    (Set.disjoint_left.mpr (fun x hx1 hx2 => hx1 (hAB hx2)))
  have hβO : ∀ y, y ∉ closure B → β y = 0 := fun y hy =>
    (hβ0 y).1 (fun hyB => hy (subset_closure hyB))
  have hβN : ∀ y, y ∉ N → β y = 0 := fun y hy => hβO y (fun hyB => hy (hBN hyB))
  have hβA : EqOn β 1 A := fun y hy => (hβ1 y).1 (subset_closure hy)
  have hAN : A ⊆ N := subset_closure.trans (hAB.trans (subset_closure.trans hBN))
  let Φ : (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) → (Fin n → ℝ) :=
    fun p => ψ.symm (h p.1) + β p.1 • levelProj i₀ (p.2.1 + ∑ k, p.1 k • p.2.2 k)
  have hlp0 : ∀ x : Fin n → ℝ, levelProj i₀ x i₀ = 0 := by
    intro x
    simp [levelProj]
  have hΦ0 : ∀ y, Φ (y, 0) = ψ.symm (h y) := by
    intro y
    simp [Φ, levelProj]
  have hlp : ContDiff ℝ ∞ (levelProj i₀ : (Fin n → ℝ) → Fin n → ℝ) := by
    unfold levelProj
    exact contDiff_id.sub ((contDiff_apply ℝ ℝ i₀).smul contDiff_const)
  have hL : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) =>
      levelProj i₀ (p.2.1 + ∑ k, p.1 k • p.2.2 k)) := by
    refine hlp.comp ?_
    refine (contDiff_fst.comp contDiff_snd).add ?_
    refine ContDiff.sum (fun k _ => ?_)
    exact ((contDiff_apply ℝ ℝ k).comp contDiff_fst).smul
      ((contDiff_apply ℝ (Fin n → ℝ) k).comp (contDiff_snd.comp contDiff_snd))
  set W' : Set (Fin 2 → ℝ) := W ∩ h ⁻¹' ψ.target with hW'_def
  have hW' : IsOpen W' := hsm.continuousOn.isOpen_inter_preimage hW ψ.open_target
  have hgd : ContDiffOn ℝ ∞ (fun y => ψ.symm (h y)) W' := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hψs.comp (hsm.mono inter_subset_left) (fun y hy => hy.2)
  have hΦ : ContDiffOn ℝ ∞ Φ (W' ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞
        (fun p : (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) => ψ.symm (h p.1))
        (W' ×ˢ univ) := hgd.comp contDiff_fst.contDiffOn (fun p hp => hp.1)
    exact h1.add ((hβ.comp contDiff_fst).smul hL).contDiffOn
  let F : (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) → (Fin 2 → ℝ) × M :=
    fun p => (p.1, ψ (Φ p))
  have hS1 : IsOpen ((W' ×ˢ univ) ∩ Φ ⁻¹' ψ.source) :=
    hΦ.continuousOn.isOpen_inter_preimage (hW'.prod isOpen_univ) ψ.open_source
  have hFc : ContinuousOn F ((W' ×ˢ univ) ∩ Φ ⁻¹' ψ.source) :=
    continuous_fst.continuousOn.prodMk
      (hψ.continuousOn.comp (hΦ.continuousOn.mono inter_subset_left) (fun p hp => hp.2))
  have hS : IsOpen (((W' ×ˢ univ) ∩ Φ ⁻¹' ψ.source) ∩ F ⁻¹' 𝒪) :=
    hFc.isOpen_inter_preimage hS1 h𝒪
  obtain ⟨u, v, -, hv, hNu, h0v, huv⟩ := generalized_tube_lemma hNc
    (isCompact_singleton (x := (0 : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ)))) hS (by
      rintro ⟨y, w⟩ ⟨hy, hw⟩
      rw [mem_singleton_iff] at hw
      subst hw
      have hyt := hNψ y hy
      refine ⟨⟨⟨⟨hNW hy, hyt⟩, trivial⟩, ?_⟩, ?_⟩
      · change Φ (y, 0) ∈ ψ.source
        rw [hΦ0]
        exact ψ.map_target hyt
      · change (y, ψ (Φ (y, 0))) ∈ 𝒪
        rw [hΦ0, ψ.right_inv hyt]
        exact hgraph y (hNW hy))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hv 0 (h0v rfl)
  let lam : ContDiffBump (0 : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) :=
    ⟨ε / 2, ε, by positivity, by linarith⟩
  let σ : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) → (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) :=
    fun w => lam w • w
  have hσc : ContDiff ℝ ∞ σ := (lam.contDiff (n := ⊤)).smul contDiff_id
  have hσ0 : σ 0 = 0 := smul_zero _
  have hσv : ∀ w, σ w ∈ v := by
    intro w
    by_cases hw : ‖w‖ < ε
    · apply hball
      rw [mem_ball_zero_iff]
      change ‖lam w • w‖ < ε
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg lam.nonneg]
      calc lam w * ‖w‖ ≤ 1 * ‖w‖ :=
            mul_le_mul_of_nonneg_right lam.le_one (norm_nonneg _)
        _ < ε := by rw [one_mul]; exact hw
    · have hl : lam w = 0 := by
        rw [← Function.notMem_support, lam.support_eq]
        intro hm
        exact hw (mem_ball_zero_iff.mp hm)
      change lam w • w ∈ v
      rw [hl, zero_smul]
      exact h0v rfl
  have hσr : ∀ w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ), ‖w‖ < ε / 2 → σ w = w := by
    intro w hw
    change lam w • w = w
    rw [lam.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hw.le), one_smul]
  have hSmem : ∀ y ∈ closure N, ∀ w, Φ (y, σ w) ∈ ψ.source ∧ (y, ψ (Φ (y, σ w))) ∈ 𝒪 :=
    fun y hy w => by
      have hm := huv (show (y, σ w) ∈ u ×ˢ v from ⟨hNu hy, hσv w⟩)
      exact ⟨hm.1.2, hm.2⟩
  have hsym0 : ∀ y ∈ W, h y ∈ ψ.target → ψ.symm (h y) i₀ = 0 := by
    intro y hy hyt
    have e := hψf _ (ψ.map_target hyt)
    rw [ψ.right_inv hyt, hlev y hy] at e
    linarith
  let Hf : (Fin 2 → ℝ) → (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) → M :=
    fun y w => if y ∈ N then ψ (Φ (y, σ w)) else h y
  refine ⟨Hf, β, A, ε / 2, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, hβ, hAo, hCA, hAN, hβA, hβN⟩
  · rintro ⟨y, w⟩ ⟨hy, -⟩
    apply ContMDiffAt.contMDiffWithinAt
    by_cases hyN : y ∈ N
    · have hs := (hSmem y (subset_closure hyN) w).1
      have hyW' : y ∈ W' := ⟨hNW (subset_closure hyN), hNψ y (subset_closure hyN)⟩
      have hGat : ContDiffAt ℝ ∞
          (fun q : (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) => Φ (q.1, σ q.2))
          (y, w) := by
        have h1 : ContDiffAt ℝ ∞ Φ (y, σ w) :=
          hΦ.contDiffAt ((hW'.prod isOpen_univ).mem_nhds ⟨hyW', trivial⟩)
        exact h1.comp (y, w) (contDiff_fst.prodMk (hσc.comp contDiff_snd)).contDiffAt
      have hψat : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ ψ (Φ (y, σ w)) :=
        hψ.contMDiffAt (ψ.open_source.mem_nhds hs)
      have hcomp := hψat.comp (y, w) (contMDiffAt_iff_contDiffAt.mpr hGat)
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [(hN.prod isOpen_univ).mem_nhds (show (y, w) ∈ N ×ˢ (univ : Set _) from
        ⟨hyN, trivial⟩)] with q hq
      simp only [Hf, hq.1, ↓reduceIte]
      rfl
    · have hyB : y ∉ closure B := fun hyB => hyN (hBN hyB)
      have hhat : ContMDiffAt 𝓘(ℝ, Fin 2 → ℝ) I ∞ h y := hsm.contMDiffAt (hW.mem_nhds hy)
      have hcomp := hhat.comp (y, w)
        (contMDiffAt_iff_contDiffAt.mpr
          (contDiff_fst (E := Fin 2 → ℝ) (F := (Fin n → ℝ) × (Fin 2 → Fin n → ℝ))).contDiffAt)
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_closure.isOpen_compl.prod isOpen_univ).mem_nhds
        (show (y, w) ∈ (closure B)ᶜ ×ˢ (univ : Set _) from ⟨hyB, trivial⟩)] with q hq
      by_cases hqN : q.1 ∈ N
      · simp only [Hf, hqN, ↓reduceIte, Function.comp]
        have hΦq : Φ (q.1, σ q.2) = ψ.symm (h q.1) := by
          simp only [Φ, hβO q.1 hq.1, zero_smul, add_zero]
        rw [hΦq, ψ.right_inv (hNψ q.1 (subset_closure hqN))]
      · simp only [Hf, hqN, ↓reduceIte, Function.comp]
  · intro y
    by_cases hyN : y ∈ N
    · simp only [Hf, hyN, ↓reduceIte]
      rw [hσ0, hΦ0, ψ.right_inv (hNψ y (subset_closure hyN))]
    · simp only [Hf, hyN, ↓reduceIte]
  · intro y hy w
    by_cases hyN : y ∈ N
    · simp only [Hf, hyN, ↓reduceIte]
      have hs := (hSmem y (subset_closure hyN) w).1
      rw [hψf _ hs]
      have hy0 := hsym0 y hy (hNψ y (subset_closure hyN))
      simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlp0, mul_zero, add_zero, hy0]
    · simp only [Hf, hyN, ↓reduceIte]
      exact hlev y hy
  · intro y w hy
    simp only [Hf, hy, ↓reduceIte]
  · intro w _ y hy
    by_cases hyN : y ∈ N
    · simp only [Hf, hyN, ↓reduceIte]
      exact (hSmem y (subset_closure hyN) w).2
    · simp only [Hf, hyN, ↓reduceIte]
      exact hgraph y hy
  · intro w hw y hyt
    by_cases hyN : y ∈ N
    · simp only [Hf, hyN, ↓reduceIte]
      have hs := (hSmem y (subset_closure hyN) w).1
      rw [hσr w hw] at hs ⊢
      exact ⟨ψ.map_source hs, ψ.left_inv hs⟩
    · simp only [Hf, hyN, ↓reduceIte]
      exact ⟨hyt, by rw [hβN y hyN, zero_smul, add_zero]⟩

omit [I.Boundaryless] in
theorem exists_whitney_cell_step (h6 : 6 ≤ n) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {W : Set (Fin 2 → ℝ)} (hW : IsOpen W) {h : (Fin 2 → ℝ) → M}
    (hsm : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h W) (hlev : ∀ y ∈ W, f (h y) = c)
    {Q : Set (Fin 2 → ℝ)} (hQ : IsCompact Q) (hQW : Q ⊆ W) (hemb : isInjImmersionOn I h Q)
    (ψ : OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin n)
    (hψ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ ψ.source)
    (hψs : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm ψ.target)
    (hψf : ∀ y ∈ ψ.source, f (ψ y) = c + y i₀)
    {C N : Set (Fin 2 → ℝ)} (hC : IsCompact C) (hN : IsOpen N) (hCN : C ⊆ N)
    (hNc : IsCompact (closure N)) (hNW : closure N ⊆ W)
    (hNψ : ∀ y ∈ closure N, h y ∈ ψ.target) {T : Set M} {d : ℕ}
    (hT : IndexOnePartner.isThin I d T) (hd : d + 3 < n)
    {𝒪 : Set ((Fin 2 → ℝ) × M)} (h𝒪 : IsOpen 𝒪) (hgraph : ∀ y ∈ W, (y, h y) ∈ 𝒪) :
    ∃ h' : (Fin 2 → ℝ) → M, ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h' W ∧
      (∀ y ∈ W, f (h' y) = c) ∧ (∀ y, y ∉ N → h' y = h y) ∧ (∀ y ∈ W, (y, h' y) ∈ 𝒪) ∧
      isInjImmersionOn I h' (Q ∪ C) ∧ ∀ y ∈ C, h' y ∉ T := by
  classical
  obtain ⟨Hf, β, A, r, hr, hH, hH0, hHlev, hHoff, hH𝒪, hHψ, hβ, hA, hCA, hAN, hβA, -⟩ :=
    exists_whitney_perturbation_family hf hW hsm hlev ψ i₀ hψ hψs hψf hC hN hCN hNc hNW hNψ h𝒪
      hgraph
  have hemb0 : isInjImmersionOn I (fun y => Hf y 0) Q := by
    have hfun : (fun y => Hf y 0) = h := funext hH0
    rw [hfun]
    exact hemb
  obtain ⟨ε, hε, hεsub⟩ :=
    Metric.eventually_nhds_iff_ball.1 (eventually_isInjImmersionOn hW hH hQ hQW hemb0)
  obtain ⟨ι, hι, U, g, hU, hg, hTcov⟩ := hT
  have hY : IsOpen (W ∩ h ⁻¹' ψ.target) :=
    hsm.continuousOn.isOpen_inter_preimage hW ψ.open_target
  have hG₀ : ContDiffOn ℝ ∞ (fun y => ψ.symm (h y)) (W ∩ h ⁻¹' ψ.target) := by
    have h1 : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (ψ.symm ∘ h)
        (W ∩ h ⁻¹' ψ.target) :=
      hψs.comp (hsm.mono inter_subset_left) (fun y hy => hy.2)
    exact contMDiffOn_iff_contDiffOn.1 h1
  have hAY : A ⊆ W ∩ h ⁻¹' ψ.target := fun y hy =>
    ⟨hNW (subset_closure (hAN hy)), hNψ y (subset_closure (hAN hy))⟩
  have hU' : ∀ i, IsOpen (U i ∩ g i ⁻¹' ψ.target) := fun i =>
    (hg i).continuousOn.isOpen_inter_preimage (hU i) ψ.open_target
  have hg' : ∀ i, ContDiffOn ℝ 1 (fun u => ψ.symm (g i u)) (U i ∩ g i ⁻¹' ψ.target) := by
    intro i
    have h1 : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → ℝ) 1 (ψ.symm ∘ g i)
        (U i ∩ g i ⁻¹' ψ.target) :=
      (hψs.of_le (by exact_mod_cast le_top)).comp ((hg i).mono inter_subset_left) (fun u hu => hu.2)
    exact contMDiffOn_iff_contDiffOn.1 h1
  have hdim := dimH_whitney_bad_params_lt h6 i₀ hY hA hAY hG₀ hβ hβA hd hU' hg'
  obtain ⟨w, hwB, hwball⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open
    Metric.isOpen_ball (Metric.nonempty_ball.2 (lt_min hr hε))
  have hwn : ‖w‖ < min r ε := mem_ball_zero_iff.1 hwball
  have hwr : ‖w‖ < r := lt_of_lt_of_le hwn (min_le_left _ _)
  have hwQ : isInjImmersionOn I (fun y => Hf y w) Q :=
    hεsub w (mem_ball_zero_iff.2 (lt_of_lt_of_le hwn (min_le_right _ _)))
  have hwB1 : ∀ y ∈ A, Function.Injective (fderiv ℝ (fun y' => ψ.symm (h y') +
      β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)) y) := by
    intro y hy
    by_contra hni
    exact hwB (Or.inl (Or.inl ⟨y, hy, hni⟩))
  have hwB2 : ∀ y ∈ A, ∀ y' ∈ W ∩ h ⁻¹' ψ.target, y' ≠ y →
      ψ.symm (h y) + β y • levelProj i₀ (w.1 + ∑ k, y k • w.2 k) ≠
        ψ.symm (h y') + β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k) := by
    intro y hy y' hy' hne heq
    exact hwB (Or.inl (Or.inr ⟨y, hy, y', hy', hne, heq⟩))
  have hwB3 : ∀ y ∈ A, ∀ i, ∀ u ∈ U i ∩ g i ⁻¹' ψ.target,
      ψ.symm (h y) + β y • levelProj i₀ (w.1 + ∑ k, y k • w.2 k) ≠ ψ.symm (g i u) := by
    intro y hy i u hu heq
    exact hwB (Or.inr ⟨y, hy, i, u, hu, heq⟩)
  have hchart := fun y (hy : h y ∈ ψ.target) => hHψ w hwr y hy
  have hsmooth : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ (fun y => Hf y w) W := by
    have hpair : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)))
        ∞ (fun y : Fin 2 → ℝ => (y, w)) W :=
      contMDiffOn_iff_contDiffOn.2 ((contDiff_id.prodMk contDiff_const).contDiffOn)
    exact hH.comp hpair (fun y hy => ⟨hy, mem_univ _⟩)
  refine ⟨fun y => Hf y w, hsmooth, fun y hy => hHlev y hy w, fun y hy => hHoff y w hy,
    fun y hy => hH𝒪 w hwr y hy, ⟨?_, ?_⟩, ?_⟩
  · rintro y (hyQ | hyC)
    · exact hwQ.1 y hyQ
    · have hyA := hCA hyC
      have hyW : y ∈ W := (hAY hyA).1
      have hev : (ψ.symm ∘ fun y' => Hf y' w) =ᶠ[𝓝 y] (fun y' => ψ.symm (h y') +
          β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)) := by
        filter_upwards [hA.mem_nhds hyA] with y' hy'
        exact (hchart y' (hAY hy').2).2
      have hHd : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) I (fun y' => Hf y' w) y :=
        (hsmooth.contMDiffAt (hW.mem_nhds hyW)).mdifferentiableAt (by simp)
      have hψd : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) ψ.symm (Hf y w) :=
        (hψs.contMDiffAt (ψ.open_target.mem_nhds (hchart y (hAY hyA).2).1)).mdifferentiableAt
          (by simp)
      have hcomp := mfderiv_comp y hψd hHd
      have h2 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin n → ℝ) (ψ.symm ∘ fun y' => Hf y' w) y =
          fderiv ℝ (fun y' => ψ.symm (h y') +
            β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)) y := by
        rw [mfderiv_eq_fderiv]
        exact hev.fderiv_eq
      rw [h2] at hcomp
      intro a b hab
      apply hwB1 y hyA
      rw [hcomp]
      exact congrArg (mfderiv I 𝓘(ℝ, Fin n → ℝ) ψ.symm (Hf y w)) hab
  · have key : ∀ y ∈ C, ∀ y' ∈ Q ∪ C, Hf y w = Hf y' w → y = y' := by
      intro y hyC y' hy' heq
      by_contra hne
      have hyA := hCA hyC
      have hy'W : y' ∈ W := hy'.elim (fun h' => hQW h') (fun h' => (hAY (hCA h')).1)
      obtain ⟨hmem, hφ⟩ := hchart y (hAY hyA).2
      by_cases ht : h y' ∈ ψ.target
      · obtain ⟨-, hφ'⟩ := hchart y' ht
        apply hwB2 y hyA y' ⟨hy'W, ht⟩ (fun e => hne e.symm)
        rw [← hφ, ← hφ', heq]
      · have hy'N : y' ∉ N := fun hN' => ht (hNψ y' (subset_closure hN'))
        rw [hHoff y' w hy'N] at heq
        exact ht (heq ▸ hmem)
    rintro y1 hy1 y2 hy2 heq
    rcases hy1 with hy1Q | hy1C
    · rcases hy2 with hy2Q | hy2C
      · exact hwQ.2 hy1Q hy2Q heq
      · exact (key y2 hy2C y1 (Or.inl hy1Q) heq.symm).symm
    · exact key y1 hy1C y2 hy2 heq
  · intro y hyC hyT
    obtain ⟨i, u, hu, hgu⟩ : ∃ i, ∃ u ∈ U i, g i u = Hf y w := by
      simpa only [mem_iUnion, mem_image] using hTcov hyT
    have hyA := hCA hyC
    obtain ⟨hmem, hφ⟩ := hchart y (hAY hyA).2
    apply hwB3 y hyA i u ⟨hu, show g i u ∈ ψ.target from hgu ▸ hmem⟩
    rw [← hφ, hgu]

omit [I.Boundaryless] in
theorem exists_whitney_cells (h6 : 6 ≤ n) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {T : Set M} (hTc : IsClosed T) {d : ℕ} (hT : IndexOnePartner.isThin I d T) (hd : d + 3 < n)
    {W : Set (Fin 2 → ℝ)} (hW : IsOpen W) {m : ℕ} (C N : Fin m → Set (Fin 2 → ℝ))
    (ψ : Fin m → OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin m → Fin n)
    (hψ : ∀ j, ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ (ψ j) (ψ j).source)
    (hψs : ∀ j, ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ (ψ j).symm (ψ j).target)
    (hψf : ∀ j, ∀ y ∈ (ψ j).source, f (ψ j y) = c + y (i₀ j))
    (hC : ∀ j, IsCompact (C j)) (hN : ∀ j, IsOpen (N j)) (hCN : ∀ j, C j ⊆ N j)
    (hNc : ∀ j, IsCompact (closure (N j))) (hNW : ∀ j, closure (N j) ⊆ W)
    {h : (Fin 2 → ℝ) → M} (hsm : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h W)
    (hlev : ∀ y ∈ W, f (h y) = c) {Q : Set (Fin 2 → ℝ)} (hQ : IsCompact Q) (hQW : Q ⊆ W)
    (hemb : isInjImmersionOn I h Q) {𝒪 : Set ((Fin 2 → ℝ) × M)} (h𝒪 : IsOpen 𝒪)
    (hgraph : ∀ y ∈ W, (y, h y) ∈ 𝒪)
    (h𝒪ψ : ∀ j, ∀ p ∈ 𝒪, p.1 ∈ closure (N j) → p.2 ∈ (ψ j).target) :
    ∃ h' : (Fin 2 → ℝ) → M, ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h' W ∧
      (∀ y ∈ W, f (h' y) = c) ∧ (∀ y, (∀ j, y ∉ N j) → h' y = h y) ∧
      (∀ y ∈ W, (y, h' y) ∈ 𝒪) ∧ isInjImmersionOn I h' (Q ∪ ⋃ j, C j) ∧
      ∀ j, ∀ y ∈ C j, h' y ∉ T := by
  induction m generalizing h Q 𝒪 with
  | zero =>
    refine ⟨h, hsm, hlev, fun _ _ => rfl, hgraph, ?_, fun j => j.elim0⟩
    have hset : Q ∪ ⋃ j : Fin 0, C j = Q := by
      simp
    rw [hset]
    exact hemb
  | succ k ih =>
    have hNψ0 : ∀ y ∈ closure (N 0), h y ∈ (ψ 0).target := fun y hy =>
      h𝒪ψ 0 (y, h y) (hgraph y (hNW 0 hy)) hy
    obtain ⟨h₁, hsm₁, hlev₁, hout₁, hgraph₁, hemb₁, havoid₁⟩ :=
      exists_whitney_cell_step h6 hf hW hsm hlev hQ hQW hemb (ψ 0) (i₀ 0) (hψ 0) (hψs 0)
        (hψf 0) (hC 0) (hN 0) (hCN 0) (hNc 0) (hNW 0) hNψ0 hT hd h𝒪 hgraph
    have hC0W : C 0 ⊆ W := (hCN 0).trans (subset_closure.trans (hNW 0))
    set 𝒪' : Set ((Fin 2 → ℝ) × M) :=
      𝒪 ∩ (Prod.fst ⁻¹' (C 0)ᶜ ∪ Prod.snd ⁻¹' Tᶜ) with h𝒪'_def
    have h𝒪' : IsOpen 𝒪' :=
      h𝒪.inter (((hC 0).isClosed.isOpen_compl.preimage continuous_fst).union
        (hTc.isOpen_compl.preimage continuous_snd))
    have hgraph' : ∀ y ∈ W, (y, h₁ y) ∈ 𝒪' := by
      intro y hy
      refine ⟨hgraph₁ y hy, ?_⟩
      by_cases hyC : y ∈ C 0
      · exact Or.inr (havoid₁ y hyC)
      · exact Or.inl hyC
    have h𝒪ψ' : ∀ j : Fin k, ∀ p ∈ 𝒪', p.1 ∈ closure (N j.succ) → p.2 ∈ (ψ j.succ).target :=
      fun j p hp hp1 => h𝒪ψ j.succ p hp.1 hp1
    obtain ⟨h', hsm', hlev', hout', hgraph'', hemb', havoid'⟩ :=
      ih (fun j => C j.succ) (fun j => N j.succ) (fun j => ψ j.succ) (fun j => i₀ j.succ)
        (fun j => hψ j.succ) (fun j => hψs j.succ) (fun j => hψf j.succ) (fun j => hC j.succ)
        (fun j => hN j.succ) (fun j => hCN j.succ) (fun j => hNc j.succ) (fun j => hNW j.succ)
        hsm₁ hlev₁ (hQ.union (hC 0)) (union_subset hQW hC0W) hemb₁ h𝒪' hgraph' h𝒪ψ'
    refine ⟨h', hsm', hlev', ?_, fun y hy => (hgraph'' y hy).1, ?_, ?_⟩
    · intro y hy
      rw [hout' y (fun j => hy j.succ)]
      exact hout₁ y (hy 0)
    · have hsub : Q ∪ ⋃ j : Fin (k + 1), C j ⊆ (Q ∪ C 0) ∪ ⋃ j : Fin k, C j.succ := by
        intro y hy
        rcases hy with hy | hy
        · exact Or.inl (Or.inl hy)
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hy
          cases j using Fin.cases with
          | zero => exact Or.inl (Or.inr hj)
          | succ j => exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
      exact ⟨fun y hy => hemb'.1 y (hsub hy), hemb'.2.mono hsub⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        intro y hy
        have hmem := (hgraph'' y (hC0W hy)).2
        rcases hmem with hm | hm
        · exact absurd hy hm
        · exact hm
      | succ j => exact havoid' j

theorem exists_whitney_generic_position (h6 : 6 ≤ n) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {W : Set (Fin 2 → ℝ)} (hW : IsOpen W) {h : (Fin 2 → ℝ) → M}
    (hsm : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h W) (hlev : ∀ y ∈ W, f (h y) = c)
    (hreg : ∀ y ∈ W, ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f (h y)) {Q K U : Set (Fin 2 → ℝ)} (hQ : IsCompact Q)
    (hQW : Q ⊆ W) (hemb : isInjImmersionOn I h Q) (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hUW : U ⊆ W) {T : Set M} (hTc : IsClosed T) {d : ℕ}
    (hT : IndexOnePartner.isThin I d T) (hd : d + 3 < n)
    {𝒪 : Set ((Fin 2 → ℝ) × M)} (h𝒪 : IsOpen 𝒪) (hgraph : ∀ y ∈ W, (y, h y) ∈ 𝒪) :
    ∃ h' : (Fin 2 → ℝ) → M, ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h' W ∧
      (∀ y ∈ W, f (h' y) = c) ∧ (∀ y, y ∉ U → h' y = h y) ∧ (∀ y ∈ W, (y, h' y) ∈ 𝒪) ∧
      isInjImmersionOn I h' (Q ∪ K) ∧ ∀ y ∈ K, h' y ∉ T := by
  classical
  have hch : ∀ y : Fin 2 → ℝ, y ∈ U → ∃ (ψ : OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin n),
      h y ∈ ψ.target ∧ ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ ψ.source ∧
      ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm ψ.target ∧
      ∀ z ∈ ψ.source, f (ψ z) = c + z i₀ := by
    intro y hy
    obtain ⟨ψ, i₀, r, hr, hball, hψ0, hψ, hψs, hψf⟩ :=
      Morse.exists_levelChart hf (hreg y (hUW hy))
    refine ⟨ψ, i₀, ?_, hψ, hψs, ?_⟩
    · rw [← hψ0]
      exact ψ.map_source (hball (Metric.mem_ball_self hr))
    · intro z hz
      rw [hψf z hz, hlev y (hUW hy)]
  choose ψf i₀f hψft hψf hψfs hψff using hch
  have hcontU : ContinuousOn h U := (hsm.continuousOn).mono hUW
  let G : (Fin 2 → ℝ) → Set (Fin 2 → ℝ) := fun y =>
    if hy : y ∈ U then U ∩ h ⁻¹' (ψf y hy).target else univ
  have hG : ∀ y, IsOpen (G y) ∧ y ∈ G y := by
    intro y
    by_cases hy : y ∈ U
    · simp only [G, hy, ↓reduceDIte]
      exact ⟨hcontU.isOpen_inter_preimage hU (ψf y hy).open_target, hy, hψft y hy⟩
    · simp only [G, hy, ↓reduceDIte]
      exact ⟨isOpen_univ, mem_univ _⟩
  obtain ⟨m, C, N, x, hC, hN, hCN, hNc, hNU, hNG, -, hxK, hKC⟩ :=
    IndexOnePartner.exists_small_cells (F := id) continuous_id G hG hK hU hKU one_pos
  have hxU : ∀ j, x j ∈ U := by
    intro j
    obtain ⟨z, hz, hzx⟩ := hxK j
    rw [← hzx]
    exact hKU hz.1
  have hNG' : ∀ j, closure (N j) ⊆ U ∩ h ⁻¹' (ψf (x j) (hxU j)).target := by
    intro j z hz
    have h1 := hNG j (mem_image_of_mem id hz)
    simp only [G, hxU j, ↓reduceDIte, id] at h1
    exact h1
  let 𝒪' : Set ((Fin 2 → ℝ) × M) :=
    𝒪 ∩ ⋂ j, {p | p.1 ∈ closure (N j) → p.2 ∈ (ψf (x j) (hxU j)).target}
  have h𝒪' : IsOpen 𝒪' := by
    refine h𝒪.inter (isOpen_iInter_of_finite fun j => ?_)
    have heq : {p : (Fin 2 → ℝ) × M | p.1 ∈ closure (N j) → p.2 ∈ (ψf (x j) (hxU j)).target} =
        ((closure (N j))ᶜ ×ˢ univ) ∪ (univ ×ˢ (ψf (x j) (hxU j)).target) := by
      ext p
      simp only [mem_ofPred_eq, mem_union, mem_prod, mem_compl_iff, mem_univ, and_true,
        true_and]
      tauto
    rw [heq]
    exact (isClosed_closure.isOpen_compl.prod isOpen_univ).union
      (isOpen_univ.prod (ψf (x j) (hxU j)).open_target)
  have hgraph' : ∀ y ∈ W, (y, h y) ∈ 𝒪' := by
    intro y hy
    refine ⟨hgraph y hy, mem_iInter.2 fun j => ?_⟩
    intro hyN
    exact (hNG' j hyN).2
  have h𝒪ψ : ∀ j, ∀ p ∈ 𝒪', p.1 ∈ closure (N j) → p.2 ∈ (ψf (x j) (hxU j)).target := by
    intro j p hp hp1
    exact (mem_iInter.1 hp.2 j) hp1
  obtain ⟨h', hsm', hlev', hfix, hgr', hemb', havoid⟩ :=
    exists_whitney_cells h6 hf hTc hT hd hW C N (fun j => ψf (x j) (hxU j))
      (fun j => i₀f (x j) (hxU j)) (fun j => hψf (x j) (hxU j)) (fun j => hψfs (x j) (hxU j))
      (fun j => hψff (x j) (hxU j)) hC hN hCN hNc (fun j => (hNU j).trans hUW) hsm hlev hQ hQW
      hemb h𝒪' hgraph' h𝒪ψ
  have hKsub : K ⊆ ⋃ j, C j := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hKC hy)
    exact mem_iUnion.2 ⟨j, interior_subset hj⟩
  refine ⟨h', hsm', hlev', ?_, fun y hy => (hgr' y hy).1, ?_, ?_⟩
  · intro y hy
    refine hfix y fun j hyN => hy ?_
    exact hNU j (subset_closure hyN)
  · have hsub : Q ∪ K ⊆ Q ∪ ⋃ j, C j := union_subset_union_right Q hKsub
    exact ⟨fun y hy => hemb'.1 y (hsub hy), hemb'.2.mono hsub⟩
  · intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hKsub hy)
    exact havoid j y hj

end DifferentialGeometry.Topology
end
