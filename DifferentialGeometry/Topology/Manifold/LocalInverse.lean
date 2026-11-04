module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

set_option autoImplicit false

open Set Filter Function

open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Topology.Manifold

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [I.Boundaryless]

private theorem exists_local_left_inverse_core {A : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ A)
    (hrank : LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) I (fun θ' => A (θ', p.2)) p.1 (1 : ℝ) : Fin n → ℝ),
        (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A (p.1, s')) p.2 (1 : ℝ) : Fin n → ℝ)]) :
    ∃ U : Set M, IsOpen U ∧ A p ∈ U ∧ ∃ N : Set (ℝ × ℝ), IsOpen N ∧ p ∈ N ∧
      ∃ Θ : M → ℝ × ℝ, ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ Θ U ∧
        ∀ x ∈ N, A x ∈ U → Θ (A x) = x := by
  have _hI : range I = univ := I.range_eq_univ
  set x₁ : M := A p with hx₁
  set φ := extChartAt I x₁ with hφ
  set θ₀ := p.1 with hθ₀
  set s₀ := p.2 with hs₀
  have hp : ((θ₀, s₀) : ℝ × ℝ) = p := rfl
  have hAc : Continuous A := hA.continuous
  set O : Set (ℝ × ℝ) := A ⁻¹' (chartAt H x₁).source with hOdef
  have hO : IsOpen O := (chartAt H x₁).open_source.preimage hAc
  have hpO : p ∈ O := mem_chart_source H x₁
  set α : ℝ × ℝ → (Fin n → ℝ) := fun q => φ (A q) with hαdef
  have hαO : ContDiffOn ℝ ∞ α O := by
    have := (contMDiffOn_extChartAt (I := I) (n := ∞) (x := x₁)).comp hA.contMDiffOn
      (fun q hq => hq)
    exact contMDiffOn_iff_contDiffOn.mp this
  set L : ℝ × ℝ →L[ℝ] (Fin n → ℝ) := fderiv ℝ α p with hLdef
  have hαd : HasFDerivAt α L p :=
    ((hαO.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)).hasFDerivAt
  have h1 : (mfderiv 𝓘(ℝ, ℝ) I (fun θ' => A (θ', s₀)) θ₀ (1 : ℝ) : Fin n → ℝ) =
      L (1, 0) := by
    have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun θ' : ℝ => (θ', s₀)) :=
      contMDiff_iff_contDiff.mpr (contDiff_id.prodMk contDiff_const)
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun θ' => A (θ', s₀)) θ₀ :=
      (hA.comp hc).mdifferentiableAt (by simp)
    rw [hmd.mfderiv]
    have hg : HasFDerivAt (fun θ' : ℝ => α (θ', s₀))
        (L.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) θ₀ := by
      have : HasFDerivAt (fun θ' : ℝ => (θ', s₀)) (ContinuousLinearMap.inl ℝ ℝ ℝ) θ₀ :=
        (hasFDerivAt_id θ₀).prodMk (hasFDerivAt_const s₀ θ₀)
      exact hαd.comp θ₀ this
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ]
    have e : (↑(extChartAt I (A p)) ∘ (fun θ' => A (θ', s₀)) ∘
        ↑(PartialEquiv.refl ℝ).symm) = fun θ' : ℝ => α (θ', s₀) := rfl
    rw [e, show (PartialEquiv.refl ℝ) θ₀ = θ₀ from rfl, hg.fderiv]
    rfl
  have h2 : (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A (θ₀, s')) s₀ (1 : ℝ) : Fin n → ℝ) =
      L (0, 1) := by
    have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s' : ℝ => (θ₀, s')) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.prodMk contDiff_id)
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s' => A (θ₀, s')) s₀ :=
      (hA.comp hc).mdifferentiableAt (by simp)
    rw [hmd.mfderiv]
    have hg : HasFDerivAt (fun s' : ℝ => α (θ₀, s'))
        (L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) s₀ := by
      have : HasFDerivAt (fun s' : ℝ => (θ₀, s')) (ContinuousLinearMap.inr ℝ ℝ ℝ) s₀ :=
        (hasFDerivAt_const θ₀ s₀).prodMk (hasFDerivAt_id s₀)
      exact hαd.comp s₀ this
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ]
    have e : (↑(extChartAt I (A p)) ∘ (fun s' => A (θ₀, s')) ∘
        ↑(PartialEquiv.refl ℝ).symm) = fun s' : ℝ => α (θ₀, s') := rfl
    rw [e, show (PartialEquiv.refl ℝ) s₀ = s₀ from rfl, hg.fderiv]
    rfl
  have hLinj : LinearMap.ker (L : ℝ × ℝ →ₗ[ℝ] (Fin n → ℝ)) = ⊥ := by
    have hli : LinearIndependent ℝ ![L (1, 0), L (0, 1)] := by
      rw [← h1, ← h2]
      exact hrank
    rw [LinearIndependent.pair_iff] at hli
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv' : v.1 • L (1, 0) + v.2 • L (0, 1) = 0 := by
      rw [← L.map_smul, ← L.map_smul, ← L.map_add]
      simpa using hv
    obtain ⟨h₁, h₂⟩ := hli v.1 v.2 hv'
    exact Prod.ext h₁ h₂
  obtain ⟨Pl, hPl⟩ := LinearMap.exists_leftInverse_of_injective _ hLinj
  set P : (Fin n → ℝ) →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap Pl with hPdef
  have hPL : P.comp L = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    refine ContinuousLinearMap.ext fun v => ?_
    exact LinearMap.congr_fun hPl v
  set F : ℝ × ℝ → ℝ × ℝ := fun q => P (α q) with hFdef
  have hFO : ContDiffOn ℝ ∞ F O := P.contDiff.comp_contDiffOn hαO
  have hFd : HasFDerivAt F (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
    rw [← hPL]
    exact P.hasFDerivAt.comp p hαd
  have hFs : HasStrictFDerivAt F
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ)) p := by
    have := (hFO.contDiffAt (hO.mem_nhds hpO)).hasStrictFDerivAt (by simp)
    rw [ContinuousLinearEquiv.coe_refl]
    rwa [hFd.fderiv] at this
  set h := hFs.toOpenPartialHomeomorph F with hhdef
  have hhcoe : (h : ℝ × ℝ → ℝ × ℝ) = F := hFs.toOpenPartialHomeomorph_coe
  have hph : p ∈ h.source := hFs.mem_toOpenPartialHomeomorph_source
  set N : Set (ℝ × ℝ) := h.source ∩ (O ∩ fderiv ℝ F ⁻¹'
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap (R₁ := ℝ) (R₂ := ℝ)
      (σ₁₂ := RingHom.id ℝ) (M₁ := ℝ × ℝ) (M₂ := ℝ × ℝ))) with hNdef
  have hN : IsOpen N :=
    h.open_source.inter ((hFO.continuousOn_fderiv_of_isOpen hO (by simp)).isOpen_inter_preimage
      hO ContinuousLinearEquiv.isOpen)
  have hpN : p ∈ N :=
    ⟨hph, hpO, ⟨ContinuousLinearEquiv.refl ℝ (ℝ × ℝ), by rw [hFd.fderiv]; rfl⟩⟩
  set U : Set M := (chartAt H x₁).source ∩ φ ⁻¹' (P ⁻¹' (h.target ∩ h.symm ⁻¹' N)) with hUdef
  have hU : IsOpen U := by
    have hc : ContinuousOn φ (chartAt H x₁).source := by
      rw [← extChartAt_source I x₁]
      exact continuousOn_extChartAt x₁
    exact hc.isOpen_inter_preimage (chartAt H x₁).open_source
      (P.continuous.isOpen_preimage _ (h.isOpen_inter_preimage_symm hN))
  have hx₁U : x₁ ∈ U := by
    have e : P (φ x₁) = h p := by rw [hhcoe]
    refine ⟨mem_chart_source H x₁, ?_, ?_⟩
    · show P (φ x₁) ∈ h.target
      rw [e]
      exact h.map_source hph
    · change h.symm (P (φ x₁)) ∈ N
      rw [e, h.left_inv hph]
      exact hpN
  refine ⟨U, hU, hx₁U, N, hN, hpN, fun x => h.symm (P (φ x)), ?_, ?_⟩
  · intro x hx
    obtain ⟨hxs, hxt, hxN⟩ := hx
    apply ContMDiffAt.contMDiffWithinAt
    have hPφ : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (fun x => P (φ x)) x := by
      have := P.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (I := I) (n := ∞) (x := x₁))
      exact this.contMDiffAt ((chartAt H x₁).open_source.mem_nhds hxs)
    have hsym : ContDiffAt ℝ ∞ h.symm (P (φ x)) := by
      obtain ⟨hsN, hsO, e, he⟩ := hxN
      have hFc : ContDiffAt ℝ ∞ F (h.symm (P (φ x))) := hFO.contDiffAt (hO.mem_nhds hsO)
      have hFd' : HasFDerivAt h (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (h.symm (P (φ x))) := by
        rw [hhcoe]
        rw [he]
        exact (hFc.differentiableAt (by simp)).hasFDerivAt
      exact h.contDiffAt_symm hxt hFd' (by rw [hhcoe]; exact hFc)
    exact (contMDiffAt_iff_contDiffAt.mpr hsym).comp x hPφ
  · intro x hxN hxU
    have hxh : x ∈ h.source := hxN.1
    change h.symm (h x) = x
    exact h.left_inv hxh

theorem exists_local_left_inverse_of_injective_immersion {A : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ A)
    (hinj : ∃ V ∈ 𝓝 p, InjOn A V)
    (hrank : LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) I (fun θ' => A (θ', p.2)) p.1 (1 : ℝ) : Fin n → ℝ),
        (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A (p.1, s')) p.2 (1 : ℝ) : Fin n → ℝ)]) :
    ∃ U : Set M, IsOpen U ∧ A p ∈ U ∧ ∃ V : Set (ℝ × ℝ), IsOpen V ∧ p ∈ V ∧ InjOn A V ∧
      ∃ Θ : M → ℝ × ℝ, ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ Θ U ∧
        ∀ x ∈ V, A x ∈ U → Θ (A x) = x := by
  obtain ⟨V₀, hV₀mem, hV₀inj⟩ := hinj
  obtain ⟨V₁, hV₁sub, hV₁open, hpV₁⟩ := mem_nhds_iff.1 hV₀mem
  obtain ⟨U, hU, hxU, N, hN, hpN, Θ, hΘ, hEq⟩ := exists_local_left_inverse_core hA hrank
  refine ⟨U, hU, hxU, N ∩ V₁, hN.inter hV₁open, ⟨hpN, hpV₁⟩,
    hV₀inj.mono (fun x hx => hV₁sub hx.2), Θ, hΘ, ?_⟩
  intro x hx hxU
  exact hEq x hx.1 hxU

theorem exists_local_left_inverse_on_compact [T2Space M] {A : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ A) {B : Set (ℝ × ℝ)}
    (hB : IsCompact B) (hp : ∀ x ∈ B, A x = A p → x = p)
    (hrank : LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) I (fun θ' => A (θ', p.2)) p.1 (1 : ℝ) : Fin n → ℝ),
        (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A (p.1, s')) p.2 (1 : ℝ) : Fin n → ℝ)]) :
    ∃ U : Set M, IsOpen U ∧ A p ∈ U ∧ ∃ Θ : M → ℝ × ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ Θ U ∧
        ∀ x ∈ B, A x ∈ U → Θ (A x) = x := by
  obtain ⟨U, hU, hxU, N, hN, hpN, Θ, hΘ, hEq⟩ := exists_local_left_inverse_core hA hrank
  set K : Set M := A '' (B \ N) with hK
  have hKclosed : IsClosed K := ((hB.diff hN).image hA.continuous).isClosed
  have hpK : A p ∉ K := by
    rintro ⟨x, ⟨hxB, hxN⟩, hAx⟩
    have hxp : x = p := hp x hxB hAx
    exact hxN (hxp ▸ hpN)
  refine ⟨U ∩ Kᶜ, hU.inter hKclosed.isOpen_compl, ⟨hxU, hpK⟩, Θ,
    hΘ.mono inter_subset_left, ?_⟩
  intro x hxB hxU
  have hxN : x ∈ N := by
    by_contra hxN
    exact hxU.2 ⟨x, ⟨hxB, hxN⟩, rfl⟩
  exact hEq x hxN hxU.1

theorem exists_local_param_retraction_periodic [T2Space M] {A : ℝ → ℝ → M}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry A)) (hper : ∀ θ s, A (θ + 1) s = A θ s)
    (hinj : ∀ θ θ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, A θ s = A θ' s' →
      s = s' ∧ ∃ k : ℤ, θ' = θ + k)
    (hrank : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I (fun θ' => A θ' s) θ (1 : ℝ) : Fin n → ℝ),
        (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') s (1 : ℝ) : Fin n → ℝ)])
    {θ₀ s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ U : Set M, IsOpen U ∧ A θ₀ s₀ ∈ U ∧ ∃ Θ : M → ℝ × ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ Θ U ∧
      ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, A θ s ∈ U → ∃ k : ℤ, Θ (A θ s) = (θ + k, s) := by
  classical
  let B : Set (ℝ × ℝ) := Icc (θ₀ - 1 / 2) (θ₀ + 1 / 2) ×ˢ Icc (0 : ℝ) 1
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hp : ∀ x ∈ B, uncurry A x = uncurry A (θ₀, s₀) → x = (θ₀, s₀) := by
    intro q hq hEq
    obtain ⟨hss, k, hk⟩ := hinj q.1 θ₀ q.2 hq.2 s₀ hs₀ hEq
    have hkabs : |(k : ℝ)| ≤ 1 / 2 := by
      have h1 : |q.1 - θ₀| ≤ 1 / 2 :=
        abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have hk' : (k : ℝ) = θ₀ - q.1 := by linarith [hk]
      rw [hk']
      simpa [abs_sub_comm] using h1
    have hk0 : k = 0 := by
      have h : |k| < 1 := by
        have h' : |(k : ℝ)| < 1 := lt_of_le_of_lt hkabs (by norm_num)
        exact_mod_cast h'
      rw [abs_lt] at h
      omega
    subst hk0
    have hq1 : q.1 = θ₀ := by
      have hk' : θ₀ = q.1 := by simpa using hk
      exact hk'.symm
    exact Prod.ext hq1 hss
  obtain ⟨U, hU, hxU, Θ, hΘ, hΘA⟩ :=
    exists_local_left_inverse_on_compact
      (A := uncurry A) (p := (θ₀, s₀)) hA hB hp (hrank θ₀ s₀ hs₀)
  refine ⟨U, hU, hxU, Θ, hΘ, ?_⟩
  intro θ s hs hU'
  let k : ℤ := round (θ₀ - θ)
  have hk := abs_sub_round (θ₀ - θ)
  rw [abs_le] at hk
  have hqB : ((θ + k, s) : ℝ × ℝ) ∈ B := by
    refine ⟨⟨?_, ?_⟩, hs⟩
    · linarith [hk.1]
    · linarith [hk.2]
  have hAk : uncurry A (θ + k, s) = uncurry A (θ, s) := by
    have hp : Function.Periodic (fun t => A t s) 1 := fun t => hper t s
    simpa [uncurry] using hp.int_mul k θ
  have hEq := hΘA (θ + k, s) hqB (by rwa [hAk])
  refine ⟨k, ?_⟩
  change Θ (uncurry A (θ, s)) = (θ + ↑k, s)
  rw [← hAk]
  exact hEq
end

end DifferentialGeometry.Topology.Manifold
