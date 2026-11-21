module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalInverse
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BorelHalfLine.Parametric
public import DifferentialGeometry.Analysis.ODE.Flow.GlobalSliceSmoothness

@[expose] public section

section

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exists_localInverse_of_transverse_zeroSlice
    {f : E × ℝ → E × ℝ} {U : Set (E × ℝ)} {p : E}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (hp : (p, 0) ∈ U)
    (hzero : ∀ x, (x, 0) ∈ U → f (x, 0) = (x, 0))
    (htransverse : (deriv (fun t ↦ f (p, t)) 0).2 ≠ 0) :
    ∃ e : OpenPartialHomeomorph (E × ℝ) (E × ℝ),
      (p, 0) ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ z, e z = f z) := by
  let L := fderiv ℝ f (p, 0)
  have hdf : HasFDerivAt f L (p, 0) :=
    ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have heq : (fun x ↦ f (x, 0)) =ᶠ[𝓝 p] fun x ↦ (x, (0 : ℝ)) := by
    have hnear : ∀ᶠ x in 𝓝 p, (x, (0 : ℝ)) ∈ U :=
      (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (hU.mem_nhds hp)
    exact hnear.mono hzero
  have hparam : L.comp (ContinuousLinearMap.inl ℝ E ℝ) = ContinuousLinearMap.inl ℝ E ℝ :=
    ((hdf.comp p (hasFDerivAt_prodMk_left p (0 : ℝ))).congr_of_eventuallyEq heq.symm).unique
      (hasFDerivAt_prodMk_left p (0 : ℝ))
  have htime : HasDerivAt (fun t ↦ f (p, t)) (L (0, 1)) 0 :=
    hdf.comp_hasDerivAt 0 ((hasDerivAt_const 0 p).prodMk (hasDerivAt_id 0))
  let v := L (0, 1)
  have hv : v.2 ≠ 0 := by rwa [htime.deriv] at htransverse
  let S : ℝ ≃L[ℝ] ℝ := Units.mk0 v.2 hv • ContinuousLinearEquiv.refl ℝ ℝ
  let T : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
    ((ContinuousLinearEquiv.prodComm ℝ E ℝ).trans
      (S.skewProd (ContinuousLinearEquiv.refl ℝ E)
        (ContinuousLinearMap.toSpanSingleton ℝ v.1))).trans
      (ContinuousLinearEquiv.prodComm ℝ ℝ E)
  have hT : (T : (E × ℝ) →L[ℝ] (E × ℝ)) = L := by
    apply ContinuousLinearMap.ext
    intro z
    have hz : z = (z.1, (0 : ℝ)) + z.2 • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    have hLz : L z = (z.1, (0 : ℝ)) + z.2 • v := by
      conv_lhs => rw [hz]
      rw [map_add, map_smul]
      have h := congrArg (fun A : E →L[ℝ] E × ℝ ↦ A z.1) hparam
      exact congrArg (fun w ↦ w + z.2 • v) h
    rw [hLz]
    change (z.1 + z.2 • v.1, v.2 * z.2) = (z.1 + z.2 • v.1, 0 + z.2 • v.2)
    simp [mul_comm]
  apply exists_localInverse_of_hasFDerivAt_equiv hf hU hp
  rwa [hT]

end DifferentialGeometry.Analysis

end
end

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_inward_localFlow_of_one_sided
    {v : E × ℝ → E × ℝ} {V : Set E} {p : E} {ρ : ℝ}
    (hV : IsOpen V) (hp : p ∈ V) (hρ : 0 < ρ)
    (hv : ContDiffOn ℝ ∞ v (V ×ˢ Icc 0 ρ)) (hinward : 0 < (v (p, 0)).2) :
    ∃ ε > 0, ∃ U : Set (E × ℝ), IsOpen U ∧ (p, 0) ∈ U ∧
      ∃ Φ : (E × ℝ) × ℝ → E × ℝ,
        (∀ z ∈ U, Φ (z, 0) = z) ∧
        ContDiffOn ℝ ∞ Φ (U ×ˢ Ioo (-ε) ε) ∧
        (∀ z ∈ U, StrictMonoOn (fun t ↦ (Φ (z, t)).2) (Ioo (-ε) ε)) ∧
        ∀ z ∈ U, 0 ≤ z.2 → ∀ t ∈ Ico 0 ε,
          Φ (z, t) ∈ V ×ˢ Icc 0 ρ ∧ z.2 ≤ (Φ (z, t)).2 ∧
          HasDerivAt (fun s ↦ Φ (z, s)) (v (Φ (z, t))) t := by
  have hvc : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ v (z.2, z.1)) (Icc 0 ρ ×ˢ V) :=
    hv.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun z hz ↦ ⟨hz.2, hz.1⟩)
  obtain ⟨gext, W₀, hW₀, hgext, hext⟩ := DifferentialGeometry.Analysis.borel_interval_extend_param
    (fun t x ↦ v (x, t)) ρ hρ V p (by simpa only [hV.interior_eq] using hp) hvc
  obtain ⟨W, hWW₀, hW, hpW⟩ := mem_nhds_iff.mp hW₀
  let g : E × ℝ → E × ℝ := fun z ↦ gext z.2 z.1
  let D := (W ∩ V) ×ˢ (univ : Set ℝ)
  have hD : IsOpen D := (hW.inter hV).prod isOpen_univ
  have hswap : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ (z.2, z.1)) D :=
    contDiffOn_snd.prodMk contDiffOn_fst
  have hg : ContDiffOn ℝ ∞ g D :=
    hgext.comp hswap (fun z hz ↦ ⟨mem_univ _, hWW₀ hz.1.1⟩)
  have hgeq : ∀ z ∈ D, z.2 ∈ Icc 0 ρ → g z = v z :=
    fun z hz hr ↦ hext z.2 hr z.1 (hWW₀ hz.1.1)
  let Ω := D ∩ {z | 0 < (g z).2} ∩ {z : E × ℝ | z.2 < ρ}
  have hΩ : IsOpen Ω :=
    (hg.continuousOn.snd.isOpen_inter_preimage hD isOpen_Ioi).inter
      (isOpen_lt continuous_snd continuous_const)
  have hpD : (p, (0 : ℝ)) ∈ D := ⟨⟨hpW, hp⟩, mem_univ _⟩
  have hpΩ : (p, (0 : ℝ)) ∈ Ω := by
    refine ⟨⟨hpD, ?_⟩, hρ⟩
    change 0 < (g (p, 0)).2
    rw [hgeq (p, 0) hpD ⟨le_rfl, hρ.le⟩]
    exact hinward
  obtain ⟨ε, hε, hflow⟩ := DifferentialGeometry.Analysis.ODE.Flow.exists_flow_on hΩ
    (hg.mono (fun _ hz ↦ hz.1.1)) isCompact_singleton (singleton_subset_iff.mpr hpΩ)
  obtain ⟨U, hU, hpU, Φ, hΦzero, hΦ, hΦderiv, hΦΩ⟩ := hflow (p, 0) (mem_singleton _)
  have hnormal : ∀ z ∈ U, ∀ t ∈ Ioo (-ε) ε,
      HasDerivAt (fun s ↦ (Φ (z, s)).2) (g (Φ (z, t))).2 t :=
    fun z hz t ht ↦ (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t (hΦderiv z hz t ht)
  have hmono : ∀ z ∈ U, StrictMonoOn (fun t ↦ (Φ (z, t)).2) (Ioo (-ε) ε) := by
    intro z hz
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro t ht
      exact (hnormal z hz t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hnormal z hz t ht).deriv]
      exact (hΦΩ ⟨hz, ht⟩).1.2
  refine ⟨ε, hε, U, hU, hpU, Φ, hΦzero, hΦ, hmono, ?_⟩
  intro z hz hzpos t ht
  have ht' : t ∈ Ioo (-ε) ε := ⟨by linarith only [ht.1, hε], ht.2⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have hzΩ : Φ (z, t) ∈ Ω := hΦΩ ⟨hz, ht'⟩
  have hle : z.2 ≤ (Φ (z, t)).2 := by
    have h := (hmono z hz).monotoneOn h0 ht' ht.1
    rw [hΦzero z hz] at h
    exact h
  have hr : (Φ (z, t)).2 ∈ Icc 0 ρ := ⟨hzpos.trans hle, hzΩ.2.le⟩
  refine ⟨⟨hzΩ.1.1.1.2, hr⟩, hle, ?_⟩
  rw [← hgeq _ hzΩ.1.1 hr]
  exact hΦderiv z hz t ht'

theorem exists_inward_flow_coordinates_of_one_sided
    {v : E × ℝ → E × ℝ} {V : Set E} {p : E} {ρ : ℝ}
    (hV : IsOpen V) (hp : p ∈ V) (hρ : 0 < ρ)
    (hv : ContDiffOn ℝ ∞ v (V ×ˢ Icc 0 ρ)) (hinward : 0 < (v (p, 0)).2) :
    ∃ e : OpenPartialHomeomorph (E × ℝ) (E × ℝ),
      (p, 0) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x, (x, 0) ∈ e.source → e (x, 0) = (x, 0)) ∧
      (∀ z ∈ e.source, 0 ≤ (e z).2 ↔ 0 ≤ z.2) ∧
      (∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0) ∧
      ∀ z ∈ e.source, 0 ≤ z.2 →
        e z ∈ V ×ˢ Icc 0 ρ ∧
        HasDerivAt (fun t ↦ e (z.1, t)) (v (e z)) z.2 := by
  obtain ⟨ε, hε, U, hU, hpU, Φ, hzero, hΦ, hmono, hflow⟩ :=
    exists_inward_localFlow_of_one_sided hV hp hρ hv hinward
  let D := {z : E × ℝ | (z.1, (0 : ℝ)) ∈ U} ∩ (univ ×ˢ Ioo (-ε) ε)
  have hD : IsOpen D := (hU.preimage (continuous_fst.prodMk continuous_const)).inter
    (isOpen_univ.prod isOpen_Ioo)
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have hpD : (p, (0 : ℝ)) ∈ D := ⟨hpU, mem_univ _, h0⟩
  let f : E × ℝ → E × ℝ := fun z ↦ Φ ((z.1, 0), z.2)
  have hmap : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ ((z.1, (0 : ℝ)), z.2)) D :=
    (contDiffOn_fst.prodMk contDiffOn_const).prodMk contDiffOn_snd
  have hf : ContDiffOn ℝ ∞ f D :=
    hΦ.comp hmap (fun z hz ↦ ⟨hz.1, hz.2.2⟩)
  have hfzero : ∀ x, (x, 0) ∈ D → f (x, 0) = (x, 0) :=
    fun x hx ↦ hzero (x, 0) hx.1
  have hd : HasDerivAt (fun t ↦ f (p, t)) (v (p, 0)) 0 := by
    have h := (hflow (p, 0) hpU le_rfl 0 ⟨le_rfl, hε⟩).2.2
    rw [hzero (p, 0) hpU] at h
    exact h
  obtain ⟨e, hpe, heD, he, heinv, heq⟩ := exists_localInverse_of_transverse_zeroSlice
    hf hD hpD hfzero (by rw [hd.deriv]; exact ne_of_gt hinward)
  have hnonneg : ∀ z ∈ e.source, 0 ≤ (e z).2 ↔ 0 ≤ z.2 := by
    intro z hz
    have hDz : z ∈ D := heD hz
    have h := (hmono (z.1, 0) hDz.1).le_iff_le h0 hDz.2.2
    rw [hzero (z.1, 0) hDz.1] at h
    rw [heq z]
    change 0 ≤ (Φ ((z.1, 0), z.2)).2 ↔ 0 ≤ z.2
    exact h
  have hezero : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0 := by
    intro z hz
    have hDz : z ∈ D := heD hz
    constructor
    · intro hez
      have h : (Φ ((z.1, 0), z.2)).2 = (Φ ((z.1, 0), 0)).2 := by
        rw [hzero (z.1, 0) hDz.1]
        change (f z).2 = (0 : ℝ)
        rw [← heq]
        exact hez
      exact (hmono (z.1, 0) hDz.1).injOn hDz.2.2 h0 h
    · intro hzr
      rw [heq]
      change (Φ ((z.1, 0), z.2)).2 = 0
      rw [hzr, hzero _ hDz.1]
  refine ⟨e, hpe, he, heinv, ?_, hnonneg, hezero, ?_⟩
  · intro x hx
    exact (heq _).trans (hfzero x (heD hx))
  · intro z hz hzr
    have hDz : z ∈ D := heD hz
    have h := hflow (z.1, 0) hDz.1 le_rfl z.2 ⟨hzr, hDz.2.2.2⟩
    refine ⟨?_, ?_⟩
    · rw [heq]
      change Φ ((z.1, 0), z.2) ∈ V ×ˢ Icc 0 ρ
      exact h.1
    · simpa only [heq, f] using h.2.2

end DifferentialGeometry.Analysis
