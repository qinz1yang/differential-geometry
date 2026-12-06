module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

section

variable {d n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M]

private theorem exists_injOn_nhds_of_immersion {Φ : (Fin d → ℝ) → M} {W K : Set (Fin d → ℝ)}
    (hW : IsOpen W) (hΦ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I 1 Φ W) (hK : IsCompact K) (hKW : K ⊆ W)
    (himm : ∀ y ∈ K, Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I Φ y)) (hinj : InjOn Φ K) :
    ∃ U : Set (Fin d → ℝ), IsOpen U ∧ K ⊆ U ∧ U ⊆ W ∧ InjOn Φ U ∧
      ∀ y ∈ U, Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I Φ y) := by
  classical
  have hΦc : ContinuousOn Φ W := hΦ.continuousOn
  have hloc : ∀ y ∈ K, ∃ V : Set (Fin d → ℝ), IsOpen V ∧ y ∈ V ∧ V ⊆ W ∧ InjOn Φ V ∧
      ∀ z ∈ V, Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I Φ z) := by
    intro y hy
    set e := extChartAt I (Φ y) with he_def
    set W₁ := W ∩ Φ ⁻¹' e.source with hW₁
    have hW₁o : IsOpen W₁ := hΦc.isOpen_inter_preimage hW (isOpen_extChartAt_source _)
    have hyW₁ : y ∈ W₁ := ⟨hKW hy, mem_extChartAt_source _⟩
    have hg : ContDiffOn ℝ 1 (e ∘ Φ) W₁ := by
      have hsrc : e.source = (chartAt H (Φ y)).source := extChartAt_source I (Φ y)
      have h1 : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → ℝ) 1 (e ∘ Φ) W₁ :=
        ((contMDiffOn_extChartAt (I := I) (x := Φ y) (n := ∞)).of_le (by norm_num)).comp
          (hΦ.mono inter_subset_left) (fun z hz => by rw [← hsrc]; exact hz.2)
      exact contMDiffOn_iff_contDiffOn.mp h1
    have hiff : ∀ z ∈ W₁, Function.Injective (fderiv ℝ (e ∘ Φ) z) ↔
        Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I Φ z) := by
      intro z hz
      have hsrc : Φ z ∈ (chartAt H (Φ y)).source := by
        rw [← extChartAt_source I (Φ y)]; exact hz.2
      have hdiff : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I Φ z :=
        (hΦ.mdifferentiableOn one_ne_zero).mdifferentiableAt (hW.mem_nhds hz.1)
      have hcomp : fderiv ℝ (e ∘ Φ) z =
          (mfderiv I 𝓘(ℝ, Fin n → ℝ) e (Φ z)).comp (mfderiv 𝓘(ℝ, Fin d → ℝ) I Φ z) := by
        have hc := mfderiv_comp z (mdifferentiableAt_extChartAt hsrc) hdiff
        rw [mfderiv_eq_fderiv] at hc
        apply ContinuousLinearMap.ext
        intro v
        exact DFunLike.congr_fun hc v
      obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := I) (x := Φ y) hz.2
      rw [hcomp, ← hL]
      constructor
      · intro h a b hab
        apply h
        change L (mfderiv 𝓘(ℝ, Fin d → ℝ) I Φ z a) = L (mfderiv 𝓘(ℝ, Fin d → ℝ) I Φ z b)
        rw [hab]
      · intro h a b hab
        exact h (L.injective hab)
    have hinjy : Function.Injective (fderiv ℝ (e ∘ Φ) y) := (hiff y hyW₁).mpr (himm y hy)
    have hcd : ContDiffAt ℝ 1 (e ∘ Φ) y := hg.contDiffAt (hW₁o.mem_nhds hyW₁)
    have hstrict : HasStrictFDerivAt (e ∘ Φ) (fderiv ℝ (e ∘ Φ) y) y :=
      hcd.hasStrictFDerivAt_fderiv one_ne_zero
    obtain ⟨A, hA0, hA⟩ :=
      ((fderiv ℝ (e ∘ Φ) y : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ))).injective_iff_antilipschitz.mp hinjy
    obtain ⟨s, hs, hsapprox⟩ :=
      hstrict.approximates_deriv_on_nhds (c := (2 * A)⁻¹) (Or.inr (by positivity))
    have hopen : (fderiv ℝ (e ∘ Φ)) ⁻¹' {L | Function.Injective L} ∈ 𝓝 y :=
      (hcd.continuousAt_fderiv one_ne_zero).preimage_mem_nhds
        (ContinuousLinearMap.isOpen_injective.mem_nhds hinjy)
    have hmem : s ∩ (fderiv ℝ (e ∘ Φ)) ⁻¹' {L | Function.Injective L} ∩ W₁ ∈ 𝓝 y :=
      inter_mem (inter_mem hs hopen) (hW₁o.mem_nhds hyW₁)
    obtain ⟨V, hVsub, hVo, hyV⟩ := mem_nhds_iff.mp hmem
    refine ⟨V, hVo, hyV, fun z hz => (hVsub hz).2.1, ?_, ?_⟩
    · intro a ha b hb hab
      have ha' := hVsub ha
      have hb' := hVsub hb
      have happ := hsapprox a ha'.1.1 b hb'.1.1
      have hgab : (e ∘ Φ) a = (e ∘ Φ) b := by simp [Function.comp, hab]
      rw [hgab, sub_self, zero_sub, norm_neg] at happ
      have hbd : ‖a - b‖ ≤ (A : ℝ) * ‖fderiv ℝ (e ∘ Φ) y (a - b)‖ :=
        ZeroHomClass.bound_of_antilipschitz _ hA (a - b)
      have hA0' : (0 : ℝ) < A := by exact_mod_cast hA0
      have hc : (((2 * A)⁻¹ : NNReal) : ℝ) = (2 * (A : ℝ))⁻¹ := by push_cast; ring
      rw [hc] at happ
      have h2 : ‖a - b‖ ≤ ‖a - b‖ / 2 := by
        calc ‖a - b‖ ≤ (A : ℝ) * ‖fderiv ℝ (e ∘ Φ) y (a - b)‖ := hbd
          _ ≤ (A : ℝ) * ((2 * (A : ℝ))⁻¹ * ‖a - b‖) := by gcongr
          _ = ‖a - b‖ / 2 := by field_simp
      have h3 : ‖a - b‖ = 0 := le_antisymm (by linarith [norm_nonneg (a - b)]) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp h3)
    · intro z hz
      exact (hiff z (hVsub hz).2).mp (hVsub hz).1.2
  choose! V hVo hyV hVW hVinj hVder using hloc
  set N : Set ((Fin d → ℝ) × (Fin d → ℝ)) := (⋃ y ∈ K, V y ×ˢ V y) ∪
    (W ×ˢ W ∩ (fun p : (Fin d → ℝ) × (Fin d → ℝ) => (Φ p.1, Φ p.2)) ⁻¹' (Set.diagonal M)ᶜ)
    with hN
  have hNo : IsOpen N := by
    refine (isOpen_biUnion fun y hy => (hVo y hy).prod (hVo y hy)).union ?_
    refine ContinuousOn.isOpen_inter_preimage ?_ (hW.prod hW) isClosed_diagonal.isOpen_compl
    exact (hΦc.comp continuousOn_fst Set.mapsTo_fst_prod).prodMk
      (hΦc.comp continuousOn_snd (fun p hp => hp.2))
  have hKN : K ×ˢ K ⊆ N := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    by_cases hab : Φ a = Φ b
    · have : a = b := hinj ha hb hab
      subst this
      exact Or.inl (mem_biUnion ha ⟨hyV a ha, hyV a ha⟩)
    · exact Or.inr ⟨⟨hKW ha, hKW hb⟩, hab⟩
  obtain ⟨u, v, huo, hvo, hKu, hKv, huv⟩ := generalized_tube_lemma hK hK hNo hKN
  refine ⟨u ∩ v ∩ ⋃ y ∈ K, V y, (huo.inter hvo).inter (isOpen_biUnion fun y hy => hVo y hy),
    fun y hy => ⟨⟨hKu hy, hKv hy⟩, mem_biUnion hy (hyV y hy)⟩, ?_, ?_, ?_⟩
  · rintro z ⟨-, hz⟩
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz
    exact hVW y hy hzy
  · intro a ha b hb hab
    rcases huv (mk_mem_prod ha.1.1 hb.1.2) with h | h
    · obtain ⟨y, hy, hay, hby⟩ := mem_iUnion₂.mp h
      exact hVinj y hy hay hby hab
    · exact absurd hab h.2
  · rintro z ⟨-, hz⟩
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz
    exact hVder y hy z hzy


def IsLocalEmbeddingOn (I : ModelWithCorners ℝ (Fin n → ℝ) H)
    (ψ : (Fin d → ℝ) → M) (U : Set (Fin d → ℝ)) : Prop :=
  ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I ∞ ψ U ∧
    InjOn ψ U ∧ ∀ y ∈ U, Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I ψ y)

theorem exists_localEmbedding_of_union
    {A B : Set (Fin d → ℝ)} (hA : IsOpen A) (hB : IsOpen B)
    {ψA ψB : (Fin d → ℝ) → M}
    (hAemb : IsLocalEmbeddingOn I ψA A) (hBemb : IsLocalEmbeddingOn I ψB B)
    (hagree : EqOn ψA ψB (A ∩ B))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKAB : K ⊆ A ∪ B)
    (hsep : ∀ y ∈ K ∩ A, ∀ y' ∈ K ∩ B, ψA y = ψB y' → y = y') :
    ∃ (U : Set (Fin d → ℝ)) (ψ : (Fin d → ℝ) → M),
      IsOpen U ∧ K ⊆ U ∧ IsLocalEmbeddingOn I ψ U ∧
        EqOn ψ ψA (U ∩ A) ∧ EqOn ψ ψB (U ∩ B) := by
  classical
  let ψ₀ : (Fin d → ℝ) → M := fun y => if y ∈ A then ψA y else ψB y
  have hψ₀A : EqOn ψ₀ ψA A := by
    intro y hy
    simp [ψ₀, hy]
  have hψ₀B : EqOn ψ₀ ψB B := by
    intro y hy
    by_cases hyA : y ∈ A
    · simp [ψ₀, hyA, hagree ⟨hyA, hy⟩]
    · simp [ψ₀, hyA]
  have hW : IsOpen (A ∪ B) := hA.union hB
  have hsmooth : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I ∞ ψ₀ (A ∪ B) := by
    intro y hy
    rcases hy with hyA | hyB
    · have hev : ψ₀ =ᶠ[𝓝 y] ψA := by
        filter_upwards [hA.mem_nhds hyA] with z hz
        simp [ψ₀, hz]
      exact ((hAemb.1.contMDiffAt (hA.mem_nhds hyA)).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hev : ψ₀ =ᶠ[𝓝 y] ψB := by
        filter_upwards [hB.mem_nhds hyB] with z hz
        by_cases hzA : z ∈ A
        · simp [ψ₀, hzA, hagree ⟨hzA, hz⟩]
        · simp [ψ₀, hzA]
      exact ((hBemb.1.contMDiffAt (hB.mem_nhds hyB)).congr_of_eventuallyEq hev).contMDiffWithinAt
  have himm : ∀ y ∈ A ∪ B, Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I ψ₀ y) := by
    intro y hy
    rcases hy with hyA | hyB
    · have hev : ψ₀ =ᶠ[𝓝 y] ψA := by
        filter_upwards [hA.mem_nhds hyA] with z hz
        simp [ψ₀, hz]
      rw [hev.mfderiv_eq]
      exact hAemb.2.2 y hyA
    · have hev : ψ₀ =ᶠ[𝓝 y] ψB := by
        filter_upwards [hB.mem_nhds hyB] with z hz
        by_cases hzA : z ∈ A
        · simp [ψ₀, hzA, hagree ⟨hzA, hz⟩]
        · simp [ψ₀, hzA]
      rw [hev.mfderiv_eq]
      exact hBemb.2.2 y hyB
  have hinjK : InjOn ψ₀ K := by
    intro y hy y' hy' h
    by_cases hyA : y ∈ A <;> by_cases hy'A : y' ∈ A
    · rw [hψ₀A hyA, hψ₀A hy'A] at h
      exact hAemb.2.1 hyA hy'A h
    · have hy'B : y' ∈ B := (hKAB hy').resolve_left hy'A
      rw [hψ₀A hyA, hψ₀B hy'B] at h
      exact hsep y ⟨hy, hyA⟩ y' ⟨hy', hy'B⟩ h
    · have hyB : y ∈ B := (hKAB hy).resolve_left hyA
      rw [hψ₀B hyB, hψ₀A hy'A] at h
      exact (hsep y' ⟨hy', hy'A⟩ y ⟨hy, hyB⟩ h.symm).symm
    · have hyB : y ∈ B := (hKAB hy).resolve_left hyA
      have hy'B : y' ∈ B := (hKAB hy').resolve_left hy'A
      rw [hψ₀B hyB, hψ₀B hy'B] at h
      exact hBemb.2.1 hyB hy'B h
  obtain ⟨U, hUo, hKU, hUW, hUinj, hUimm⟩ := exists_injOn_nhds_of_immersion hW
    (hsmooth.of_le (by norm_num)) hK hKAB (fun y hy => himm y (hKAB hy)) hinjK
  refine ⟨U, ψ₀, hUo, hKU, ⟨hsmooth.mono hUW, hUinj, hUimm⟩, ?_, ?_⟩
  · intro y hy
    exact hψ₀A hy.2
  · intro y hy
    exact hψ₀B hy.2

end

end DifferentialGeometry.Topology
