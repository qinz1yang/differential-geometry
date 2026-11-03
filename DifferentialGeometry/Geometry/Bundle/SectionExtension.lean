module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.LocalInverse

@[expose] public section

set_option autoImplicit false

open Set Filter Function

open scoped _root_.Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Bundle

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

theorem exists_local_section_extension_along_annulus {A : ℝ → ℝ → M}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry A)) (hper : ∀ θ s, A (θ + 1) s = A θ s)
    (hinj : ∀ θ θ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, A θ s = A θ' s' →
      s = s' ∧ ∃ k : ℤ, θ' = θ + k)
    (hrank : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I (fun θ' => A θ' s) θ (1 : ℝ) : Fin n → ℝ),
        (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') s (1 : ℝ) : Fin n → ℝ)])
    {W₀ : ℝ → ℝ → (Fin n → ℝ)}
    (hW₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun z : ℝ × ℝ => (⟨A z.1 z.2, W₀ z.1 z.2⟩ : TangentBundle I M)))
    (hW₀per : ∀ θ s, W₀ (θ + 1) s = W₀ θ s) {θ₀ s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ U : Set M, IsOpen U ∧ A θ₀ s₀ ∈ U ∧ ∃ W : (x : M) → TangentSpace I x,
      ContMDiffOn I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (fun x => (⟨x, W x⟩ : TangentBundle I M)) U ∧
      ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, A θ s ∈ U → W (A θ s) = W₀ θ s := by
  obtain ⟨U, hUo, hxU, Θ, hΘ, hΘA⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_local_param_retraction_periodic
      (I := I) hA hper hinj hrank (θ₀ := θ₀) hs₀
  have hAk : ∀ (k : ℤ) θ s, A (θ + k) s = A θ s := by
    intro k θ s
    have hP : Function.Periodic (fun θ' => A θ' s) 1 := fun θ' => hper θ' s
    simpa using (hP.int_mul k) θ
  have hWk : ∀ (k : ℤ) θ s, W₀ (θ + k) s = W₀ θ s := by
    intro k θ s
    have hP : Function.Periodic (fun θ' => W₀ θ' s) 1 := fun θ' => hW₀per θ' s
    simpa using (hP.int_mul k) θ
  set x₁ : M := A θ₀ s₀ with hx₁
  let e := trivializationAt (Fin n → ℝ) (TangentSpace I) x₁
  let F : ℝ × ℝ → TangentBundle I M := fun z => ⟨A z.1 z.2, W₀ z.1 z.2⟩
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ F := hW₀
  have hFΘ : ContMDiffOn I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => F (Θ x)) U :=
    hF.comp_contMDiffOn hΘ
  have hAΘc : ContinuousOn (fun x => A (Θ x).1 (Θ x).2) U :=
    hA.continuous.comp_continuousOn hΘ.continuousOn
  set U' : Set M := U ∩ e.baseSet ∩ ((fun x => A (Θ x).1 (Θ x).2) ⁻¹' e.baseSet) with hU'
  have hU'o : IsOpen U' := by
    have h1 := hAΘc.isOpen_inter_preimage hUo e.open_baseSet
    have : U' = (U ∩ (fun x => A (Θ x).1 (Θ x).2) ⁻¹' e.baseSet) ∩ e.baseSet := by
      rw [hU']; ext x; simp only [mem_inter_iff, mem_preimage]; tauto
    rw [this]; exact h1.inter e.open_baseSet
  have hx₁b : x₁ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₁
  have hx₁U' : x₁ ∈ U' := by
    refine ⟨⟨hxU, hx₁b⟩, ?_⟩
    obtain ⟨k, hk⟩ := hΘA θ₀ s₀ hs₀ hxU
    simp only [mem_preimage]
    rw [hk]
    simp only
    rw [hAk]
    exact hx₁b
  let g : M → (Fin n → ℝ) := fun x => (e (F (Θ x))).2
  have hg : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ g U' := by
    have hmaps : MapsTo (fun x => F (Θ x)) U' e.source := by
      intro x hx
      rw [e.mem_source]
      exact hx.2
    exact ((e.contMDiffOn_iff hmaps).1 (hFΘ.mono (fun x hx => hx.1.1))).2
  refine ⟨U', hU'o, hx₁U', fun x => e.symm x (g x), ?_, ?_⟩
  · rw [e.contMDiffOn_section_iff hU'o (fun x hx => hx.1.2)]
    refine hg.congr ?_
    intro x hx
    rw [e.apply_mk_symm hx.1.2]
  · intro θ s hs hmem
    have hb : A θ s ∈ e.baseSet := hmem.1.2
    obtain ⟨k, hk⟩ := hΘA θ s hs hmem.1.1
    have hFeq : F (Θ (A θ s)) = ⟨A θ s, W₀ θ s⟩ := by
      simp only [F, hk, hWk]
      rw [hAk]
    change e.symm (A θ s) (e (F (Θ (A θ s)))).2 = W₀ θ s
    rw [hFeq]
    exact e.symm_apply_apply_mk hb (W₀ θ s)

omit [I.Boundaryless] in
theorem exists_compactly_supported_section_extension [SigmaCompactSpace M] {K : Set M}
    (hK : IsCompact K) {O : Set M} (hO : IsOpen O) (hKO : K ⊆ O)
    (U : K → Set M) (hUopen : ∀ x, IsOpen (U x)) (hxU : ∀ x, x.1 ∈ U x)
    (W : K → (x : M) → TangentSpace I x)
    (hW : ∀ x, ContMDiffOn I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun y : M => (⟨y, W x y⟩ : TangentBundle I M)) (U x))
    (hagree : ∀ x y, EqOn (W x) (W y) (U x ∩ U y ∩ K)) :
    ∃ W' : (x : M) → TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (fun x => (⟨x, W' x⟩ : TangentBundle I M)) ∧
      IsCompact (tsupport W') ∧ tsupport W' ⊆ O ∧
      ∀ x, EqOn W' (W x) (U x ∩ K) := by
  classical
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  rcases exists_open_between_and_isCompact_closure hK hO hKO
    with ⟨W₁, hW₁open, hKW₁, hW₁cl, hW₁compact⟩
  let U' : K → Set M := fun x => U x ∩ W₁
  have hU'mem : ∀ x : K, x.1 ∈ U' x := fun x => ⟨hxU x, hKW₁ x.2⟩
  have hU'open : ∀ x : K, IsOpen (U' x) := fun x => (hUopen x).inter hW₁open
  have hcov : K ⊆ ⋃ x : K, U' x := by
    intro y hy
    exact Set.mem_iUnion_of_mem ⟨y, hy⟩ (hU'mem ⟨y, hy⟩)
  rcases SmoothPartitionOfUnity.exists_isSubordinate (I := I) (s := K) (U := U')
    (hs := hK.isClosed) (ho := hU'open) (hU := hcov) with ⟨ρ, hρsub⟩
  let V : (x : M) → TangentSpace I x :=
    fun y => ∑ᶠ x : K, (ρ x y : ℝ) • (W x y : TangentSpace I y)
  have hρzero : ∀ (x : K) (y : M), y ∉ U' x → ρ x y = 0 := by
    intro x y hyU
    have hts' : y ∉ tsupport (ρ x) := fun h => hyU (hρsub x h)
    exact image_eq_zero_of_notMem_tsupport hts'
  have hfinSuppρ : ∀ y : M, Function.HasFiniteSupport (fun x : K => ρ x y) := by
    intro y
    have hlf : LocallyFinite (fun x : K => {z : M | ρ x z ≠ 0}) := ρ.locallyFinite
    rcases hlf y with ⟨N, hN, hfinN⟩
    have hsub : (Function.support fun x : K => ρ x y) ⊆
        {x : K | ((fun x : K => {z : M | ρ x z ≠ 0}) x ∩ N).Nonempty} := by
      intro x hx
      rw [Function.support] at hx
      exact ⟨y, ⟨hx, mem_of_mem_nhds hN⟩⟩
    exact Set.Finite.subset hfinN hsub
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · have hsummand : ∀ x : K, ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (fun y : M => (⟨y, ρ x y • W x y⟩ : TangentBundle I M)) := by
      intro x
      have hcoerce : (ρ x : M → ℝ) = (ρ x).1 := rfl
      have hρOn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (ρ x : M → ℝ) (U' x) := by
        have hc' : ContMDiffOn I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) (ρ x : M → ℝ) Set.univ := by
          simpa [hcoerce] using (ρ x).property.contMDiffOn
        exact (hc'.mono (subset_univ _)).of_le le_rfl
      exact (ContMDiffOn.smul_section_of_tsupport (u := U' x) hρOn (hU'open x) (hρsub x)
        ((hW x).mono (by intro y hy; exact hy.1)))
    have hfin : LocallyFinite (fun x : K => {y : M | ρ x y • W x y ≠ 0}) := by
      exact ρ.locallyFinite.subset (fun x => by
        intro y hy
        have hρy : ρ x y ≠ 0 := by
          intro hρ0
          apply hy
          simp [hρ0]
        exact hρy)
    simpa [V] using (ContMDiff.finsum_section_of_locallyFinite hfin hsummand)
  · have hmem : ∀ y, y ∈ Function.support V → y ∈ ⋃ x : K, tsupport (ρ x) := by
      intro y hy
      by_contra hnot
      have hy' : V y ≠ 0 := hy
      apply hy'
      have hall : ∀ x : K, (ρ x y : ℝ) • (W x y : TangentSpace I y) = 0 := by
        intro x
        by_contra hx
        apply hnot
        exact Set.mem_iUnion.mpr ⟨x, subset_closure (by
          intro hρ0
          apply hx
          simp [hρ0])⟩
      have hV0 : (∑ᶠ x : K, (ρ x y : ℝ) • (W x y : TangentSpace I y)) = 0 :=
        finsum_eq_zero_of_forall_eq_zero hall
      simpa [V] using hV0
    have hsupp₀ : Function.support V ⊆ W₁ := by
      intro y hy
      rcases Set.mem_iUnion.mp (hmem y hy) with ⟨x, hx⟩
      exact (hρsub x hx).2
    have hts : tsupport V ⊆ closure W₁ := closure_mono hsupp₀
    exact hW₁compact.of_isClosed_subset (isClosed_tsupport V) hts
  · have hsupp₀ : Function.support V ⊆ W₁ := by
      intro y hy
      by_contra hyW
      apply hy
      have hall : ∀ x : K, (ρ x y : ℝ) • (W x y : TangentSpace I y) = 0 := by
        intro x
        rw [hρzero x y (fun h => hyW h.2), zero_smul]
      exact finsum_eq_zero_of_forall_eq_zero hall
    exact (closure_mono hsupp₀).trans hW₁cl
  · intro x y hy
    have hyK : y ∈ K := hy.2
    have hterm : ∀ z : K, (ρ z y : ℝ) • W z y =
        (ρ z y : ℝ) • (show TangentSpace I y from W x y) := by
      intro z
      by_cases hyU : y ∈ U' z
      · have h2 : W z y = W x y :=
          hagree z x ⟨⟨hyU.1, hy.1⟩, hyK⟩
        rw [h2]
      · rw [hρzero z y hyU, zero_smul, zero_smul]
    have hs1 : (∑ᶠ z : K, ρ z y) = 1 := ρ.sum_eq_one hy.2
    change (∑ᶠ z : K, (ρ z y : ℝ) • W z y) = W x y
    rw [finsum_congr hterm, ← finsum_smul' (hfinSuppρ y), hs1, one_smul]


theorem exists_compactly_supported_section_extension_along_annulus [SigmaCompactSpace M] {A : ℝ → ℝ → M}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry A)) (hper : ∀ θ s, A (θ + 1) s = A θ s)
    (hinj : ∀ θ θ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, A θ s = A θ' s' →
      s = s' ∧ ∃ k : ℤ, θ' = θ + k)
    (hrank : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I (fun θ' => A θ' s) θ (1 : ℝ) : Fin n → ℝ),
        (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') s (1 : ℝ) : Fin n → ℝ)])
    {W₀ : ℝ → ℝ → (Fin n → ℝ)}
    (hW₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun z : ℝ × ℝ => (⟨A z.1 z.2, W₀ z.1 z.2⟩ : TangentBundle I M)))
    (hW₀per : ∀ θ s, W₀ (θ + 1) s = W₀ θ s) {O : Set M} (hO : IsOpen O)
    (hAO : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, A θ s ∈ O) :
    ∃ W : (x : M) → TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, W x⟩ : TangentBundle I M)) ∧
      IsCompact (tsupport W) ∧ tsupport W ⊆ O ∧ ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, W (A θ s) = W₀ θ s := by
  classical
  let K : Set M := uncurry A '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hKc : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image hA.continuous
  have hAK : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, A θ s ∈ K := by
    intro θ s hs
    have hperθ : Function.Periodic (fun θ' => A θ' s) 1 := fun θ' => hper θ' s
    have hfr : A (Int.fract θ) s = A θ s := by
      have h1 := hperθ.sub_int_mul_eq (x := θ) ⌊θ⌋
      rw [mul_one] at h1
      exact h1
    refine ⟨(Int.fract θ, s), ⟨⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩, hs⟩, ?_⟩
    simpa [uncurry] using hfr
  have hKO : K ⊆ O := by
    rintro _ ⟨⟨θ, s⟩, ⟨_, hs⟩, rfl⟩
    exact hAO θ s hs
  have hpts : ∀ x : K, ∃ U : Set M, x.1 ∈ U ∧ IsOpen U ∧ ∃ W : (x : M) → TangentSpace I x,
      ContMDiffOn I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (fun y : M => (⟨y, W y⟩ : TangentBundle I M)) U ∧
      ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, A θ s ∈ U → W (A θ s) = W₀ θ s := by
    rintro ⟨x, hx⟩
    obtain ⟨⟨θ₀, s₀⟩, ⟨_, hs₀⟩, rfl⟩ := hx
    obtain ⟨U, hUo, hxU, W, hW, hWA⟩ :=
      DifferentialGeometry.Bundle.exists_local_section_extension_along_annulus
        (θ₀ := θ₀) hA hper hinj hrank hW₀ hW₀per hs₀
    exact ⟨U, hxU, hUo, W, hW, hWA⟩
  choose U hUmem hUopen W hWsec hWA using hpts
  obtain ⟨W', hW', hW'c, hW'supp, hW'A⟩ :=
    DifferentialGeometry.Bundle.exists_compactly_supported_section_extension
      (K := K) hKc hO hKO U hUopen hUmem W hWsec (by
        intro x y z hz
        obtain ⟨⟨θ, s⟩, ⟨_, hs⟩, rfl⟩ := hz.2
        exact (hWA x θ s hs hz.1.1).trans (hWA y θ s hs hz.1.2).symm)
  refine ⟨W', hW', hW'c, hW'supp, ?_⟩
  intro θ s hs
  let x : K := ⟨A θ s, hAK θ s hs⟩
  have hxU : A θ s ∈ U x := by simpa [x] using hUmem x
  have h1 : W' (A θ s) = W x (A θ s) := hW'A x ⟨hxU, x.2⟩
  rw [h1, hWA x θ s hs hxU]
end

end DifferentialGeometry.Bundle
