module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

namespace DifferentialGeometry

open Bundle Set Manifold
open scoped Manifold ContDiff Bundle Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

omit [FiniteDimensional ℝ E] in
private theorem exists_local_section_eq_neg_one
    [ContMDiffVectorBundle (↑(⊤ : ℕ∞) : WithTop ℕ∞) F V I]
    (φ : ∀ x, V x →L[ℝ] ℝ)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => (⟨x, φ x⟩ : TotalSpace (F →L[ℝ] ℝ) (fun x => V x →L[ℝ] ℝ))))
    {x₀ : M} (hx₀ : φ x₀ ≠ 0) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ W : ∀ x, V x,
      (∀ x ∈ U, φ x (W x) = -1) ∧
      ContMDiffOn I (I.prod 𝓘(ℝ, F)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x => (⟨x, W x⟩ : TotalSpace F V)) U := by
  classical
  let e := trivializationAt F V x₀
  let b := Module.finBasis ℝ F
  have hxbase : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hex : ∃ i, φ x₀ (e.localFrame b i x₀) ≠ 0 := by
    by_contra h
    push Not at h
    have hφzero : φ x₀ = 0 := by
      let L : V x₀ →ₗ[ℝ] ℝ := (φ x₀).toLinearMap
      let E : F →ₗ[ℝ] V x₀ := (e.linearEquivAt ℝ x₀ hxbase).symm.toLinearMap
      let ψ : F →ₗ[ℝ] ℝ := L.comp E
      have hψ : ψ = 0 := by
        apply b.ext
        intro i
        have hlocal : e.localFrame b i x₀ = (e.linearEquivAt ℝ x₀ hxbase).symm (b i) := by
          rw [e.localFrame_apply_of_mem_baseSet (i := i) b hxbase]
          rfl
        simpa [ψ, L, E, hlocal] using h i
      apply ContinuousLinearMap.ext
      intro v
      have hv : ψ ((e.linearEquivAt ℝ x₀ hxbase) v) = 0 := by
        rw [hψ]
        rfl
      calc
        φ x₀ v = φ x₀ ((e.linearEquivAt ℝ x₀ hxbase).symm ((e.linearEquivAt ℝ x₀ hxbase) v)) := by
          rw [LinearEquiv.symm_apply_apply]
        _ = 0 := by simpa [ψ, L, E] using hv
    exact hx₀ hφzero
  rcases hex with ⟨i, hi⟩
  let a : M → ℝ := fun x => φ x (e.localFrame b i x)
  have haAt : ∀ x ∈ e.baseSet, ContMDiffAt I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) a x := by
    intro x hx
    have hframe : ContMDiffAt I (I.prod 𝓘(ℝ, F)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y => (⟨y, e.localFrame b i y⟩ : TotalSpace F V)) x :=
      (e.contMDiffOn_localFrame_baseSet (I := I) (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) b i).contMDiffAt
        (e.open_baseSet.mem_nhds hx)
    have htotal := ContMDiffAt.clm_bundle_apply
      (F₂ := ℝ) (E₂ := fun _ : M => ℝ) (b := id) (v := e.localFrame b i) (ϕ := φ)
      (hφ x) hframe
    simpa [a] using (contMDiffAt_totalSpace.mp htotal).2
  let U : Set M := e.baseSet ∩ {x | a x ≠ 0}
  have hUopen : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact Filter.inter_mem (e.open_baseSet.mem_nhds hx.1)
      ((haAt x hx.1).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hx.2))
  have hxU : x₀ ∈ U := ⟨hxbase, hi⟩
  let W : ∀ x, V x := fun x => (-(a x)⁻¹ : ℝ) • e.localFrame b i x
  refine ⟨U, hUopen, hxU, W, ?_, ?_⟩
  · intro x hx
    calc
      φ x (W x) = (-(a x)⁻¹ : ℝ) * φ x (e.localFrame b i x) := by
        simp [W, map_smul, smul_eq_mul]
      _ = (-(a x)⁻¹ : ℝ) * a x := rfl
      _ = -1 := by
        have h : (a x)⁻¹ * a x = 1 := inv_mul_cancel₀ hx.2
        calc
          -(a x)⁻¹ * a x = -((a x)⁻¹ * a x) := by ring
          _ = -1 := by rw [h]
  · have hframeU : ContMDiffOn I (I.prod 𝓘(ℝ, F)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x => (⟨x, e.localFrame b i x⟩ : TotalSpace F V)) U :=
      (e.contMDiffOn_localFrame_baseSet (I := I) (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) b i).mono
        (by intro x hx; exact hx.1)
    have hinvU : ContMDiffOn I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x => (a x)⁻¹) U := by
      intro x hx
      exact ((haAt x hx.1).inv₀ hx.2).contMDiffWithinAt
    simpa [W] using hinvU.neg.smul_section hframeU

omit [FiniteDimensional ℝ F] in
theorem exists_compactly_supported_section_eq_neg_one_of_local
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
    [ContMDiffVectorBundle (↑(⊤ : ℕ∞) : WithTop ℕ∞) F V I]
    (φ : ∀ x, V x →L[ℝ] ℝ)
    {K : Set M} (hK : IsCompact K)
    (hloc : ∀ x₀ ∈ K, ∃ U : Set M, x₀ ∈ U ∧ IsOpen U ∧ ∃ W : ∀ x, V x,
      ContMDiffOn I (I.prod 𝓘(ℝ, F)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x => (⟨x, W x⟩ : TotalSpace F V)) U ∧ ∀ x ∈ U, φ x (W x) = -1) :
    ∃ σ : ∀ x, V x,
      ContMDiff I (I.prod 𝓘(ℝ, F)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x => (⟨x, σ x⟩ : TotalSpace F V)) ∧
      IsCompact (closure {x : M | σ x ≠ 0}) ∧
      (∀ x ∈ K, φ x (σ x) = -1) ∧
      ∀ x, -1 ≤ φ x (σ x) ∧ φ x (σ x) ≤ 0 := by
  classical
  let t : ∀ x, Set (V x) := fun x =>
    if x ∈ K then {v | φ x v = -1} else {v | -1 ≤ φ x v ∧ φ x v ≤ 0}
  have ht_conv : ∀ x, Convex ℝ (t x) := by
    intro x
    by_cases hx : x ∈ K
    · simp only [t, hx, ite_true]
      exact convex_hyperplane ⟨fun a b => by simp, fun c a => by simp⟩ (-1)
    · simp only [t, hx, ite_false]
      rw [show {v : V x | -1 ≤ φ x v ∧ φ x v ≤ 0} = (fun v => φ x v) ⁻¹' Set.Icc (-1) 0 by
        ext v
        rfl]
      exact (convex_Icc (-1 : ℝ) 0).is_linear_preimage ⟨fun a b => by simp, fun c a => by simp⟩
  have hloc_t : ∀ x₀ : M, ∃ U ∈ nhds x₀, ∃ W : ∀ x, V x,
      ContMDiffOn I (I.prod 𝓘(ℝ, F)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x => (⟨x, W x⟩ : TotalSpace F V)) U ∧ ∀ x ∈ U, W x ∈ t x := by
    intro x₀
    by_cases hxK : x₀ ∈ K
    · rcases hloc x₀ hxK with ⟨U, hxU, hUopen, W, hWsm, hWphi⟩
      refine ⟨U, hUopen.mem_nhds hxU, W, hWsm, ?_⟩
      intro x hx
      by_cases hxK' : x ∈ K
      · simp [t, hxK', hWphi x hx]
      · simp [t, hxK', hWphi x hx]
    · refine ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hxK, fun _ => 0, ?_, ?_⟩
      · exact (Bundle.contMDiff_zeroSection ℝ V).contMDiffOn
      · intro x hx
        have hxK' : x ∉ K := hx
        simp [t, hxK']
  rcases exists_contMDiffSection_forall_mem_convex_of_local
    (I := I) (V := V) (t := t) (n := (⊤ : ℕ∞)) ht_conv hloc_t with
    ⟨s, hs_mem⟩
  have hlocH : LocallyCompactSpace H := I.locallyCompactSpace
  let _ := hlocH
  have hlocM : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ := hlocM
  have hnormal : NormalSpace M := inferInstance
  let _ := hnormal
  rcases exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K) with
    ⟨W₀, hW₀open, hKW₀, hW₀cl, hW₀compact⟩
  have hKint : K ⊆ interior W₀ := by
    simpa [hW₀open.interior_eq] using hKW₀
  rcases exists_contMDiffMap_one_nhds_of_subset_interior (I := I)
      (n := (⊤ : ℕ∞)) hK.isClosed hKint with
    ⟨χ, hχone, hχzero, hχIcc⟩
  let σ : ∀ x, V x := fun x => (χ x : ℝ) • s x
  have hχsm : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) (χ : M → ℝ) := χ.contMDiff
  have hσsm : ContMDiff I (I.prod 𝓘(ℝ, F)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => (⟨x, σ x⟩ : TotalSpace F V)) := by
    simpa [σ] using hχsm.smul_section s.contMDiff
  have hχsupp : tsupport (χ : M → ℝ) ⊆ closure W₀ := by
    apply closure_mono
    intro x hx
    by_contra hxW
    exact hx (by simpa [Function.support] using hχzero x hxW)
  have hχcompact : IsCompact (tsupport (χ : M → ℝ)) :=
    hW₀compact.of_isClosed_subset (isClosed_tsupport _) hχsupp
  have hσsupp : closure {x : M | σ x ≠ 0} ⊆ tsupport (χ : M → ℝ) := by
    apply closure_mono
    intro x hx
    by_contra hxχ
    have hχx0 : χ x = 0 := by
      by_contra hne
      exact hxχ (by simpa [Function.support] using hne)
    exact hx (by simp [σ, hχx0])
  have hσcompact : IsCompact (closure {x : M | σ x ≠ 0}) :=
    hχcompact.of_isClosed_subset isClosed_closure hσsupp
  refine ⟨σ, hσsm, hσcompact, ?_, ?_⟩
  · intro x hx
    have hχx : χ x = 1 := hχone.self_of_nhdsSet x hx
    have hsx : s x ∈ t x := hs_mem x
    have hval : φ x (s x) = -1 := by
      simpa [t, hx] using hsx
    calc
      φ x (σ x) = χ x * φ x (s x) := by simp [σ, map_smul, smul_eq_mul]
      _ = -1 := by rw [hχx, hval]; norm_num
  · intro x
    have hχx := hχIcc x
    have hsx : s x ∈ t x := hs_mem x
    have hband : -1 ≤ φ x (s x) ∧ φ x (s x) ≤ 0 := by
      by_cases hxK : x ∈ K
      · have hval : φ x (s x) = -1 := by simpa [t, hxK] using hsx
        rw [hval]
        norm_num
      · simpa [t, hxK] using hsx
    have hσval : φ x (σ x) = χ x * φ x (s x) := by simp [σ, map_smul, smul_eq_mul]
    rw [hσval]
    constructor
    · have h1 : χ x * (-1 : ℝ) ≤ χ x * φ x (s x) :=
        mul_le_mul_of_nonneg_left hband.1 hχx.1
      have h2 : -1 ≤ χ x * (-1 : ℝ) := by nlinarith [hχx.2]
      linarith
    · exact mul_nonpos_of_nonneg_of_nonpos hχx.1 hband.2

theorem exists_compactly_supported_section_eq_neg_one_of_nonzero_covector_family
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
    [ContMDiffVectorBundle (↑(⊤ : ℕ∞) : WithTop ℕ∞) F V I]
    (φ : ∀ x, V x →L[ℝ] ℝ)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => (⟨x, φ x⟩ : TotalSpace (F →L[ℝ] ℝ) (fun x => V x →L[ℝ] ℝ))))
    {K : Set M} (hK : IsCompact K) (hne : ∀ x ∈ K, φ x ≠ 0) :
    ∃ σ : ∀ x, V x,
      ContMDiff I (I.prod 𝓘(ℝ, F)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x => (⟨x, σ x⟩ : TotalSpace F V)) ∧
      IsCompact (closure {x : M | σ x ≠ 0}) ∧
      (∀ x ∈ K, φ x (σ x) = -1) ∧
      ∀ x, -1 ≤ φ x (σ x) ∧ φ x (σ x) ≤ 0 := by
  refine exists_compactly_supported_section_eq_neg_one_of_local (I := I) (V := V) φ hK ?_
  intro x hx
  rcases exists_local_section_eq_neg_one (I := I) (V := V) φ hφ (hne x hx) with
    ⟨U, hUopen, hxU, W, hWphi, hWsm⟩
  exact ⟨U, hxU, hUopen, W, hWsm, hWphi⟩

end

end DifferentialGeometry
