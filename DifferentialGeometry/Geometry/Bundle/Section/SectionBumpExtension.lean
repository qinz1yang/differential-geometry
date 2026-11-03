module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace ContMDiffSection

open Bundle Set
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x : M, AddCommMonoid (V x)] [∀ x : M, Module ℝ (V x)]
  [∀ x : M, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω}

private lemma contMDiffOn_smul_section
    {f : M → ℝ} {s : (x : M) → V x} {u : Set M}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) n f u)
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun x => (⟨x, s x⟩ : TotalSpace F V)) u) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun x => (⟨x, f x • s x⟩ : TotalSpace F V)) u := by
  intro x₀ hx₀
  have hs' := hs x₀ hx₀
  rw [Bundle.contMDiffWithinAt_section] at hs' ⊢
  set e := trivializationAt F V x₀
  refine ((hf x₀ hx₀).smul hs').congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀))] with x hx
    exact (e.linear ℝ hx).2 (f x) (s x)
  · exact (e.linear ℝ (mem_baseSet_trivializationAt F V x₀)).2 (f x₀) (s x₀)

theorem exists_eq_smul_on_open_of_tsupport_subset
    (U : Set M) (hU : IsOpen U) (A : (x : M) → V x)
    (hA : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun x : M => (⟨x, A x⟩ : TotalSpace F V)) U)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) n χ) (hsupp : tsupport χ ⊆ U) :
    ∃ B : (x : M) → V x,
      ContMDiff I (I.prod 𝓘(ℝ, F)) n
        (fun x : M => (⟨x, B x⟩ : TotalSpace F V)) ∧
      (∀ (x : M) (_hx : x ∈ U), B x = χ x • A x) ∧
      (∀ x : M, x ∉ U → B x = 0) := by
  classical
  have hsm : ContMDiff I (I.prod 𝓘(ℝ, F)) n
      (fun x : M => (⟨x, χ x • A x⟩ : TotalSpace F V)) := by
    have hon : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
        (fun x : M => (⟨x, χ x • A x⟩ : TotalSpace F V)) U :=
      contMDiffOn_smul_section hχ.contMDiffOn hA
    have hzero : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
        (fun x : M => (⟨x, χ x • A x⟩ : TotalSpace F V)) (tsupport χ)ᶜ := by
      refine (contMDiff_zeroSection (𝕜 := ℝ) (F := F) (E := V)).contMDiffOn.congr ?_
      intro x hx
      change (⟨x, χ x • A x⟩ : TotalSpace F V) = (⟨x, (0 : V x)⟩ : TotalSpace F V)
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    exact contMDiff_of_contMDiffOn_union_of_isOpen hon hzero
      (Set.compl_subset_iff_union.mp (Set.compl_subset_compl.mpr hsupp)) hU
      (isClosed_tsupport χ).isOpen_compl
  refine ⟨fun x => χ x • A x, hsm, fun x _ => rfl, ?_⟩
  · intro x hx
    have hx' : x ∉ tsupport χ := fun h => hx (hsupp h)
    change χ x • A x = 0
    rw [image_eq_zero_of_notMem_tsupport hx', zero_smul]

omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
theorem contMDiffOn_pullback_section_iff
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    (f : C^n⟮IB, B; I, M⟯) (s : (b : B) → V (f b)) (u : Set B) :
    ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n
      (fun b : B => (⟨b, s b⟩ : TotalSpace F (f *ᵖ V))) u ↔
    ContMDiffOn IB (I.prod 𝓘(ℝ, F)) n
      (fun b : B => (⟨f b, s b⟩ : TotalSpace F V)) u := by
  constructor
  · intro h b hb
    have hpoint := h b hb
    rw [Bundle.contMDiffWithinAt_totalSpace] at hpoint ⊢
    obtain ⟨-, hfib⟩ := hpoint
    refine ⟨(f.contMDiff b).contMDiffWithinAt, ?_⟩
    refine hfib.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_) ?_
    · intro x
      change (trivializationAt F (f *ᵖ V) b
        (⟨x, s x⟩ : TotalSpace F (f *ᵖ V))).2 =
        (trivializationAt F V (f b) (⟨f x, s x⟩ : TotalSpace F V)).2
      rfl
    · rfl
  · intro h b hb
    have hpoint := h b hb
    rw [Bundle.contMDiffWithinAt_totalSpace] at hpoint ⊢
    obtain ⟨-, hfib⟩ := hpoint
    refine ⟨contMDiffWithinAt_id, ?_⟩
    refine hfib.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_) ?_
    · intro x
      change (trivializationAt F V (f b) (⟨f x, s x⟩ : TotalSpace F V)).2 =
        (trivializationAt F (f *ᵖ V) b
          (⟨x, s x⟩ : TotalSpace F (f *ᵖ V))).2
      rfl
    · rfl

end ContMDiffSection
