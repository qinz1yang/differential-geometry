module

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

@[expose] public section

noncomputable section

open Bundle Filter Function Set

open scoped ContDiff Manifold Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]

theorem exists_smoothBumpFunction_contMDiffSection_eq_smul {ι : Type*} [Finite ι] {p : M}
    (U : ι → Set M) (hU : ∀ i, U i ∈ 𝓝 p) (s : ι → ∀ x, V x)
    (hs : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (s i)) (U i)) :
    ∃ χ : SmoothBumpFunction I p, tsupport (χ : M → ℝ) ⊆ ⋂ i, U i ∧
      ∃ S : ι → Cₛ^∞⟮I; F, V⟯,
        (∀ i x, x ∈ U i → S i x = χ x • s i x) ∧
        (∀ i x, x ∉ U i → S i x = 0) ∧
        (∀ᶠ x in 𝓝 p, ∀ i, S i x = s i x) := by
  classical
  let u : Set M := interior (⋂ i, U i)
  have hInter : (⋂ i, U i) ∈ 𝓝 p := Filter.iInter_mem.mpr hU
  have hu_mem : u ∈ 𝓝 p :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hInter)
  have hu_sub : u ⊆ ⋂ i, U i := interior_subset
  obtain ⟨χ, hχ_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (c := p) hu_mem).ex_mem
  let T : ∀ i, ∀ x, V x := fun i x => if h : x ∈ U i then s i x else 0
  have hT : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (T i)) u := by
    intro i
    refine ((hs i).mono (fun x hx => Set.mem_iInter.mp (hu_sub hx) i)).congr ?_
    intro x hx
    simp only [T, dite_eq_left (Set.mem_iInter.mp (hu_sub hx) i)]
  have hS : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (fun x => χ x • T i x)) := by
    intro i
    have h := ContMDiffOn.smul_section_of_tsupport (s := T i) (ψ := (χ : M → ℝ))
      χ.contMDiff.contMDiffOn isOpen_interior hχ_supp (hT i)
    simpa only [Pi.smul_apply'] using h
  let S : ι → Cₛ^∞⟮I; F, V⟯ := fun i =>
    ⟨fun x => χ x • T i x, by simpa only [Pi.smul_apply'] using hS i⟩
  refine ⟨χ, hχ_supp.trans hu_sub, S, ?_, ?_, ?_⟩
  · intro i x hx
    change χ x • T i x = χ x • s i x
    simp only [T, dite_eq_left hx]
  · intro i x hx
    change χ x • T i x = 0
    simp only [T, dite_eq_right hx, smul_zero]
  · filter_upwards [χ.eventuallyEq_one, hInter] with x hχ1 hx
    intro i
    have hxU : x ∈ U i := Set.mem_iInter.mp hx i
    change χ x • T i x = s i x
    simp only [T, dite_eq_left hxU, hχ1, Pi.one_apply, one_smul]

end DifferentialGeometry
