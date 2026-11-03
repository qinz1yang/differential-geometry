module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import DifferentialGeometry.Topology.Manifold.CompactSectionExtension

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Bundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB]
variable {HB : Type*} [TopologicalSpace HB] {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B] {I : ModelWithCorners ℝ EB HB} [IsManifold I ∞ B] [T2Space B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

theorem exists_compactlySupported_contMDiffSection_eq_eventually
    {U : Set B} (hU : IsOpen U) {x : B} (hx : x ∈ U) (s : (y : B) → V y)
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y : B => TotalSpace.mk' F y (s y)) U) :
    ∃ X : (y : B) → V y,
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y : B => TotalSpace.mk' F y (X y)) ∧
      IsCompact (closure {y : B | X y ≠ 0}) ∧ ∀ᶠ y in 𝓝 x, X y = s y := by
  classical
  obtain ⟨chi, hchi⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (c := x)
      (hU.mem_nhds hx)).ex_mem
  have hloc : ∀ y ∈ tsupport (chi : B → ℝ),
      ∃ W ∈ 𝓝 y, ∃ l : (z : B) → V z,
        ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
          (fun z : B => TotalSpace.mk' F z (l z)) W ∧
        ∀ z ∈ W, z ∈ tsupport (chi : B → ℝ) → l z = s z := by
    intro y hy
    exact ⟨U, hU.mem_nhds (hchi hy), s, hs, fun _ _ _ => rfl⟩
  obtain ⟨S, hScompact, hSeq⟩ :=
    DifferentialGeometry.Topology.exists_contMDiffSection_eqOn_of_isCompact_of_local
      (I := I) (V := V) (F := F) (m := (⊤ : ℕ∞)) (K := tsupport (chi : B → ℝ))
      chi.hasCompactSupport s hloc
  refine ⟨S, S.contMDiff, ?_, ?_⟩
  · simpa only [tsupport] using hScompact
  · filter_upwards [chi.tsupport_mem_nhds] with y hy
    exact hSeq y hy

end DifferentialGeometry.Bundle
