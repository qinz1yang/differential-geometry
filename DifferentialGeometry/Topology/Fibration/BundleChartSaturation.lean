module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.Instances.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Fibration

variable {EP HP EF HF EB HB EE HE P F B E : Type*}
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  {IP : ModelWithCorners ℝ EP HP} {IF : ModelWithCorners ℝ EF HF}
  {IB : ModelWithCorners ℝ EB HB} {IE : ModelWithCorners ℝ EE HE}
  [TopologicalSpace P] [TopologicalSpace F] [TopologicalSpace B] [TopologicalSpace E]
  [ChartedSpace HP P] [ChartedSpace HF F] [ChartedSpace HB B] [ChartedSpace HE E]

theorem saturated_target_of_bundleChart (U : TopologicalSpace.Opens E) (proj : U → B)
    (β : PartialDiffeomorph IP IB P B ∞)
    (φ : PartialDiffeomorph (IP.prod IF) IE (P × F) E ∞)
    (hφ : φ.source = β.source ×ˢ univ) (hφU : φ.target ⊆ (U : Set E))
    (hprojection : ∀ z t, z ∈ β.source → ∀ hu : φ (z, t) ∈ (U : Set E),
      proj (⟨φ (z, t), hu⟩ : U) = β z)
    (hcover : ∀ xU : U, proj xU ∈ β.target → ∃ p ∈ φ.source, φ p = xU.val) :
    φ.target = Subtype.val '' {x : U | proj x ∈ β.target} := by
  ext x
  constructor
  · intro hx
    have hp := φ.map_target hx
    rw [hφ] at hp
    let y : U := ⟨x, hφU hx⟩
    have hu := hφU (φ.map_source (hφ.symm ▸ hp))
    have he := hprojection (φ.symm x).1 (φ.symm x).2 hp.1 hu
    have hy : (⟨φ (φ.symm x), hu⟩ : U) = y :=
      Subtype.ext (φ.right_inv hx)
    rw [hy] at he
    refine ⟨y, ?_, rfl⟩
    change proj y ∈ β.target
    exact he.symm ▸ β.map_source hp.1
  · rintro ⟨xU, hx, rfl⟩
    obtain ⟨p, hp, he⟩ := hcover xU hx
    exact he ▸ φ.map_source hp

theorem image_of_bundleChart (U : TopologicalSpace.Opens E) (proj : U → B)
    (β : PartialDiffeomorph IP IB P B ∞)
    (φ : PartialDiffeomorph (IP.prod IF) IE (P × F) E ∞)
    (hφ : φ.source = β.source ×ˢ univ) (hφU : φ.target ⊆ (U : Set E))
    (hprojection : ∀ z t, z ∈ β.source → ∀ hu : φ (z, t) ∈ (U : Set E),
      proj (⟨φ (z, t), hu⟩ : U) = β z)
    (hsaturated : φ.target = Subtype.val '' {x : U | proj x ∈ β.target})
    (S : Set P) (hS : S ⊆ β.source) :
    φ '' (S ×ˢ univ) = Subtype.val '' {x : U | proj x ∈ β '' S} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hps : p ∈ φ.source := hφ.symm ▸ ⟨hS hp.1, hp.2⟩
    let y : U := ⟨φ p, hφU (φ.map_source hps)⟩
    exact ⟨y, ⟨p.1, hp.1, (hprojection p.1 p.2 (hS hp.1) y.property).symm⟩, rfl⟩
  · rintro ⟨y, ⟨z, hz, he⟩, rfl⟩
    have hy : y.val ∈ φ.target := by
      rw [hsaturated]
      refine ⟨y, ?_, rfl⟩
      change proj y ∈ β.target
      rw [← he]
      exact β.map_source (hS hz)
    have hp := φ.map_target hy
    rw [hφ] at hp
    have hu := hφU (φ.map_source (hφ.symm ▸ hp))
    have hproj := hprojection (φ.symm y.val).1 (φ.symm y.val).2 hp.1 hu
    have heq : (⟨φ (φ.symm y.val), hu⟩ : U) = y := Subtype.ext (φ.right_inv hy)
    rw [heq] at hproj
    have hz' : (φ.symm y.val).1 = z :=
      β.injOn hp.1 (hS hz) (hproj.symm.trans he.symm)
    exact ⟨φ.symm y.val, ⟨hz'.symm ▸ hz, mem_univ _⟩, φ.right_inv hy⟩

end DifferentialGeometry.Topology.Fibration
