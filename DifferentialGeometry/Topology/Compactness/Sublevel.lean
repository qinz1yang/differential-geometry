module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set

namespace DifferentialGeometry.Geometry.Collapse

theorem isCompact_slab_preimage_of_subset_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    {O : TopologicalSpace.Opens X} {C : Set X} (hC : IsCompact C) (hCO : C ⊆ O)
    {f H : X → ℝ} (hf : ContinuousOn f C) (hH : ContinuousOn H C) {β e : ℝ}
    (hsub : ∀ y ∈ O, |f y| < β → H y ≤ e → y ∈ C) :
    ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo (-β) β →
      IsCompact ((fun y : O => f y) ⁻¹' K ∩ {y : O | 0 ≤ e - H y}) := by
  intro K hK hKβ
  have h1 : IsClosed (C ∩ f ⁻¹' K) := hf.preimage_isClosed_of_isClosed hC.isClosed hK.isClosed
  have h2 : IsClosed ((C ∩ f ⁻¹' K) ∩ H ⁻¹' Iic e) :=
    (hH.mono inter_subset_left).preimage_isClosed_of_isClosed h1 isClosed_Iic
  have hT : IsCompact ((C ∩ f ⁻¹' K) ∩ H ⁻¹' Iic e) :=
    hC.of_isClosed_subset h2 (fun y hy => hy.1.1)
  rw [Subtype.isCompact_iff]
  convert hT using 1
  ext y
  constructor
  · rintro ⟨y', ⟨hyK, hyH⟩, rfl⟩
    have hβ := hKβ hyK
    refine ⟨⟨hsub y' y'.2 (abs_lt.mpr ⟨hβ.1, hβ.2⟩) (by linarith [show 0 ≤ e - H y' from hyH]),
      hyK⟩, ?_⟩
    change H y' ≤ e
    linarith [show 0 ≤ e - H y' from hyH]
  · rintro ⟨⟨hyC, hyK⟩, hyH⟩
    refine ⟨⟨y, hCO hyC⟩, ⟨hyK, ?_⟩, rfl⟩
    change 0 ≤ e - H y
    have : H y ≤ e := hyH
    linarith

end DifferentialGeometry.Geometry.Collapse
