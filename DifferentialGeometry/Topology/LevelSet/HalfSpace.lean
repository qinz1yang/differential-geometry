module

public import DifferentialGeometry.Topology.Maps.RelativeInteriorRemoval
public import Mathlib.Topology.Order.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter

namespace DifferentialGeometry.Topology

theorem sdiff_interior_eq_nonneg_of_level {X : Type*} [TopologicalSpace X]
    {M₁ S U : Set X} {h : X → ℝ} (hU : IsOpen U) (hUM : U ⊆ M₁)
    (hh : ContinuousOn h U)
    (hpos : ∀ x ∈ U, h x = 0 → x ∈ closure {y | y ∈ U ∧ 0 < h y})
    (hS : S ∩ U = {x | x ∈ U ∧ h x ≤ 0}) :
    (M₁ \ Subtype.val '' interior (Subtype.val ⁻¹' S : Set M₁)) ∩ U =
      {x | x ∈ U ∧ 0 ≤ h x} := by
  ext x
  constructor
  · rintro ⟨⟨hxM, hxr⟩, hxU⟩
    refine ⟨hxU, ?_⟩
    by_contra hneg
    have hlt : h x < 0 := lt_of_not_ge hneg
    apply hxr
    have hOo : IsOpen (U ∩ h ⁻¹' Iio 0) :=
      hh.isOpen_inter_preimage hU (isOpen_Iio (a := (0 : ℝ)))
    refine mem_image_interior_preimage_val_iff.mpr ⟨hxM, U ∩ h ⁻¹' Iio 0, hOo, ⟨hxU, hlt⟩, ?_⟩
    rintro y ⟨⟨hyU, hy⟩, -⟩
    have : y ∈ {x | x ∈ U ∧ h x ≤ 0} := ⟨hyU, le_of_lt hy⟩
    rw [← hS] at this
    exact this.1
  · rintro ⟨hxU, hx0⟩
    refine ⟨⟨hUM hxU, fun hxr => ?_⟩, hxU⟩
    obtain ⟨-, O, hO, hxO, hOM⟩ := mem_image_interior_preimage_val_iff.mp hxr
    have hOS : ∀ y, y ∈ O → y ∈ U → h y ≤ 0 := by
      intro y hyO hyU
      have : y ∈ S ∩ U := ⟨hOM ⟨hyO, hUM hyU⟩, hyU⟩
      rw [hS] at this
      exact this.2
    rcases hx0.lt_or_eq with hpositive | hzero
    · exact absurd (hOS x hxO hxU) (not_le.mpr hpositive)
    · have hcl : x ∈ closure {y | y ∈ U ∧ 0 < h y} := hpos x hxU hzero.symm
      rw [mem_closure_iff_nhds] at hcl
      obtain ⟨y, hyN, hyp⟩ := hcl (O ∩ U)
        (inter_mem (hO.mem_nhds hxO) (hU.mem_nhds hxU))
      exact (not_lt_of_ge (hOS y hyN.1 hyN.2)) hyp.2

end DifferentialGeometry.Topology
