module

public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Collar
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.LocalMaps.Defs

public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment

variable {M : Type*} [TopologicalSpace M] [ChartedSpace LocalMaps.E3 M] [T2Space M]
  (c d : BallChart 3 (𝓡 3) M)
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (a : Defs.Sphere (n := 3) ≃ₜ Defs.Sphere (n := 3))

theorem local_maps_cover (q : Defs.Quotient c d hcd a) :
    (∃ x, coreInteriorInclusion c d hcd a x = q) ∨
    (∃ x, bandInteriorInclusion c d hcd a x = q) ∨
    (∃ z, lowerCollar c d hcd a (collarZero z) = q) ∨
      ∃ z, upperCollar c d hcd a (collarZero z) = q := by
  induction q using Quot.inductionOn with
  | h p =>
    cases p with
    | inl b =>
      by_cases h0 : b.2.val = 0
      · right; right; left
        refine ⟨b.1, ?_⟩
        rw [collarZero, lowerCollar_zero]
        have hb : b = Defs.boundaryInclusion (false, b.1) := Prod.ext rfl (Subtype.ext h0)
        rw [hb]
        exact (Defs.seam_eq c d hcd a (false, b.1)).symm
      · by_cases h1 : b.2.val = 1
        · right; right; right
          refine ⟨b.1, ?_⟩
          rw [collarZero, upperCollar_zero]
          have hb : b = Defs.boundaryInclusion (true, b.1) := Prod.ext rfl (Subtype.ext h1)
          rw [hb]
          exact (Defs.seam_eq c d hcd a (true, b.1)).symm
        · right; left
          exact ⟨⟨(b.1, b.2.val), mem_univ _,
            lt_of_le_of_ne b.2.property.1 (Ne.symm h0), lt_of_le_of_ne b.2.property.2 h1⟩, rfl⟩
    | inr x =>
      by_cases hc : x.val ∈ c.chart '' Metric.closedBall 0 1
      · right; right; left
        obtain ⟨z, hz, hzx⟩ := hc
        have hzl : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
        have hzge : 1 ≤ ‖z‖ := by
          by_contra h
          exact x.property (Or.inl ⟨z, by simpa only [Metric.mem_ball, dist_zero_right] using not_le.mp h, hzx⟩)
        let w : Defs.Sphere (n := 3) := ⟨z, by rw [Metric.mem_sphere, dist_zero_right]; exact le_antisymm hzl hzge⟩
        refine ⟨w, ?_⟩
        rw [collarZero, lowerCollar_zero]
        exact congrArg (Defs.coreInclusion c d hcd a) (Subtype.ext hzx)
      · by_cases hd : x.val ∈ d.chart '' Metric.closedBall 0 1
        · right; right; right
          obtain ⟨z, hz, hzx⟩ := hd
          have hzl : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
          have hzge : 1 ≤ ‖z‖ := by
            by_contra h
            exact x.property (Or.inr ⟨z, by simpa only [Metric.mem_ball, dist_zero_right] using not_le.mp h, hzx⟩)
          let w : Defs.Sphere (n := 3) := ⟨z, by rw [Metric.mem_sphere, dist_zero_right]; exact le_antisymm hzl hzge⟩
          refine ⟨a.symm w, ?_⟩
          rw [collarZero, upperCollar_zero, a.apply_symm_apply]
          exact congrArg (Defs.coreInclusion c d hcd a) (Subtype.ext hzx)
        · left
          exact ⟨⟨x.val, not_or.mpr ⟨hc, hd⟩⟩, rfl⟩

variable [ChartedSpace LocalMaps.E3 (Defs.Quotient c d hcd a)]

variable {P : Type*} [TopologicalSpace P] [ChartedSpace LocalMaps.E3 P]

theorem isLocalDiffeomorph_of_comp_local_maps
    (hcl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (coreInteriorInclusion c d hcd a))
    (hbl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (bandInteriorInclusion c d hcd a))
    (hll : ∀ z, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (lowerCollar c d hcd a) (collarZero z))
    (hul : ∀ z, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (upperCollar c d hcd a) (collarZero z)) (F : Defs.Quotient c d hcd a → P)
    (hcore : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (F ∘ coreInteriorInclusion c d hcd a))
    (hband : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (F ∘ bandInteriorInclusion c d hcd a))
    (hlower : ∀ z, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (F ∘ lowerCollar c d hcd a) (collarZero z))
    (hupper : ∀ z, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (F ∘ upperCollar c d hcd a) (collarZero z)) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F := by
  intro x
  rcases local_maps_cover c d hcd a x with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hcore p) (hcl p)
  · exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hband p) (hbl p)
  · exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hlower p) (hll p)
  · exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hupper p) (hul p)

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment
