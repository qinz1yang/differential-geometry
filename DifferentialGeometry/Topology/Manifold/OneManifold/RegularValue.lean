module

public import DifferentialGeometry.Topology.Manifold.InverseFunction
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem exists_nhds_mfderiv_ne_zero {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y] [IsManifold (𝓡 1) ∞ Y] {e : Y}
    {U : TopologicalSpace.Opens Y} (heU : e ∈ U) {b : Y → ℝ}
    (hb : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U) (hreg : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e ≠ 0) :
    ∃ U' : TopologicalSpace.Opens Y, e ∈ U' ∧ (U' : Set Y) ⊆ U ∧
      ∀ c ∈ U', mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b c ≠ 0 := by
  have hinv : (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e).IsInvertible := by
    have hsurj : Function.Surjective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e) := by
      obtain ⟨v, hv⟩ : ∃ v, (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e) v ≠ 0 := by
        by_contra h
        exact hreg (ContinuousLinearMap.ext fun w => by
          by_contra hw
          exact h ⟨w, hw⟩)
      intro t
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e) v := ⟨_, rfl⟩
      have ha0 : a ≠ 0 := by
        rw [ha]
        exact hv
      let t' : ℝ := t
      refine ⟨(a⁻¹ * t') • v, ?_⟩
      rw [map_smul, ← ha]
      change (a⁻¹ * t') * a = t'
      field_simp
    have hfin : Module.finrank ℝ (TangentSpace (𝓡 1) e) =
        Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) (b e)) := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = Module.finrank ℝ ℝ
      simp
    have hinj : Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
    exact ⟨(LinearEquiv.ofBijective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e).toLinearMap
      ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩
  have hld :=
    DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      U.isOpen heU hb hinv
  unfold IsLocalDiffeomorphAt at hld
  obtain ⟨Φ, heΦ, hΦ⟩ := hld
  refine ⟨⟨Φ.source ∩ (U : Set Y), Φ.open_source.inter U.isOpen⟩, ⟨heΦ, heU⟩,
    fun c hc => hc.2, fun c hc h0 => ?_⟩
  have hloc : IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ b c := ⟨Φ, hc.1, hΦ⟩
  have hi := hloc.isInvertible_mfderiv (by simp)
  obtain ⟨v, hv⟩ := hi.bijective.2 (show TangentSpace 𝓘(ℝ, ℝ) (b c) from (1 : ℝ))
  rw [h0] at hv
  have h1 : ((0 : ℝ) : ℝ) = 1 := hv
  exact zero_ne_one h1

end DifferentialGeometry.Topology.Manifold
