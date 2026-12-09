module

public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.InverseFunction
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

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

theorem exists_nhds_connectedComponentIn_iff_of_regular {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y] [IsManifold (𝓡 1) ∞ Y] {C : Set Y} {e : Y}
    {U : TopologicalSpace.Opens Y} (heU : e ∈ U) {b : Y → ℝ}
    (hb : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U) (hb0 : b e = 0)
    (hreg : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e ≠ 0) (hCU : C ∩ U = {c | c ∈ U ∧ 0 ≤ b c}) :
    ∃ U' : TopologicalSpace.Opens Y, e ∈ U' ∧ (U' : Set Y) ⊆ U ∧
      ∀ c ∈ U', (c ∈ connectedComponentIn C e ↔ 0 ≤ b c) := by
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
  obtain ⟨Φ, heΦ, hΦ⟩ :=
    DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      U.isOpen heU hb hinv
  let Ψ := Φ.toOpenPartialHomeomorph
  have hVo : IsOpen (Ψ.source ∩ (U : Set Y)) := Ψ.open_source.inter U.isOpen
  have hbΦ : ∀ v ∈ Ψ.source, b v = Ψ v := fun v hv => hΦ hv
  have heV : e ∈ Ψ.source ∩ (U : Set Y) := ⟨heΦ, heU⟩
  have hWo : IsOpen (Ψ '' (Ψ.source ∩ (U : Set Y))) :=
    Ψ.isOpen_image_of_subset_source hVo inter_subset_left
  have h0W : (0 : ℝ) ∈ Ψ '' (Ψ.source ∩ (U : Set Y)) :=
    ⟨e, heV, by rw [← hbΦ e heΦ, hb0]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWo 0 h0W
  have hU'o : IsOpen (Ψ.source ∩ (U : Set Y) ∩ b ⁻¹' Metric.ball 0 ε) :=
    ((hb.continuousOn).mono inter_subset_right).isOpen_inter_preimage hVo Metric.isOpen_ball
  have hsub : Ico (0 : ℝ) ε ⊆ Ψ.target := fun t ht => by
    obtain ⟨v, hv, hvt⟩ := hball (show t ∈ Metric.ball (0 : ℝ) ε by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2)
    rw [← hvt]
    exact Ψ.map_source hv.1
  have hSeq : {c | c ∈ Ψ.source ∩ (U : Set Y) ∩ b ⁻¹' Metric.ball 0 ε ∧ 0 ≤ b c} =
      Ψ.symm '' Ico 0 ε := by
    ext c
    constructor
    · rintro ⟨⟨⟨hcΨ, -⟩, hcb⟩, hc0⟩
      refine ⟨b c, ⟨hc0, ?_⟩, ?_⟩
      · have := hcb
        rw [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hc0] at this
        exact this
      · rw [hbΦ c hcΨ]
        exact Ψ.left_inv hcΨ
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨v, hv, hvt⟩ := hball (show t ∈ Metric.ball (0 : ℝ) ε by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact ht.2)
      have hsymm : Ψ.symm t = v := by
        rw [← hvt]
        exact Ψ.left_inv hv.1
      have hbv : b v = t := by rw [hbΦ v hv.1, hvt]
      rw [hsymm]
      refine ⟨⟨hv, ?_⟩, ?_⟩
      · rw [mem_preimage, hbv, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact ht.2
      · rw [hbv]
        exact ht.1
  have hSpre : IsPreconnected
      {c | c ∈ Ψ.source ∩ (U : Set Y) ∩ b ⁻¹' Metric.ball 0 ε ∧ 0 ≤ b c} := by
    rw [hSeq]
    exact isPreconnected_Ico.image _ (Ψ.continuousOn_symm.mono hsub)
  have heS : e ∈ {c | c ∈ Ψ.source ∩ (U : Set Y) ∩ b ⁻¹' Metric.ball 0 ε ∧ 0 ≤ b c} :=
    ⟨⟨heV, by rw [mem_preimage, hb0]; exact Metric.mem_ball_self hε⟩, by rw [hb0]⟩
  have hSC : {c | c ∈ Ψ.source ∩ (U : Set Y) ∩ b ⁻¹' Metric.ball 0 ε ∧ 0 ≤ b c} ⊆ C := by
    rintro c ⟨⟨⟨-, hcU⟩, -⟩, hc0⟩
    have : c ∈ C ∩ (U : Set Y) := by
      rw [hCU]
      exact ⟨hcU, hc0⟩
    exact this.1
  refine ⟨⟨_, hU'o⟩, ⟨heV, by rw [mem_preimage, hb0]; exact Metric.mem_ball_self hε⟩,
    fun c hc => hc.1.2, fun c hc => ⟨fun hcomp => ?_, fun h0 => ?_⟩⟩
  · have hcC : c ∈ C := connectedComponentIn_subset C e hcomp
    have : c ∈ C ∩ (U : Set Y) := ⟨hcC, hc.1.2⟩
    rw [hCU] at this
    exact this.2
  · exact hSpre.subset_connectedComponentIn heS hSC ⟨hc, h0⟩

end DifferentialGeometry.Topology.Manifold
