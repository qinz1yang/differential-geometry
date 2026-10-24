/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.SmoothEmbedding
import DifferentialGeometry.Topology.Manifold.Boundary.DefiningCollar
import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.SphereDirection
import DifferentialGeometry.Topology.Handle.Collar.BoundarySubmanifold
import DifferentialGeometry.Topology.Embedding.Sphere

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_radialCollar_of_isSmoothEmbedding_sphere
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M)
    (hd : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ d) (hdbd : range d ⊆ (𝓡∂ 3).boundary M) :
    ∃ (a : ℝ) (V : Set M) (θ : M → EuclideanSpace ℝ (Fin 3))
      (Θ : EuclideanSpace ℝ (Fin 3) → M),
      0 < a ∧ IsOpen V ∧ range d ⊆ V ∧
      (∀ m ∈ V, 1 ≤ ‖θ m‖ ∧ ‖θ m‖ < 1 + a) ∧
      (∀ v, 1 ≤ ‖v‖ → ‖v‖ < 1 + a → Θ v ∈ V) ∧
      (∀ m ∈ V, Θ (θ m) = m) ∧ (∀ v, 1 ≤ ‖v‖ → ‖v‖ < 1 + a → θ (Θ v) = v) ∧
      (∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Θ u = d u) ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ θ V ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ Θ
        {v | 1 ≤ ‖v‖ ∧ ‖v‖ < 1 + a} := by
  classical
  obtain ⟨u₀, hu₀⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  let s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨u₀, hu₀⟩
  let _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨s₀⟩
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
  obtain ⟨a, V, θ, Θ, ha, hV, hVd, hθV, hΘV, hΘθ, hθΘ, hzero, hθs, hΘs, _⟩ :=
    DifferentialGeometry.Topology.exists_collar_of_isSmoothEmbedding_boundary
      (n := 2) (M := M) (N := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      d hd hdbd
  let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ →
      EuclideanSpace ℝ (Fin 3) := fun p => (1 + p.2) • (p.1 : EuclideanSpace ℝ (Fin 3))
  let φ : EuclideanSpace ℝ (Fin 3) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
    fun v => (DifferentialGeometry.Topology.Manifold.sphereDirection s₀ v, ‖v‖ - 1)
  have hφ_mem : ∀ v : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖v‖ → ‖v‖ < 1 + a →
      φ v ∈ univ ×ˢ Ico (0 : ℝ) a := by
    intro v h1 h2
    exact ⟨mem_univ _, ⟨by change 0 ≤ ‖v‖ - 1; linarith, by change ‖v‖ - 1 < a; linarith⟩⟩
  have hψφ : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → ψ (φ v) = v := by
    intro v hv
    change (1 + (‖v‖ - 1)) •
      (DifferentialGeometry.Topology.Manifold.sphereDirection s₀ v :
        EuclideanSpace ℝ (Fin 3)) = v
    rw [show 1 + (‖v‖ - 1) = ‖v‖ by ring]
    exact DifferentialGeometry.Topology.Manifold.norm_smul_sphereDirection s₀ hv
  have hφψ : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      0 ≤ p.2 → φ (ψ p) = p := by
    rintro ⟨x, t⟩ ht
    change 0 ≤ t at ht
    apply Prod.ext
    · apply Subtype.ext
      change (DifferentialGeometry.Topology.Manifold.sphereDirection s₀
        ((1 + t) • (x : EuclideanSpace ℝ (Fin 3))) : EuclideanSpace ℝ (Fin 3)) = x
      have htpos : (0 : ℝ) < 1 + t := by linarith
      exact congrArg Subtype.val
        (DifferentialGeometry.Topology.Manifold.sphereDirection_pos_smul s₀ x htpos)
    · have htpos : (0 : ℝ) < 1 + t := by linarith
      simp only [φ, ψ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
      simp only [norm_eq_of_mem_sphere x, mul_one]
      ring
  refine ⟨a, V, fun m => ψ (θ m), fun v => Θ (φ v), ha, hV, hVd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    have hp : (θ m).2 ∈ Ico (0 : ℝ) a := by
      have hmem : θ m ∈ univ ×ˢ Ico (0 : ℝ) a := by
        rw [← hθV]
        exact ⟨m, hm, rfl⟩
      exact hmem.2
    have hnorm : ‖ψ (θ m)‖ = 1 + (θ m).2 := by
      have hpos : (0 : ℝ) < 1 + (θ m).2 := by linarith [hp.1]
      simp only [ψ, norm_smul, Real.norm_eq_abs,
        abs_of_pos hpos, norm_eq_of_mem_sphere, mul_one]
    rw [hnorm]
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  · intro v h1 h2
    change Θ (φ v) ∈ V
    rw [← hΘV]
    exact ⟨φ v, hφ_mem v h1 h2, rfl⟩
  · intro m hm
    change Θ (φ (ψ (θ m))) = m
    have hp : (θ m).2 ∈ Ico (0 : ℝ) a := by
      have hmem : θ m ∈ univ ×ˢ Ico (0 : ℝ) a := by
        rw [← hθV]
        exact ⟨m, hm, rfl⟩
      exact hmem.2
    rw [hφψ (θ m) hp.1]
    exact hΘθ m hm
  · intro v h1 h2
    have hv : v ≠ 0 := by
      intro hv
      rw [hv, norm_zero] at h1
      linarith
    change ψ (θ (Θ (φ v))) = v
    rw [hθΘ (φ v) (hφ_mem v h1 h2).2]
    exact hψφ v hv
  · intro u
    have hnorm : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere u
    have hφu : φ (u : EuclideanSpace ℝ (Fin 3)) = (u, 0) := by
      apply Prod.ext
      · apply Subtype.ext
        change (DifferentialGeometry.Topology.Manifold.sphereDirection s₀
          (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3)) = u
        have h := DifferentialGeometry.Topology.Manifold.sphereDirection_pos_smul s₀ u one_pos
        rw [one_smul] at h
        exact congrArg Subtype.val h
      · simp only [φ, hnorm, sub_self]
    change Θ (φ (u : EuclideanSpace ℝ (Fin 3))) = d u
    rw [hφu, hzero]
  · have hfst : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun m => ((θ m).1 : EuclideanSpace ℝ (Fin 3))) V :=
      contMDiff_coe_sphere.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn hθs)
    have hsnd : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun m => (θ m).2) V :=
      contMDiff_snd.comp_contMDiffOn hθs
    have hcoef : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun m => 1 + (θ m).2) V :=
      contMDiffOn_const.add hsnd
    have hsm := hcoef.smul hfst
    convert hsm using 1
  · let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      {v | 1 ≤ ‖v‖ ∧ ‖v‖ < 1 + a}
    have hdir : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (𝓡 2) ∞ (DifferentialGeometry.Topology.Manifold.sphereDirection s₀) S :=
      (DifferentialGeometry.Topology.Manifold.contMDiffOn_sphereDirection s₀).mono
        fun v hv h0 => by
          have hv0 : v = 0 := mem_singleton_iff.mp h0
          rw [hv0] at hv
          change 1 ≤ ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ∧ _ at hv
          norm_num at hv
    have hnorm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
        (fun v => ‖v‖ - 1) S := by
      intro v hv
      have hv0 : v ≠ 0 := by
        intro h
        rw [h] at hv
        change 1 ≤ ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ∧ _ at hv
        norm_num at hv
      exact ((contDiffAt_norm ℝ hv0).sub contDiffAt_const).contMDiffAt.contMDiffWithinAt
    have hφs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ φ S := by
      simpa only [φ] using hdir.prodMk hnorm
    exact hΘs.comp hφs (by
      intro v hv
      exact hφ_mem v hv.1 hv.2)


end DifferentialGeometry.Topology.PiecewiseLinear
