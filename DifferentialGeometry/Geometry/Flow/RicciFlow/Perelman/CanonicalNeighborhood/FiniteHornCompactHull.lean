module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDeepMinimizers
public import DifferentialGeometry.Topology.MetricSpace.MinimizingHull

@[expose] public section

set_option autoImplicit false
noncomputable section
open Manifold Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W]

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.finiteHorn_exists_compact_near_minimizing_hull
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) (i : ℕ)
    {A B : Set W} (hA : IsCompact A) (hB : IsCompact B)
    (hgap : ∀ x ∈ A, ∀ y ∈ B,
      dist x y < dist (x : UniformSpace.Completion W) H.endpoint +
        dist (y : UniformSpace.Completion W) H.endpoint) :
    ∃ eps : ℝ, 0 < eps ∧ ∃ K : Set W, IsCompact K ∧
      ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ H.subend i,
        dist x z + dist z y ≤ dist x y + eps → z ∈ K := by
  exact DifferentialGeometry.Topology.exists_compact_near_minimizing_hull
    H.endpoint (H.subend i) (fun a ha => by
      simpa only [DifferentialGeometry.Topology.completion_coe_mem_closure_image_iff]
        using Geometry.Neck.FiniteHorn.finiteHorn_isCompact_radial_annulus g H i ha)
    hA hB hgap

variable [SigmaCompactSpace W]

theorem _root_.DifferentialGeometry.Geometry.Neck.exists_finiteHorn_compact_connectors_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ outer : ℕ, ∃ inner : ℕ,
        closure (H.subend inner) ⊆ H.subend outer ∧
        ∀ A B : Set W, IsCompact A → IsCompact B →
          A ⊆ H.subend inner → B ⊆ H.subend inner →
          ∃ K : Set W, IsCompact K ∧ ∀ x ∈ A, ∀ y ∈ B,
            ∃ gamma : ℝ → W, gamma 0 = x ∧ gamma 1 = y ∧
              ContMDiff 𝓘(ℝ, ℝ) Topology.Manifold.ThreeSpaceModel ∞ gamma ∧
              (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ H.subend outer ∩ K) ∧
              ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
                dist (gamma s) (gamma t) = |s - t| * dist x y := by
  obtain ⟨Hsave, hHsave, hsave⟩ := DifferentialGeometry.Geometry.Comparison.exists_no_endpoint_shortcut_depth (W := W)
  obtain ⟨Hmin, hHmin, hmin⟩ := _root_.DifferentialGeometry.Geometry.Neck.exists_finiteHorn_deep_minimizer_depth (W := W)
  refine ⟨max Hsave Hmin, hHsave.trans_le (le_max_left _ _), ?_⟩
  intro g H hdepth outer
  obtain ⟨j, hj, hconnect⟩ := hmin g H ((le_max_right _ _).trans hdepth) outer
  obtain ⟨d, hd, hrays⟩ := _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.finiteHorn_exists_intrinsic_endRay_near_endpoint g H
  obtain ⟨k, hk⟩ := Geometry.Neck.FiniteHorn.finiteHorn_subend_radial_small g H hd
  have hmono : Antitone H.subend := antitone_nat_of_succ_le H.nested
  refine ⟨max j k, (closure_mono (hmono (le_max_left j k))).trans hj, ?_⟩
  intro A B hA hB hAin hBin
  have hgap : ∀ x ∈ A, ∀ y ∈ B,
      dist x y < dist (x : UniformSpace.Completion W) H.endpoint +
        dist (y : UniformSpace.Completion W) H.endpoint := by
    intro x hx y hy
    obtain ⟨a, ha⟩ := hrays x (hk x (hmono (le_max_right j k) (hAin hx)))
    obtain ⟨b, hb⟩ := hrays y (hk y (hmono (le_max_right j k) (hBin hy)))
    have haRad := a.radial a.length ⟨a.length_pos, le_rfl⟩
    have hbRad := b.radial b.length ⟨b.length_pos, le_rfl⟩
    rw [ha] at haRad
    rw [hb] at hbRad
    have h := hsave g H ((le_max_left _ _).trans hdepth) a b
    rwa [ha, hb, ← haRad, ← hbRad] at h
  obtain ⟨eps, heps, K, hK, htrap⟩ :=
    _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.finiteHorn_exists_compact_near_minimizing_hull g H outer hA hB hgap
  refine ⟨K, hK, ?_⟩
  intro x hx y hy
  obtain ⟨gamma, hstart, hend, hsmooth, hmem, hdist⟩ :=
    hconnect x (hmono (le_max_left j k) (hAin hx))
      y (hmono (le_max_left j k) (hBin hy))
  refine ⟨gamma, hstart, hend, hsmooth, ?_, hdist⟩
  intro s hs
  refine ⟨hmem s hs, htrap x hx y hy (gamma s) (hmem s hs) ?_⟩
  have hleft := hdist 0 ⟨le_rfl, by norm_num⟩ s hs
  have hright := hdist s hs 1 ⟨by norm_num, le_rfl⟩
  rw [hstart, abs_of_nonpos (by linarith [hs.1] : (0 : ℝ) - s ≤ 0)] at hleft
  rw [hend, abs_of_nonpos (by linarith [hs.2] : s - 1 ≤ 0)] at hright
  nlinarith

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
