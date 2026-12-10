module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DifferentialGeometry.Geometry.MinimalSurface.Width.Comparison
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Order.ENNRealLiminf

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.MinimalSurface.Width

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]

theorem classWidth_le_liminf_of_lipschitzComparison
    (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M)
    (h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N)
    (ξ : FreeContractibleSphereClass M) (ξN : FreeContractibleSphereClass N)
    (f : ℝ → C(M, N)) {t : ℝ} (ell : ℝ → ℝ)
    (hell : Tendsto ell (𝓝[<] t) (𝓝 1))
    (hclass : ∀ᶠ s in 𝓝[<] t,
      FreeHomotopyClass.map (contractibleLoopPostcompose (f s)) ξ = ξN)
    (hlip : ∀ᶠ s in 𝓝[<] t, 0 ≤ ell s ∧ ∀ x y,
      riemannianEDistOf h (f s x) (f s y) ≤
        ENNReal.ofReal (ell s) * riemannianEDistOf (g s) x y) :
    ENNReal.ofReal (classWidth h ξN) ≤
      liminf (fun s => ENNReal.ofReal (classWidth (g s) ξ)) (𝓝[<] t) := by
  have hm : Tendsto (fun s => ENNReal.ofReal ((ell s) ^ 2)) (𝓝[<] t) (𝓝 1) := by
    simpa only [Function.comp_def, one_pow, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hell.pow 2)
  have hbase : ∀ᶠ s in 𝓝[<] t, ENNReal.ofReal (classWidth h ξN) ≤
      ENNReal.ofReal ((ell s) ^ 2) * ENNReal.ofReal (classWidth (g s) ξ) := by
    filter_upwards [hlip, hclass] with s hs hcls
    let L : ℝ≥0 := ⟨ell s, hs.1⟩
    have hf : ∀ x y, riemannianEDistOf h (f s x) (f s y) ≤
        (L : ℝ≥0∞) * riemannianEDistOf (g s) x y := by
      have hcast : (L : ℝ≥0∞) = ENNReal.ofReal (ell s) := ENNReal.coe_nnreal_eq L
      intro x y
      rw [hcast]
      exact hs.2 x y
    have hw := rfs_width_lipschitz (g s) h (f s) L hf ξ
    rw [hcls] at hw
    have hL : (L : ℝ) = ell s := rfl
    rw [hL] at hw
    rw [← ENNReal.ofReal_mul (sq_nonneg (ell s))]
    exact ENNReal.ofReal_le_ofReal hw
  exact ENNReal.le_liminf_of_eventually_le_mul hm hbase

end DifferentialGeometry.Geometry.MinimalSurface.Width
