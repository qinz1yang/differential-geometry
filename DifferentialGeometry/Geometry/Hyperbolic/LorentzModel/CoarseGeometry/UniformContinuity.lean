/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hongzhou Lin
-/
module

public import DifferentialGeometry.Topology.MetricSpace.CoarseGeometry.UniformContinuity
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.CoarseGeometry.PseudoIsometry
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Geodesic.Interpolation

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Hyperbolic

open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Geodesic

instance instGeodesicSpaceHUpper {n : ℕ} : DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.GeodesicSpace (HUpper n) where
  exists_geodesic x y hxy :=
    ⟨geodFromTo x y hxy, geodFromTo_zero hxy, geodFromTo_dist hxy, fun s t =>
      dist_geodFromTo hxy s t⟩

end DifferentialGeometry.Hyperbolic

namespace DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.CoarseGeometry

open DifferentialGeometry.Hyperbolic DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Geodesic PseudoIsometry

variable {n : ℕ}

theorem exists_affine_upper_of_uniformContinuous {Φ : HUpper n → HUpper n}
    (hΦ : UniformContinuous Φ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y, dist (Φ x) (Φ y) ≤ L * dist x y + 1 :=
  DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.exists_lipschitzWith_add_const_of_uniformContinuous hΦ

theorem pseudoIsometry_of_upper_and_coarse_inverse {Φ Ψ : HUpper n → HUpper n}
    {K E : ℝ} (hK : 1 ≤ K) (hE : 0 ≤ E)
    (hΦ : ∀ x y, dist (Φ x) (Φ y) ≤ K * dist x y + 1)
    (hΨ : ∀ x y, dist (Ψ x) (Ψ y) ≤ K * dist x y + 1)
    (hcomp : ∀ x, dist (Ψ (Φ x)) x ≤ E) :
    IsPseudoIsometry K (1 + 2 * E) Φ := by
  have hq := DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.isQuasiIsometry_of_upper_and_coarseInverse
    hK hE hΦ hΨ hcomp
  exact ⟨hq.hK, hq.hC, hq.upper, hq.lower⟩

theorem exists_twoSided_pseudoIsometry {Φ Ψ : HUpper n → HUpper n}
    (hΦ : UniformContinuous Φ) (hΨ : UniformContinuous Ψ)
    {E E' : ℝ} (hE : 0 ≤ E) (hE' : 0 ≤ E')
    (hleft : ∀ x, dist (Ψ (Φ x)) x ≤ E) (hright : ∀ y, dist (Φ (Ψ y)) y ≤ E') :
    ∃ K C C' : ℝ, IsPseudoIsometry K C Φ ∧ IsPseudoIsometry K C' Ψ := by
  obtain ⟨K, C, C', hq, hq'⟩ :=
    DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.exists_isQuasiIsometry_of_twoSided_uniformCoarseInverse
      hΦ hΨ hE hE' hleft hright
  exact ⟨K, C, C', ⟨hq.hK, hq.hC, hq.upper, hq.lower⟩,
    ⟨hq'.hK, hq'.hC, hq'.upper, hq'.lower⟩⟩

end DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.CoarseGeometry
