module

public import Mathlib.Topology.Connected.PathConnected
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
public import DifferentialGeometry.Topology.Connected.PathConnectedExhaustion
public import DifferentialGeometry.Geometry.Metric.Path.Composition

public section

set_option autoImplicit false

open Set Filter TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem path_connected_space_of_frequently_path_connected_targets
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {σ : ℕ → ℕ}
    (Φ : PointedRiemannianConvergenceMaps X L σ)
    (htarget : ∃ᶠ n in atTop, IsPathConnected (Φ.target n)) : PathConnectedSpace L.M := by
  let U : ℕ → Opens L.M := fun n => ⟨Φ.source n, Φ.source_open n⟩
  refine DifferentialGeometry.Topology.pathConnectedSpace_of_isOpen_exhaustion
    L.basepoint U (fun n => Φ.base_mem n) ?_ ?_ ?_
  · intro i j hij
    change (Φ.partialDiffeomorph i).source ⊆ (Φ.partialDiffeomorph j).source
    exact Φ.source_exhausts.monotone hij
  · intro K hK
    obtain ⟨n, hn⟩ := Φ.source_exhausts.subset K hK
    refine ⟨n, ?_⟩
    change K ⊆ (Φ.partialDiffeomorph n).source
    exact hn n le_rfl
  · refine htarget.mono ?_
    intro n hn
    have hh := hn.image' (Φ.partialDiffeomorph n).symm.contMDiffOn_toFun.continuousOn
    have heq : (Φ.partialDiffeomorph n).symm '' Φ.target n = Φ.source n := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (Φ.partialDiffeomorph n).map_target' hz
      · intro hy
        refine ⟨Φ.partialDiffeomorph n y, (Φ.partialDiffeomorph n).map_source' hy, ?_⟩
        exact (Φ.partialDiffeomorph n).left_inv hy
    change IsPathConnected (Φ.partialDiffeomorph n).source
    rwa [heq] at hh

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps
