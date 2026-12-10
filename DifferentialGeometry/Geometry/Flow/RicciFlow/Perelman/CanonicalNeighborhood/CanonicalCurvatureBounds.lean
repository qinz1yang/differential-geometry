module

public import DifferentialGeometry.Geometry.Curvature.Metric.PoincareStandardGeometricFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalStrictBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactCanonicalCover

public section

section CanonicalRegionBounds

set_option autoImplicit false

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps C1 C2 t : ℝ} {p : M}

theorem CanonicalWitness.scalar_le_on_union_region
    (witness : CanonicalWitness S D eps C1 C2 p t)
    {W V : Set M} (hV : V ⊆ W ∪ witness.domain.carrier) (hp : p ∈ W)
    {B : ℝ} (hB : ∀ x ∈ W, S.scalar t x ≤ B) :
    ∀ x ∈ V, S.scalar t x ≤ C2 * B := by
  have hC2 := witness.one_le_comparison_constant
  have hBpos : 0 < B := witness.Q_pos.trans_le (hB p hp)
  have hBmul : B ≤ C2 * B := le_mul_of_one_le_left hBpos.le hC2
  intro x hx
  rcases hV hx with hxW | hxV
  · exact (hB x hxW).trans hBmul
  · exact (witness.scalar_bounds x hxV).2.trans
      (mul_le_mul_of_nonneg_left (hB p hp) (zero_le_one.trans hC2))

theorem CanonicalWitness.scalar_le_sq_mul_at_mem_domain
    (witness : CanonicalWitness S D eps C1 C2 p t) {anchor : M}
    (hanchor : anchor ∈ witness.domain.carrier) :
    ∀ x ∈ witness.domain.carrier, S.scalar t x ≤ C2 ^ 2 * S.scalar t anchor := by
  have hC2 : 0 < C2 := zero_lt_one.trans_le witness.one_le_comparison_constant
  have hcenter : S.scalar t p ≤ C2 * S.scalar t anchor := by
    have h := mul_le_mul_of_nonneg_left (witness.scalar_bounds anchor hanchor).1 hC2.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hC2.ne', one_mul] using h
  intro x hx
  have h := (witness.scalar_bounds x hx).2.trans (mul_le_mul_of_nonneg_left hcenter hC2.le)
  nlinarith

theorem CanonicalWitness.scalar_le_max_on_union_region_of_anchor
    (witness : CanonicalWitness S D eps C1 C2 p t)
    {W V : Set M} (hV : V ⊆ W ∪ witness.domain.carrier)
    {anchor : M} (hanchor : anchor ∈ witness.domain.carrier)
    {B : ℝ} (hB : ∀ x ∈ W, S.scalar t x ≤ B) :
    ∀ x ∈ V, S.scalar t x ≤ max B (C2 ^ 2 * S.scalar t anchor) := by
  intro x hx
  rcases hV hx with hxW | hxV
  · exact (hB x hxW).trans (le_max_left _ _)
  · exact (witness.scalar_le_sq_mul_at_mem_domain hanchor x hxV).trans (le_max_right _ _)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end CanonicalRegionBounds

section RoundComponentCurvature

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood (RoundComponent)

universe u v

theorem admitsConstantPositiveSectionalCurvature_of_roundComponent
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M.Carrier)}
    {eps : ℝ} {x : M.Carrier} {t : ℝ}
    (R : RoundComponent
      S eps x t Set.univ) :
    admitsConstantPositiveSectionalCurvature (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M.Carrier) := by
  let _ : TopologicalSpace R.Z := R.topology
  let _ : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace R.Z := R.charted
  let _ : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ R.Z := R.smooth
  let _ : T2Space R.Z := R.t2
  let _ : CompactSpace R.Z := R.compact
  let _ : ConnectedSpace R.Z := R.connected
  have hZ : constantPositiveSectionalCurvatureMetric R.metric := by
    apply (constantPositiveSectionalCurvatureMetric_iff _).2
    refine ⟨1 / 6, by norm_num, fun z v w hLI => ?_⟩
    have hvec : (fun i : Fin 4 => ![v, w, w, v] i) = vec4 v w w v := by
      funext i
      fin_cases i <;> rfl
    rw [DifferentialGeometry.Geometry.Curvature.Riemann.sectionalCurvature_eq_metricRm04StandardAt_div,
      DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt_apply, ← hvec,
      R.constant_curvature z v w]
    have hden : 0 < R.metric.inner z v v * R.metric.inner z w w - (R.metric.inner z v w) ^ 2 := by
      simpa only [DifferentialGeometry.Geometry.Curvature.Riemann.sectionalCurvatureDenominator_def]
        using Riemann.sectionalCurvatureDenominator_pos_of_linearIndependent
          (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := R.Z) R.metric z v w hLI
    field_simp [ne_of_gt hden]
  exact ⟨DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric R.metric
      (diffeomorphOfPartialDiffeomorphUniv R.map R.source_eq R.target_eq).symm,
    constantPositiveSectionalCurvatureMetric_pullback R.metric hZ
      (diffeomorphOfPartialDiffeomorphUniv R.map R.source_eq R.target_eq).symm⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end RoundComponentCurvature
