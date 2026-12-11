module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RoundFlowScalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalKappaGap

public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open DifferentialGeometry.Topology.ThreeManifold.CapCore (ThreeSpaceModel)
open DifferentialGeometry.Topology.Homotopy.LoopModel
universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_universal_normalized_ancient_curvature_bounds :
    ∃ C : ℝ → ℝ, (∀ A, 0 < C A) ∧
      ∀ (kappa : ℝ) (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval),
        IsAncientKappaSolution kappa F → PointedFlowScalarAtBase F 1 →
          ∀ A : ℝ, ∀ y : F.M,
            riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric 0) F.basepoint y ≤
              ENNReal.ofReal A → ∀ t : ℝ, t ≤ 0 → F.rmNormSq t y ≤ C A := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  obtain ⟨B, hB, hbound⟩ := exists_normalized_klim_local_curvature_constants
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hdim universalKappaConstant
  refine ⟨fun A => 3 * (max 1 (B A)) ^ 2, fun A => by positivity, ?_⟩
  intro kappa F hF hbase A y hy t ht
  rcases ancientKappaThree_universal_kappa_gap F hF hdim with hround | huniversal
  · have hK := ancientKappaThree_toKLim F hF hdim
    have hterminal : F.S.scalar 0 y ≤ 1 := by
      rw [sphericalSpaceFormFlow_scalar_eq F hround le_rfl y F.basepoint]
      exact (show F.S.scalar 0 F.basepoint = 1 from hbase).le
    have h := hK.rmNormSq_le_of_terminal_scalar_le F hdim ht y hterminal
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (le_max_left 1 (B A)) 2) (by norm_num))
  · have h := (hbound DifferentialGeometry.Geometry.Neck.ancientTimeInterval F (ancientKappaThree_toKLim F huniversal hdim)
      hbase A y hy t ht).2
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hB A).le (le_max_right 1 (B A)) 2) (by norm_num))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
