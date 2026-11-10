module

public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas

@[expose] public section

noncomputable section

open scoped _root_.Manifold ContDiff

local instance leviCivitaConnection_isContMDiff_alias015_Nonpositive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) ∞ :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_isContMDiff (I := I) g

open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
theorem inner_riemannOp_le_zero_of_hasConstantSectionalCurvature_nonpos
    {g : SmoothRiemannianMetric I M} {κ : ℝ}
    (hg : HasConstantSectionalCurvature g κ) (hκ : κ ≤ 0) (x : M)
    (v Y : TangentSpace I x) :
    g.inner x (riemannOp (leviCivitaConnection g) x v Y Y) v ≤ 0 := by
  have h := riemannOp_eq_smul_of_hasConstantSectionalCurvature hg x v Y Y
  rw [show riemannOp (leviCivitaConnection (I := I) g) x v Y Y =
      κ • (g.inner x Y Y • v - g.inner x v Y • Y) by
    simpa only [LeviCivita_eq_leviCivitaConnection] using h]
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
  rw [g.symm x Y v]
  have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x v Y
  have hnonneg : 0 ≤ g.inner x Y Y * g.inner x v v - g.inner x v Y * g.inner x v Y := by
    nlinarith [hcs]
  exact mul_nonpos_of_nonpos_of_nonneg hκ hnonneg

end Curvature
end Geometry
end DifferentialGeometry

end
