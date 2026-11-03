module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Multilinear.PredualBasis
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Topology.VectorBundle.RankOneQuotient.UnitSphereCover

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Module Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.VectorBundle.RankOneQuotient

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : Type*} [TopologicalSpace B] [ChartedSpace E2 B] [IsManifold (𝓡 2) ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 2)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]

theorem unitMap_package_of_diffeomorph {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] (h1 : finrank ℝ F = 1)
    (hp : IsLocalHomeomorph (fun z : {z : TotalSpace F V // ‖z.2‖ = 1} => z.val.proj))
    (Φ : letI := coveringChartedSpace (H := E2) hp
      M ≃ₘ⟮IM, 𝓡 2⟯ {z : TotalSpace F V // ‖z.2‖ = 1}) :
    ContMDiff IM ((𝓡 2).prod 𝓘(ℝ, F)) ∞ (fun x => (Φ x).val) ∧
      (∀ x, ‖(Φ x).val.2‖ = 1) ∧ Function.Injective (fun x => (Φ x).val) ∧
      (∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ x, (Φ x).val = z) ∧
      IsLocalDiffeomorph IM (𝓡 2) ∞ (fun x => (Φ x).val.proj) := by
  let _ := coveringChartedSpace (H := E2) hp
  let _ : IsManifold (𝓡 2) ∞ {z : TotalSpace F V // ‖z.2‖ = 1} := unitSphere_isManifold hp
  refine ⟨(contMDiff_unitSphere_val (EB := E2) hp h1).comp Φ.contMDiff, fun x => (Φ x).property,
    Subtype.val_injective.comp Φ.injective, fun z hz => ⟨Φ.symm ⟨z, hz⟩, by simp⟩,
    fun x => IsLocalDiffeomorphAt.comp (P := B) (𝓡 2) (Φ.isLocalDiffeomorph x)
      (isLocalDiffeomorph_unitSphere_proj (EB := E2) hp (Φ x))⟩

end DifferentialGeometry.Geometry.Collapse.ZeroModel
