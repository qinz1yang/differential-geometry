module

import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.DiscCoreSurfaceSoulTypes
public import DifferentialGeometry.Geometry.Collapse.ZeroModel.DiscCoreTypes
public import DifferentialGeometry.Geometry.Collapse.ZeroModel.TwistedZeroModels
@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Module
open scoped ContDiff Topology Manifold
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

open DifferentialGeometry.Topology DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.Manifold

universe u uEB uHB uB uF uV uEN uHN uN

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

local instance ballChartsBd : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmoothBd : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

section Boundary

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {N : Type*} [TopologicalSpace N]

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] in
theorem nonempty_homeomorph_unitSphere_of_unit_map [T2Space (TotalSpace F V)] {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (ν : X → TotalSpace F V) (hν : Continuous ν)
    (hνS : ∀ p, ‖(ν p).2‖ = 1) (hνinj : Injective ν)
    (hνsurj : ∀ z : TotalSpace F V, ‖z.2‖ = 1 → ∃ p, ν p = z) :
    Nonempty (X ≃ₜ {z : TotalSpace F V // ‖z.2‖ = 1}) := by
  let g : X → {z : TotalSpace F V // ‖z.2‖ = 1} := fun p => ⟨ν p, hνS p⟩
  have hginj : Injective g := fun p q h => hνinj (congrArg Subtype.val h)
  have hgsurj : Surjective g := by
    rintro ⟨z, hz⟩
    obtain ⟨p, hp⟩ := hνsurj z hz
    exact ⟨p, Subtype.ext hp⟩
  exact ⟨(hν.subtype_mk hνS).homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hginj, hgsurj⟩)⟩

end Boundary

end DifferentialGeometry.Geometry.Collapse.ZeroModel
