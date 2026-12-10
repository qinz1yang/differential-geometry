module

public import DifferentialGeometry.Geometry.Neck.NormalizedDatum.Defs
public import DifferentialGeometry.Topology.Manifold.OneManifold.UnitCircleCompactDomain
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.SphericalCutCore
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.PairedCuttingSphere
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.CutCoreCollar.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.CutCoreCollar.S2 := Metric.sphere (0 : CutCoreCollar.E3) 1
variable {ι M : Type*} {precision : ι → ℝ}

def cuttingCollarWidth (δ : ℝ) : ℝ := δ⁻¹ / 2

def collarRaw {δ : ℝ} (b : Bool) (q : FiniteCap.CutCoreCollar.S2 × Ico (0 : ℝ) (cuttingCollarWidth δ)) : FiniteCap.CutCoreCollar.S2 × ℝ :=
  (q.1, Topology.boolSign b + Topology.boolSign b * q.2.val)
theorem collarRaw_mem {δ : ℝ} (hδ : 0 < δ) (b : Bool)
    (q : FiniteCap.CutCoreCollar.S2 × Ico (0 : ℝ) (cuttingCollarWidth δ)) : collarRaw b q ∈ bufferedCylinder δ := by
  have hd := inv_pos.mpr hδ
  have ht := q.2.property
  change 0 ≤ q.2.val ∧ q.2.val < δ⁻¹ / 2 at ht
  change -δ⁻¹ - 1 < Topology.boolSign b + Topology.boolSign b * q.2.val ∧
    Topology.boolSign b + Topology.boolSign b * q.2.val < δ⁻¹ + 1
  cases b <;> norm_num [Topology.boolSign] <;> constructor <;> linarith [ht.1, ht.2]

def cuttingCollarCylinderMap {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    FiniteCap.CutCoreCollar.S2 × Ico (0 : ℝ) (cuttingCollarWidth δ) → bufferedCylinder δ :=
  fun q => ⟨collarRaw b q, collarRaw_mem hδ b q⟩

def cuttingCollarBand (δ : ℝ) (b : Bool) : Set (bufferedCylinder δ) :=
  {q | 0 < Topology.boolSign b * q.val.2 ∧ Topology.boolSign b * q.val.2 < 1 + cuttingCollarWidth δ}
end DifferentialGeometry.Topology.ThreeManifold.Surgery
