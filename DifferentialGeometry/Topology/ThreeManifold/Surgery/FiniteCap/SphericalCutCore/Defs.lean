module

public import Mathlib.Topology.Separation.Hausdorff
public import DifferentialGeometry.Geometry.Neck.RecenteringChart

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.SphericalCutCore.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.SphericalCutCore.S2 := Metric.sphere (0 : SphericalCutCore.E3) 1

def centralDomain (δ : ℝ) : Set (bufferedCylinder δ) := {q | q.val.2 ∈ Ioo (-1 : ℝ) 1}

def closedCentralDomain (δ : ℝ) : Set (bufferedCylinder δ) := {q | q.val.2 ∈ Icc (-1 : ℝ) 1}

variable {M : Type*} [TopologicalSpace M] {δ : ℝ}

def removedSlab (f : bufferedCylinder δ → M) : Set M := f '' centralDomain δ

def closedSlab (f : bufferedCylinder δ → M) : Set M := f '' closedCentralDomain δ

def cutFaces (hδ : 0 < δ) (f : bufferedCylinder δ → M) : Set M :=
  range (fun y : FiniteCap.SphericalCutCore.S2 => f ⟨(y, -1), offset_mem_bufferedCylinder hδ (by norm_num) y⟩) ∪
    range (fun y : FiniteCap.SphericalCutCore.S2 => f ⟨(y, 1), offset_mem_bufferedCylinder hδ (by norm_num) y⟩)

variable {ι : Type*} {precision : ι → ℝ}

def cutCore (f : ∀ i : ι, bufferedCylinder (precision i) → M) : Set M :=
  (⋃ i, removedSlab (f i))ᶜ

section ActualNeckFamily
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def neckAmbientMap (U : Opens M) {g : SmoothRiemannianMetric I U} {x₀ : U} {k : ℕ}
    (d : normalizedDatum g x₀ δ k) : bufferedCylinder δ → M := fun q => (d.map q : M)
end ActualNeckFamily

end DifferentialGeometry.Topology.ThreeManifold.Surgery
