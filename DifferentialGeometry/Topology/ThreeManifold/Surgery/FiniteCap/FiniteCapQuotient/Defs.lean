module

public import DifferentialGeometry.Topology.Attachment.Defs
public import DifferentialGeometry.Topology.Manifold.Attachment.RadialCap
public import DifferentialGeometry.Topology.Manifold.OneManifold.UnitCircleCompactDomain
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.SphericalCutCore
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.PairedCuttingSphere

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Geometry.Neck
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCapQuotient.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCapQuotient.Cap (L : ℝ) := {x : FiniteCapQuotient.E3 // ‖x‖ ≤ L}

abbrev IndexedCaps (ι : Type*) (L : ℝ) := Σ _b : ι × Bool, FiniteCapQuotient.Cap L

def indexedCapBoundary {ι : Type*} {L : ℝ} (hL : 0 < L) : CuttingSpheres ι → IndexedCaps ι L :=
  fun p => ⟨p.1, radialCapBoundary hL p.2⟩

variable {ι M : Type*} {precision : ι → ℝ} {L : ℝ}

abbrev FiniteCapQuotient (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
    (f : ∀ i : ι, bufferedCylinder (precision i) → M) (hf : ∀ i, Injective (f i))
    (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j)))) :=
  AdjunctionSpace (indexedCapBoundary hL) (cuttingSphereAttachment hδ f hf hdisj)

def finiteCapInclusion (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
    (f : ∀ i : ι, bufferedCylinder (precision i) → M) (hf : ∀ i, Injective (f i))
    (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j)))) :
    IndexedCaps ι L → FiniteCapQuotient hL hδ f hf hdisj :=
  adjunctionCell (indexedCapBoundary hL) (cuttingSphereAttachment hδ f hf hdisj)

def finiteCoreInclusion (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
    (f : ∀ i : ι, bufferedCylinder (precision i) → M) (hf : ∀ i, Injective (f i))
    (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j)))) :
    cutCore f → FiniteCapQuotient hL hδ f hf hdisj :=
  adjunctionLower (i := indexedCapBoundary hL) (cuttingSphereAttachment hδ f hf hdisj)

end DifferentialGeometry.Topology.ThreeManifold.Surgery
