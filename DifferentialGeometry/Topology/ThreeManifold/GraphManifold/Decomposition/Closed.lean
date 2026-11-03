module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Landing
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Rim

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem exists_rimProductCertificate (Pr : Prepared W E) : Nonempty (StrongCertificate W E) :=
  strongCertificate_of_adapted_prepared Pr exists_adaptedEdgeRimData

theorem exists_strongCertificate (Pr : PreparedGraphManifoldRows W E) : Nonempty (StrongCertificate W E) :=
  strongCertificate_of_prepared_adapted Pr exists_adaptedEdgeRimData

theorem exists_strongCertificate_of_rows (Rw : Rows W E) : Nonempty (StrongCertificate W E) :=
  strongCertificate_of_adapted Rw exists_adaptedEdgeRimData

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
