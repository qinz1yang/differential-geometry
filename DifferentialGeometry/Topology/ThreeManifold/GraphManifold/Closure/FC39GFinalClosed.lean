import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GFinalLanding
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GRimAssembly

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem exists_strongCertificate_GFIN (Pr : FC39Prepared W E) : Nonempty (StrongCertificate W E) :=
  strongCertificate_of_adapted_V1_GFIN Pr exists_adaptedEdgeRimDataV2_GRIM

theorem exists_strongCertificateV2_GFIN (Pr : FC39PreparedV2 W E) : Nonempty (StrongCertificate W E) :=
  strongCertificate_of_prepared_adapted_GFIN Pr exists_adaptedEdgeRimDataV2_GRIM

theorem exists_strongCertificate_of_rows_GFIN (Rw : FC39RowsV2 W E) : Nonempty (StrongCertificate W E) :=
  strongCertificate_of_adapted_GFIN Rw exists_adaptedEdgeRimDataV2_GRIM

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
