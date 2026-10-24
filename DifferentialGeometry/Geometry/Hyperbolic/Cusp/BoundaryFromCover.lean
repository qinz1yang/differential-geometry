/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import DifferentialGeometry.Geometry.Hyperbolic.Cusp.Cover
import DifferentialGeometry.Geometry.Hyperbolic.Cusp.FundamentalGroup
import DifferentialGeometry.Geometry.Hyperbolic.Cusp.Incompressibility

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold

namespace DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation

variable {H : FiniteVolumeHyperbolicModel}

theorem boundary_incompressible_of_curvature_identity (Tr : HyperbolicTruncation H)
    (hsec : ∀ (x : H.Carrier) (X Y : TangentSpace (𝓡 3) x),
      Geometry.Curvature.metricRm04StandardAt H.metric x X Y Y X =
        -(1 / 4 : ℝ) * (H.metric.inner x X X * H.metric.inner x Y Y -
          H.metric.inner x X Y * H.metric.inner x X Y)) :
    Tr.boundary.incompressible := by
  have _ := hsec
  exact Tr.boundary_incompressible

end DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation
