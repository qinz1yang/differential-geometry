module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimFibreSmoothType
public import DifferentialGeometry.Topology.Manifold.AddCircle.Circle
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MixedBoundary
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Function Metric WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "𝓘S" => 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ)

universe u

def sphereClosureSphereDiffeomorph :
    Metric.sphere (0 : E3) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯ ClosureSphere.{u} :=
  uliftDiffeomorph (𝓡 2) SphereTwo

def addTorusDiffeomorph :
    (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), torusModel⟯ Torus :=
  { toEquiv := AddCircle.diffeomorphCircle.toEquiv.prodCongr AddCircle.diffeomorphCircle.toEquiv
    contMDiff_toFun := (AddCircle.diffeomorphCircle.contMDiff.comp contMDiff_fst).prodMk
      (AddCircle.diffeomorphCircle.contMDiff.comp contMDiff_snd)
    contMDiff_invFun := (AddCircle.diffeomorphCircle.symm.contMDiff.comp contMDiff_fst).prodMk
      (AddCircle.diffeomorphCircle.symm.contMDiff.comp contMDiff_snd) }

end DifferentialGeometry.Geometry.Collapse
