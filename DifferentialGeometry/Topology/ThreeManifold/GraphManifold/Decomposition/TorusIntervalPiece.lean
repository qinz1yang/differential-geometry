module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFacesParams
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open DifferentialGeometry.Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

abbrev TorusIccModel : Type :=
  ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    (EuclideanHalfSpace 1)

def torusIccCoordinates :
    ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
  (Decomposition.torusModelLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans
    euclideanHalfSpaceProdCoordinates

def torusIccHomeomorph : TorusIccModel ≃ₜ EuclideanHalfSpace 3 :=
  (Decomposition.torusModelHomeomorph.prodCongr (Homeomorph.refl (EuclideanHalfSpace 1))).trans
    euclideanHalfSpaceProdHomeomorph

theorem torusIccHomeomorph_compat (x : TorusIccModel) :
    (𝓡∂ 3) (torusIccHomeomorph x) = torusIccCoordinates ((torusModel.prod (𝓡∂ 1)) x) :=
  rfl

@[instance_reducible]
def torusIccChartedSpace : ChartedSpace (EuclideanHalfSpace 3) (Torus × Icc (0 : ℝ) 1) :=
  chartedSpaceTransHomeomorph (M := Torus × Icc (0 : ℝ) 1) torusIccHomeomorph

theorem torusIcc_isManifold :
    letI := torusIccChartedSpace
    IsManifold (𝓡∂ 3) ∞ (Torus × Icc (0 : ℝ) 1) :=
  isManifold_transHomeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) torusIccHomeomorph
    torusIccCoordinates torusIccHomeomorph_compat

def torusIccProdDiffeomorph :
    letI := torusIccChartedSpace
    (Torus × Icc (0 : ℝ) 1) ≃ₘ⟮𝓡∂ 3, torusModel.prod (𝓡∂ 1)⟯ (Torus × Icc (0 : ℝ) 1) := by
  letI := torusIccChartedSpace
  exact
    { toEquiv := Equiv.refl _
      contMDiff_toFun :=
        (contMDiff_chartedSpaceTransHomeomorph_source_iff (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3)
          torusIccHomeomorph torusIccCoordinates torusIccHomeomorph_compat
          (torusModel.prod (𝓡∂ 1))).mpr contMDiff_id
      contMDiff_invFun :=
        (contMDiff_chartedSpaceTransHomeomorph_iff (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3)
          torusIccHomeomorph torusIccCoordinates torusIccHomeomorph_compat
          (torusModel.prod (𝓡∂ 1))).mpr contMDiff_id }

section TorusIntervalPiece

local instance torusIccCharts :
    ChartedSpace (EuclideanHalfSpace 3) (Torus × Icc (0 : ℝ) 1) :=
  torusIccChartedSpace

local instance torusIccSmooth : IsManifold (𝓡∂ 3) ∞ (Torus × Icc (0 : ℝ) 1) :=
  torusIcc_isManifold

variable {W : CompactCarrier.{0}} (F : Torus × Icc (0 : ℝ) 1 → W.Carrier)
  (hF : ContMDiff (torusModel.prod (𝓡∂ 1)) W.model ∞ F)
  (hFb : ∀ p, Bijective (mfderiv (torusModel.prod (𝓡∂ 1)) W.model F p)) (hFi : Injective F)

def torusIntervalPiece : PieceEmbedding W where
  Piece := Torus × Icc (0 : ℝ) 1
  map := F
  smooth := hF.comp torusIccProdDiffeomorph.contMDiff
  mfderiv_bijective q := by
    let d := torusIccProdDiffeomorph
    change Bijective (mfderiv (𝓡∂ 3) W.model (F ∘ d) q)
    rw [mfderiv_comp q (hF.mdifferentiableAt (by simp)) (d.contMDiff.mdifferentiableAt (by simp))]
    exact (hFb (d q)).comp (d.mfderivToContinuousLinearEquiv (by simp) q).bijective
  injective := hFi

def torusIntervalPieceDiffeo :
    (Torus × Icc (0 : ℝ) 1) ≃ₘ⟮torusModel.prod (𝓡∂ 1), 𝓡∂ 3⟯
      (torusIntervalPiece F hF hFb hFi).Piece :=
  torusIccProdDiffeomorph.symm

theorem torusIntervalPiece_map_diffeo (p : Torus × Icc (0 : ℝ) 1) :
    (torusIntervalPiece F hF hFb hFi).map (torusIntervalPieceDiffeo F hF hFb hFi p) = F p :=
  rfl

theorem range_torusIntervalPiece : range (torusIntervalPiece F hF hFb hFi).map = range F :=
  rfl

end TorusIntervalPiece

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
