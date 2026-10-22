import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.OpenCoreAssembly
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.OpenCoreGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.OpenCoreMetric

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {H : FiniteVolumeHyperbolicModel.{u}}

def pieceInteriorTopDiffeo_CX1 (C : CompactCarrier.{u}) :
    Diffeomorph C.model C.model (C.pieceInterior ⊤) C.interior ∞ where
  toFun x := ⟨x.val, x.property.2⟩
  invFun x := ⟨x.val, trivial, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff C.interior _).mp contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (C.pieceInterior ⊤) _).mp contMDiff_subtype_val

def truncationInteriorDiffeo_CX1 (T : HyperbolicTruncation H) :
    letI := Manifold.interiorChartedSpace T.core.model ∞ (M := T.core.pieceInterior ⊤)
    letI := Manifold.interiorIsManifold T.core.model ∞ (M := T.core.pieceInterior ⊤)
    Diffeomorph (𝓡 3) (𝓡 3) (T.core.pieceInterior ⊤) H.Carrier ∞ := by
  let := Manifold.interiorChartedSpace T.core.model ∞ (M := T.core.pieceInterior ⊤)
  let := Manifold.interiorIsManifold T.core.model ∞ (M := T.core.pieceInterior ⊤)
  exact ((Manifold.interiorAtlasDiffeomorph T.core.model ∞
    (M := T.core.pieceInterior ⊤)).symm.trans (pieceInteriorTopDiffeo_CX1 T.core)).trans
      (openCoreDiffeo_CX1 T)

def truncationInteriorMetric_CX1 (T : HyperbolicTruncation H) :
    letI := Manifold.interiorChartedSpace T.core.model ∞ (M := T.core.pieceInterior ⊤)
    letI := Manifold.interiorIsManifold T.core.model ∞ (M := T.core.pieceInterior ⊤)
    SmoothRiemannianMetric (𝓡 3) (T.core.pieceInterior ⊤) := by
  let := Manifold.interiorChartedSpace T.core.model ∞ (M := T.core.pieceInterior ⊤)
  let := Manifold.interiorIsManifold T.core.model ∞ (M := T.core.pieceInterior ⊤)
  exact Diffeomorph.pullbackMetricCross H.metric (truncationInteriorDiffeo_CX1 T)

theorem truncationInteriorMetric_properties_CX1 (T : HyperbolicTruncation H) :
    letI := Manifold.interiorChartedSpace T.core.model ∞ (M := T.core.pieceInterior ⊤)
    letI := Manifold.interiorIsManifold T.core.model ∞ (M := T.core.pieceInterior ⊤)
    let g := truncationInteriorMetric_CX1 T
    hasConstantSectionalCurvature g (-(1 / 4 : ℝ)) ∧ RiemannianMetricComplete g ∧
      Integral.Measure.riemannianVolumeMeasure (𝓡 3) (T.core.pieceInterior ⊤) g univ =
        Integral.Measure.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric univ ∧
      Integral.Measure.riemannianVolumeMeasure (𝓡 3) (T.core.pieceInterior ⊤) g univ < ⊤ := by
  let := Manifold.interiorChartedSpace T.core.model ∞ (M := T.core.pieceInterior ⊤)
  let := Manifold.interiorIsManifold T.core.model ∞ (M := T.core.pieceInterior ⊤)
  exact hyperbolicMetric_pullback_CX1 H (truncationInteriorDiffeo_CX1 T)

def truncationInteriorGeometry_CX1 (T : HyperbolicTruncation H) :
    T.core.InteriorGeometry ⊤ := by
  let := Manifold.interiorChartedSpace T.core.model ∞ (M := T.core.pieceInterior ⊤)
  let := Manifold.interiorIsManifold T.core.model ∞ (M := T.core.pieceInterior ⊤)
  exact hyperbolicGeometricStructure (truncationInteriorMetric_CX1 T)
    (truncationInteriorMetric_properties_CX1 T).1
    (truncationInteriorMetric_properties_CX1 T).2.1
    (truncationInteriorMetric_properties_CX1 T).2.2.2

theorem hyperbolicInteriorGeometry_of_truncation_CX1 (T : HyperbolicTruncation H) :
    ∃ geometry : T.core.InteriorGeometry ⊤, isHyperbolicInteriorGeometry geometry :=
  ⟨truncationInteriorGeometry_CX1 T, rfl⟩

theorem hyperbolicAlternative_of_truncation_CX1 (T : HyperbolicTruncation H)
    {P : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3}
    (D : DifferentialGeometry.Topology.TorusDecomposition P)
    (metric : ∀ i, SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (thin : Fin D.components.count → Prop) (K : ℕ) (w : ℝ)
    (i : Fin D.components.count) (hnot : ¬ thin i)
    (e : Diffeomorph D.carrier.model T.core.model
      (D.carrier.pieceInterior (D.components.piece i)) T.core.interior ∞) :
    Nonempty (HyperbolicOrThin D metric thin K w i) :=
  hyperbolicAlternative_of_diffeomorph_CX1 H D metric thin K w i hnot
    (e.trans (openCoreDiffeo_CX1 T))

end DifferentialGeometry.RicciFlow.LongTime
