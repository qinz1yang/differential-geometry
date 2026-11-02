import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPremises
import DifferentialGeometry.Geometry.Metric.ForwardTransfer
import DifferentialGeometry.Geometry.Boundary.InteriorCompletion

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold Bundle
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

section Interior

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable (W : CompactCarrier.{u})

attribute [local instance] interiorCharted interiorManifold

theorem coe_pieceInterior_top :
    ((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) : Set W.Carrier) =
      W.model.interior W.Carrier :=
  DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top W

variable (g : SmoothRiemannianMetric W.model W.Carrier)

section Inclusion

variable [Nonempty (W.pieceInterior ⊤)]

end Inclusion

theorem upperSemicontinuous_distanceToBoundary :
    UpperSemicontinuous (distanceToBoundary W g) :=
  (DifferentialGeometry.Geometry.Boundary.upperSemicontinuous_distanceToBoundary W g).1

theorem mem_interior_of_distanceToBoundary_pos {y : W.Carrier}
    (hy : 0 < distanceToBoundary W g y) : y ∈ W.model.interior W.Carrier := by
  change W.model.IsInteriorPoint y
  exact (DifferentialGeometry.Geometry.Boundary.upperSemicontinuous_distanceToBoundary W g).2.1
    y hy

theorem isCompact_le_distanceToBoundary {c : ℝ} (hc : 0 < c) :
    IsCompact {x : W.pieceInterior ⊤ | ENNReal.ofReal c ≤ distanceToBoundary W g x} :=
  (DifferentialGeometry.Geometry.Boundary.upperSemicontinuous_distanceToBoundary W g).2.2.1 c hc

theorem exists_interior_completion :
    ∃ ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤),
      RiemannianMetricComplete (I := 𝓡 3) ĝ ∧
      (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ distanceToBoundary W g x →
        ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x) ∧
      ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
        (pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v := by
  obtain ⟨ĝ, hcomplete, heq, -, hle, -⟩ :=
    DifferentialGeometry.Geometry.Boundary.exists_complete_metric_eqOn_ge_distanceToBoundary W g
      (a := 5) (by norm_num)
  exact ⟨ĝ, hcomplete, heq, hle⟩

theorem ofReal_five_lt_distanceToBoundary {p x : W.Carrier} {r : ℝ} (hr : 0 ≤ r)
    (hp : ENNReal.ofReal (r + 5) ≤ distanceToBoundary W g p)
    (hx : x ∈ riemannianBallOf g p r) :
    ENNReal.ofReal 5 < distanceToBoundary W g x :=
  (DifferentialGeometry.Geometry.Boundary.upperSemicontinuous_distanceToBoundary W g).2.2.2.2
    p x r 5 hr (by norm_num) hp hx

theorem exists_interior_completion_metric [ConnectedSpace W.Carrier] :
    ∃ ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤),
      (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ distanceToBoundary W g x →
        ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x) ∧
      have := Seifert.connectedSpace_pieceInterior_top W
      letI := inducedMetricSpace ĝ
      CompleteSpace (W.pieceInterior ⊤) ∧
        (∀ a b : W.pieceInterior ⊤, riemannianEDistOf ĝ a b = ENNReal.ofReal (dist a b)) ∧
        ∀ a b : W.pieceInterior ⊤, riemannianEDistOf g a.val b.val ≤ ENNReal.ofReal (dist a b) := by
  obtain ⟨ĝ, -, heq, -, -, hdist⟩ :=
    DifferentialGeometry.Geometry.Boundary.exists_complete_metric_eqOn_ge_distanceToBoundary W g
      (a := 5) (by norm_num)
  exact ⟨ĝ, heq, hdist⟩

end Interior

end DifferentialGeometry.Geometry.Collapse
