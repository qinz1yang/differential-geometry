module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open DifferentialGeometry.RicciFlow.LongTime

def hyperbolicOrThin_nonnegative {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M)
    (metric : (i : Fin D.components.count) →
      SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (thin : Fin D.components.count → Prop) (K : ℕ) (w : ℝ) (i : Fin D.components.count)
    (hnot : ¬ thin i) (hclosed : (D.component i).model.boundary (D.component i).Carrier = ∅)
    (hnn : SectionalBoundedBelow (metric i) 0) : HyperbolicOrThin D metric thin K w i :=
  .nonnegative hnot hclosed hnn

def hyperbolicOrThin_of_closed_dichotomy {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M)
    (metric : (i : Fin D.components.count) →
      SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (thin : Fin D.components.count → Prop) (K : ℕ) (w : ℝ) (i : Fin D.components.count)
    (hclosed : (D.component i).model.boundary (D.component i).Carrier = ∅)
    (hthin : thin i ↔ ¬ SectionalBoundedBelow (metric i) 0)
    (hcoll : ¬ SectionalBoundedBelow (metric i) 0 →
      ∀ p, volumeCollapsedAtCurvatureScale (metric i) w p) :
    HyperbolicOrThin D metric thin K w i := by
  by_cases h : SectionalBoundedBelow (metric i) 0
  · exact .nonnegative (fun ht => (hthin.mp ht) h) hclosed h
  · exact .thin (hthin.mpr h) (Or.inl ⟨hclosed, hcoll h⟩)

theorem hyperbolicOrThin_of_trichotomy {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M)
    (metric : (i : Fin D.components.count) →
      SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (thin : Fin D.components.count → Prop) (K : ℕ) (w : ℝ) (i : Fin D.components.count)
    (h : (¬ thin i ∧ ∃ geometry : D.carrier.InteriorGeometry (D.components.piece i),
            isHyperbolicInteriorGeometry geometry) ∨
         (thin i ∧ hasThinVolumeGeometry (D.component i) (metric i) K w) ∨
         (¬ thin i ∧ (D.component i).model.boundary (D.component i).Carrier = ∅ ∧
            SectionalBoundedBelow (metric i) 0)) :
    Nonempty (HyperbolicOrThin D metric thin K w i) := by
  rcases h with ⟨hn, g, hg⟩ | ⟨ht, hg⟩ | ⟨hn, hc, hs⟩
  · exact ⟨.hyperbolic hn g hg⟩
  · exact ⟨.thin ht hg⟩
  · exact ⟨.nonnegative hn hc hs⟩

end DifferentialGeometry.RicciFlow.LongTime
