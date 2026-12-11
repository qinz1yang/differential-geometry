module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldDescentOneCone
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometry

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

theorem filledPantsBlockGeometry_of_twoCone
    (htwo : ∀ (W : CompactCarrier.{u}) (d : Seifert.Data.SeifertData) (_ : SeifertBlock W d)
      (p₁ : ℕ) (q₁ : ℤ) (p₂ : ℕ) (q₂ : ℤ), d.ports = 1 → d.cones = [(p₁, q₁), (p₂, q₂)] →
      ¬ (p₁ = 2 ∧ p₂ = 2) →
      ∃ G : W.InteriorGeometry ⊤,
        letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
        letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
        G.model = ThurstonModel.hyperbolicProduct) :
    FilledPantsBlockGeometry.{u} :=
  filledPantsBlockGeometry_of_families
    (fun p q hp hpq => oneConeBlock_interiorGeometry p q hp hpq) htwo

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
