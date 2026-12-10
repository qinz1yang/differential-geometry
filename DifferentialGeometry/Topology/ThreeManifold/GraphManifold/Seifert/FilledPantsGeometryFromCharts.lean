module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryNormalise

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData}

section Standard

variable (p : ℕ) (q : ℤ) (hp : 2 ≤ p) (hpq : Int.gcd (p : ℤ) q = 1)

def oneConeGeometryOfCharts (C : BlockCharts.SeifertBlockCharts W d) (hports : d.ports = 2)
    (hcones : d.cones = [(p, q)])
    (hone : ∀ (p : ℕ) (q : ℤ) (hp : 2 ≤ p) (hpq : Int.gcd (p : ℤ) q = 1),
      ∃ G : (oneConeStandardCarrier.{u} p q hp hpq).InteriorGeometry ⊤,
        letI := Manifold.interiorChartedSpace (oneConeStandardCarrier.{u} p q hp hpq).model ∞
          (M := (oneConeStandardCarrier.{u} p q hp hpq).pieceInterior ⊤)
        letI := Manifold.interiorIsManifold (oneConeStandardCarrier.{u} p q hp hpq).model ∞
          (M := (oneConeStandardCarrier.{u} p q hp hpq).pieceInterior ⊤)
        G.model = ThurstonModel.hyperbolicProduct) :
    W.InteriorGeometry ⊤ :=
  oneConeInteriorGeometryOfCharts p q hp hpq C hports hcones (Classical.choose (hone p q hp hpq))

theorem oneConeGeometryOfCharts_model (C : BlockCharts.SeifertBlockCharts W d) (hports : d.ports = 2)
    (hcones : d.cones = [(p, q)])
    (hone : ∀ (p : ℕ) (q : ℤ) (hp : 2 ≤ p) (hpq : Int.gcd (p : ℤ) q = 1),
      ∃ G : (oneConeStandardCarrier.{u} p q hp hpq).InteriorGeometry ⊤,
        letI := Manifold.interiorChartedSpace (oneConeStandardCarrier.{u} p q hp hpq).model ∞
          (M := (oneConeStandardCarrier.{u} p q hp hpq).pieceInterior ⊤)
        letI := Manifold.interiorIsManifold (oneConeStandardCarrier.{u} p q hp hpq).model ∞
          (M := (oneConeStandardCarrier.{u} p q hp hpq).pieceInterior ⊤)
        G.model = ThurstonModel.hyperbolicProduct) :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
    (oneConeGeometryOfCharts p q hp hpq C hports hcones hone).model =
      ThurstonModel.hyperbolicProduct :=
  (oneConeInteriorGeometryOfCharts_model p q hp hpq C hports hcones _).trans
    (Classical.choose_spec (hone p q hp hpq))

end Standard

def Data.SeifertData.firstConeOrder (d : SeifertData) : ℕ := (d.cones.headD (0, 0)).1

def Data.SeifertData.firstConeTwist (d : SeifertData) : ℤ := (d.cones.headD (0, 0)).2

theorem Data.SeifertData.cones_eq_firstCone (h : ∃ p : ℕ, ∃ q : ℤ, d.cones = [(p, q)]) :
    d.cones = [(d.firstConeOrder, d.firstConeTwist)] := by
  obtain ⟨p, q, hpq⟩ := h
  simp [SeifertData.firstConeOrder, SeifertData.firstConeTwist, hpq]

def oneConeGeometryOfData (C : BlockCharts.SeifertBlockCharts W d) (hports : d.ports = 2)
    (hcone : ∃ p : ℕ, ∃ q : ℤ, d.cones = [(p, q)])
    (hone : ∀ (p : ℕ) (q : ℤ) (hp : 2 ≤ p) (hpq : Int.gcd (p : ℤ) q = 1),
      ∃ G : (oneConeStandardCarrier.{u} p q hp hpq).InteriorGeometry ⊤,
        letI := Manifold.interiorChartedSpace (oneConeStandardCarrier.{u} p q hp hpq).model ∞
          (M := (oneConeStandardCarrier.{u} p q hp hpq).pieceInterior ⊤)
        letI := Manifold.interiorIsManifold (oneConeStandardCarrier.{u} p q hp hpq).model ∞
          (M := (oneConeStandardCarrier.{u} p q hp hpq).pieceInterior ⊤)
        G.model = ThurstonModel.hyperbolicProduct) :
    W.InteriorGeometry ⊤ :=
  oneConeGeometryOfCharts d.firstConeOrder d.firstConeTwist
    (Seifert.Data.SeifertData.two_le_of_oneCone (Seifert.Data.SeifertData.cones_eq_firstCone hcone))
    (Seifert.Data.SeifertData.gcd_of_oneCone (Seifert.Data.SeifertData.cones_eq_firstCone hcone)) C hports
    (Seifert.Data.SeifertData.cones_eq_firstCone hcone) hone

theorem oneConeGeometryOfData_model (C : BlockCharts.SeifertBlockCharts W d) (hports : d.ports = 2)
    (hcone : ∃ p : ℕ, ∃ q : ℤ, d.cones = [(p, q)])
    (hone : ∀ (p : ℕ) (q : ℤ) (hp : 2 ≤ p) (hpq : Int.gcd (p : ℤ) q = 1),
      ∃ G : (oneConeStandardCarrier.{u} p q hp hpq).InteriorGeometry ⊤,
        letI := Manifold.interiorChartedSpace (oneConeStandardCarrier.{u} p q hp hpq).model ∞
          (M := (oneConeStandardCarrier.{u} p q hp hpq).pieceInterior ⊤)
        letI := Manifold.interiorIsManifold (oneConeStandardCarrier.{u} p q hp hpq).model ∞
          (M := (oneConeStandardCarrier.{u} p q hp hpq).pieceInterior ⊤)
        G.model = ThurstonModel.hyperbolicProduct) :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
    (oneConeGeometryOfData C hports hcone hone).model = ThurstonModel.hyperbolicProduct :=
  oneConeGeometryOfCharts_model _ _ _ _ C hports _ hone

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
