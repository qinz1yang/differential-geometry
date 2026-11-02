import DifferentialGeometry.Analysis.Elliptic.Euclidean.RayleighBasics
import DifferentialGeometry.External.DeGiorgi.PositivePart
import DifferentialGeometry.External.DeGiorgi.WeakFormulation.CoefficientOperator
import DifferentialGeometry.Analysis.Sobolev.Euclidean.PositivePart

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace DeGiorgi
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem posPart_h01 {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {u : V → ℝ}
    (hu0 : MemW01p 2 u Ω) :
    MemW01p 2 (fun x => max (u x) 0) Ω ∧
      ∃ hp : MemW1pWitness 2 (fun x => max (u x) 0) Ω,
        ∀ x, hp.weakGrad x = if 0 < u x then (h01Wit hu0).weakGrad x else 0 := by
  exact exists_posPart_memW01p hΩ hΩb hu0

theorem exists_abs_h01 {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {u : V → ℝ}
    (hu0 : MemW01p 2 u Ω) (hu : MemW1pWitness 2 u Ω) :
    MemW01p 2 (fun x => |u x|) Ω ∧ ∃ ha : MemW1pWitness 2 (fun x => |u x|) Ω,
      (∫ x in Ω, ‖ha.weakGrad x‖ ^ 2) = ∫ x in Ω, ‖hu.weakGrad x‖ ^ 2 := by
  exact exists_abs_memW01p hΩ hΩb hu0 hu

end DeGiorgi
