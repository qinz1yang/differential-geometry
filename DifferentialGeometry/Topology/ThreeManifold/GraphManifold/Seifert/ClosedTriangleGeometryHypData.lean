module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSpec
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Rat
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.Rat
import all Mathlib.Algebra.Star.Rat
import all Mathlib.Data.Rat.Cast.Defs
import all Mathlib.Algebra.Order.Star.Rat
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace Data.SeifertData

variable (d : SeifertData)

theorem closedConnectionModel_of_hyp (hχ : d.orbChi < 0) :
    d.closedConnectionModel = if d.euler = 0 then .hyperbolicProduct else .universalSL2 := by
  unfold closedConnectionModel
  simp only [not_lt.mpr hχ.le, hχ.ne]
  rfl

theorem closedConnectionModel_hyp_cases (hχ : d.orbChi < 0) :
    d.closedConnectionModel = .hyperbolicProduct ∨ d.closedConnectionModel = .universalSL2 := by
  rw [d.closedConnectionModel_of_hyp hχ]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem closedConnectionModel_baseCurvature_of_hyp (hχ : d.orbChi < 0) :
    d.closedConnectionModel.baseCurvature = -1 := by
  rcases d.closedConnectionModel_hyp_cases hχ with h | h <;> rw [h] <;> rfl

theorem closedConnectionModel_baseCurvature_le_of_hyp (hχ : d.orbChi < 0) :
    d.closedConnectionModel.baseCurvature ≤ 0 := by
  rw [d.closedConnectionModel_baseCurvature_of_hyp hχ]
  norm_num

theorem closedConnectionModel_connectionCurvature_of_hyp (hχ : d.orbChi < 0) :
    d.closedConnectionModel.connectionCurvature = if d.euler = 0 then 0 else 1 := by
  rw [d.closedConnectionModel_of_hyp hχ]
  split_ifs <;> rfl

end Data.SeifertData

namespace BlockCharts.SeifertBlockCharts

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3)

theorem sum_inv_holeOrder_of_hyp (hχ : d.orbChi < 0) :
    (1 / (C.holeOrder hc h3 1 : ℝ) + 1 / C.holeOrder hc h3 2 + 1 / C.holeOrder hc h3 0) < 1 := by
  have h := C.orbChi_eq_holes hc h3
  rw [Fin.sum_univ_three] at h
  have hq : (1 / (C.holeOrder hc h3 1 : ℚ) + 1 / C.holeOrder hc h3 2 +
      1 / C.holeOrder hc h3 0) < 1 := by linarith only [h, hχ]
  have := (Rat.cast_lt (K := ℝ)).mpr hq
  push_cast at this
  exact this

def closedHypShape (hχ : d.orbChi < 0) : CompactShape where
  curv := .hyperbolic
  p₁ := C.holeOrder hc h3 1
  p₂ := C.holeOrder hc h3 2
  p₃ := C.holeOrder hc h3 0
  two_le_p₁ := C.two_le_holeOrder hc h3 1
  two_le_p₂ := C.two_le_holeOrder hc h3 2
  two_le_p₃ := C.two_le_holeOrder hc h3 0
  angle_cond := Or.inl ⟨rfl, C.sum_inv_holeOrder_of_hyp hc h3 hχ⟩

theorem closedHypShape_curv (hχ : d.orbChi < 0) :
    (C.closedHypShape hc h3 hχ).curv = .hyperbolic := rfl

end BlockCharts.SeifertBlockCharts

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
