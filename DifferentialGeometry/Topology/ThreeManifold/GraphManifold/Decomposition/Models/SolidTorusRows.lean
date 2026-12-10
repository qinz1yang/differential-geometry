module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCircleCut
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusEdgeBundle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRows

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def slimPieces : SlimPieces Wc ballZeroDomainsL RadialTorusCores.radialCuspCores where
  count := 0
  piece j := j.elim0
  model j := j.elim0
  disjoint j := j.elim0
  endFace e := e.1.1.elim0
  endFace_eq e := e.1.1.elim0
  endFace_exhausted j := j.elim0
  endKind e := e.1.1.elim0
  endFn e := e.1.1.1.elim0
  endNear e := e.1.1.1.elim0
  endNear_interior e := e.1.1.1.elim0
  endFn_smooth e := e.1.1.1.elim0
  endFn_regular e := e.1.1.1.elim0
  endFn_level e := e.1.1.1.elim0
  endFn_eq e := e.1.1.1.elim0

def slimCut : SlimCutPieces (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL)
    (SolidTorusEdgeBase.cutChoice ballZeroDomainsL) where
  pieces := slimPieces
  componentEquiv :=
    { toFun := fun j => j.elim0
      invFun := fun K => False.elim (by
        obtain ⟨x, hx, -⟩ := K.2
        exact hx)
      left_inv := fun j => j.elim0
      right_inv := fun K => False.elim (by
        obtain ⟨x, hx, -⟩ := K.2
        exact hx) }
  piece_range := fun j => j.elim0
  shared_eq := fun e => e.1.1.elim0

def rows : CutRows (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL)
    (SolidTorusEdgeBase.cutChoice ballZeroDomainsL) :=
  ⟨slimCut, SolidTorusEdgeBase.edgeFacts _, circleFacts, SolidTorusEdgeBundle.edgeComponentModels _⟩

theorem cover : CutCoverFacts (SolidTorusEdgeBase.stageGeometry ballZeroDomainsL)
    (SolidTorusEdgeBase.cutChoice ballZeroDomainsL) where
  cover := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ ((⋃ i, range (ballZeroDomainsL.piece i).map) ∪
        ⋃ b, range (RadialTorusCores.radialCuspCores.piece b).map)
    · exact Or.inl (Or.inl hx)
    · refine Or.inr ?_
      have hx' : ¬ x ∈ ({p | 4 / 5 ≤ sphereSecondRe p} ∪
          {p | -(1 / 4 : ℝ) ≤ Models.height p}) := by
        rw [← ballPieces_union_cuspPieces_eq_sphereSecondRe_ge_union_height_ge]
        exact hx
      rw [regionTwo_eq_regionOneSet]
      refine ⟨not_lt.mp fun h => hx' (Or.inl h.le), ?_⟩
      exact not_lt.mp fun h => hx' (Or.inr h.le)
  slimSet_subset_M₁ := by
    intro x hx
    rw [slimSet_eq] at hx
    exact hx.elim
  edgeSet_subset_M₂ := by
    intro x hx
    rw [edgeSet_eq] at hx
    rw [regionTwo_eq_regionOneSet]
    exact ⟨hx.1, le_trans hx.2 (by norm_num)⟩
  zero_cusp_disjoint i b := by
    have hb : b = 0 := Subsingleton.elim b 0
    subst hb
    exact ball_cusp_disjoint

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusRows
