import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCircleFactsSTR
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusEdgeModelsSTR

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTI DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

def slimPieces_STR : SlimPiecesV2 Wc ballZeroDomainsL_STR X135Radial.radialCuspCores where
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

def slimCut_STR : SlimCutPieces74 (stageGeometry_STR ballZeroDomainsL_STR)
    (cutChoice_STR ballZeroDomainsL_STR) where
  pieces := slimPieces_STR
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

def rows_STR : StageCutRows74 (stageGeometry_STR ballZeroDomainsL_STR)
    (cutChoice_STR ballZeroDomainsL_STR) :=
  ⟨slimCut_STR, edgeFacts_STR _, circleFacts_STR, edgeComponentModels_STR _⟩

theorem cover_STR : CutCoverFacts74 (stageGeometry_STR ballZeroDomainsL_STR)
    (cutChoice_STR ballZeroDomainsL_STR) where
  cover := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ ((⋃ i, range (ballZeroDomainsL_STR.piece i).map) ∪
        ⋃ b, range (X135Radial.radialCuspCores.piece b).map)
    · exact Or.inl (Or.inl hx)
    · refine Or.inr ?_
      have hx' : ¬ x ∈ ({p | 4 / 5 ≤ uW_STR p} ∪
          {p | -(1 / 4 : ℝ) ≤ X135Radial.height p}) := by
        rw [← unionZC_STR]
        exact hx
      rw [M2_eq_STR]
      refine ⟨not_lt.mp fun h => hx' (Or.inl h.le), ?_⟩
      exact not_lt.mp fun h => hx' (Or.inr h.le)
  slimSet_subset_M₁ := by
    intro x hx
    rw [slimSet_eq_STR] at hx
    exact hx.elim
  edgeSet_subset_M₂ := by
    intro x hx
    rw [edgeSet_eq_STR] at hx
    rw [M2_eq_STR]
    exact ⟨hx.1, le_trans hx.2 (by norm_num)⟩
  zero_cusp_disjoint i b := by
    have hb : b = 0 := Subsingleton.elim b 0
    subst hb
    exact ball_cusp_disjoint_STI

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR
