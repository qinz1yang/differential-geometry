/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCarrier

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

namespace NormalSingularSetTriangulation

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D D' : SingularTwoCell M} {BdM BdM' : Set M}

end NormalSingularSetTriangulation

def crossRayPosX : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)

def crossRayNegX : Set (ℝ × ℝ) := Icc (-1 : ℝ) 0 ×ˢ ({0} : Set ℝ)

def crossRayPosY : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1

def crossRayNegY : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 0

def bentArcPos : Set (ℝ × ℝ) := crossRayPosX ∪ crossRayNegY

def bentArcNeg : Set (ℝ × ℝ) := crossRayNegX ∪ crossRayPosY

def bentSheetPos : Set ((ℝ × ℝ) × ℝ) := bentArcPos ×ˢ Icc (0 : ℝ) 1

def bentSheetNeg : Set ((ℝ × ℝ) × ℝ) := bentArcNeg ×ˢ Icc (0 : ℝ) 1

def bentFigure : Set ((ℝ × ℝ) × ℝ) := (bentArcPos ∪ bentArcNeg) ×ˢ Icc (0 : ℝ) 1

noncomputable def crossSeamChordPos (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + p.2 + 1) / 2, (p.1 + p.2 - 1) / 2)

noncomputable def crossSeamChordNeg (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + p.2 - 1) / 2, (p.1 + p.2 + 1) / 2)

noncomputable def crossSeamChordMapPos : (ℝ × ℝ) →ᵃ[ℝ] ℝ × ℝ where
  toFun := crossSeamChordPos
  linear := (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).smulRight ((1 / 2 : ℝ), (1 / 2 : ℝ))
  map_vadd' p v := by
    refine Prod.ext ?_ ?_ <;> simp [crossSeamChordPos] <;> ring

noncomputable def crossSeamChordMapNeg : (ℝ × ℝ) →ᵃ[ℝ] ℝ × ℝ where
  toFun := crossSeamChordNeg
  linear := (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).smulRight ((1 / 2 : ℝ), (1 / 2 : ℝ))
  map_vadd' p v := by
    refine Prod.ext ?_ ?_ <;> simp [crossSeamChordNeg] <;> ring

noncomputable def crossSeamResolvePos : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
  Prod.map crossSeamChordPos id

noncomputable def crossSeamResolveNeg : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
  Prod.map crossSeamChordNeg id

def bentSource : Set (Bool × ((ℝ × ℝ) × ℝ)) :=
  {true} ×ˢ bentSheetPos ∪ {false} ×ˢ bentSheetNeg

def crossSeamInclude (q : Bool × ((ℝ × ℝ) × ℝ)) : (ℝ × ℝ) × ℝ := q.2

noncomputable def crossSeamResolve (q : Bool × ((ℝ × ℝ) × ℝ)) : (ℝ × ℝ) × ℝ :=
  if q.1 then crossSeamResolvePos q.2 else crossSeamResolveNeg q.2

structure CrossSeamResolutionData {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {D : SingularTwoCell M} {BdM B : Set M}
    (hD : NormalSingularCellData D BdM B) (c : hD.singularSet.Branch) (U : Set M) where
  cell : SingularTwoCell M
  normal : NormalSingularCellData cell BdM B
  doublePointSet_eq : doublePointSet cell cell.domain =
    doublePointSet D D.domain \ hD.singularSet.branchCarrier c
  branchEquiv : normal.singularSet.Branch ≃ {b : hD.singularSet.Branch // b ≠ c}
  branchCarrier_eq : ∀ b, normal.singularSet.branchCarrier b =
    hD.singularSet.branchCarrier (branchEquiv b).1
  image_subset : cell '' cell.domain ⊆ D '' D.domain ∪ U

namespace CrossSeamResolutionData

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B U : Set M} {hD : NormalSingularCellData D BdM B}
  {c : hD.singularSet.Branch}

end CrossSeamResolutionData

end DifferentialGeometry.Topology.PiecewiseLinear
