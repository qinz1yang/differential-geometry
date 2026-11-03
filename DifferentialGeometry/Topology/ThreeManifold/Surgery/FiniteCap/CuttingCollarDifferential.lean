module

public import DifferentialGeometry.Topology.Manifold.HalfClosedInterval
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreCollar
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.OriginalTubularEmbedding
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.OriginalTubularEmbedding
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

abbrev CuttingCollarDifferential.E3 := EuclideanSpace ℝ (Fin 3)
abbrev CuttingCollarDifferential.S2 := Metric.sphere (0 : CuttingCollarDifferential.E3) 1
abbrev CuttingCollarDifferential.IR := (𝓡 2).prod (𝓡∂ 1)
abbrev CuttingCollarDifferential.IC := (𝓡 2).prod 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ CuttingCollarDifferential.E3 = 2 + 1) := ⟨by simp⟩

theorem mfderiv_cuttingCollarCylinderMap {δ : ℝ} (hδ : 0 < δ) (b : Bool)
    (q : CuttingCollarDifferential.S2 × Ico (0 : ℝ) (cuttingCollarWidth δ))
    (v : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin 1)) :
    let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos hδ)
    mfderiv CuttingCollarDifferential.IR CuttingCollarDifferential.IC (cuttingCollarCylinderMap hδ b) q (v, t) =
      (v, cuttingSign b * mvfderiv (I := (𝓡∂ 1))
        (Subtype.val : Ico (0 : ℝ) (cuttingCollarWidth δ) → ℝ) q.2 t) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos hδ)
  let := halfClosedInterval_isManifold (cuttingCollarWidth_pos hδ)
  dsimp only
  erw [← DifferentialGeometry.mfderiv_subtypeVal_comp (I := CuttingCollarDifferential.IR) (J := CuttingCollarDifferential.IC)
    (cuttingCollarCylinderMap hδ b) q]
  change mfderiv CuttingCollarDifferential.IR CuttingCollarDifferential.IC
    (fun p : CuttingCollarDifferential.S2 × Ico (0 : ℝ) (cuttingCollarWidth δ) =>
      (p.1, cuttingSign b + cuttingSign b * p.2.val)) q (v, t) = _
  let g : Ico (0 : ℝ) (cuttingCollarWidth δ) → ℝ :=
    fun s => cuttingSign b + cuttingSign b * s.val
  have hs := (isSmoothEmbedding_halfClosedInterval_inclusion (cuttingCollarWidth_pos hδ)).contMDiff
  have hg : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) g q.2 :=
    (contMDiff_const.add (contMDiff_const.mul hs)).mdifferentiableAt (by simp)
  change mfderiv CuttingCollarDifferential.IR CuttingCollarDifferential.IC (Prod.map (id : CuttingCollarDifferential.S2 → CuttingCollarDifferential.S2) g) q (v, t) = _
  rw [mfderiv_prodMap mdifferentiableAt_id hg, mfderiv_id]
  change (v, mfderiv (𝓡∂ 1) 𝓘(ℝ) g q.2 t) = _
  congr 1
  have hm := congrArg (fun D => D t)
    (mvfderiv_mul (x := q.2) (mdifferentiableAt_const (c := cuttingSign b)) (hs.mdifferentiableAt (by simp)))
  change mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s : Ico (0 : ℝ) (cuttingCollarWidth δ) => cuttingSign b * s.val) q.2 t =
    cuttingSign b * mvfderiv (I := (𝓡∂ 1)) (Subtype.val : Ico (0 : ℝ) (cuttingCollarWidth δ) → ℝ) q.2 t +
      q.2.val * mvfderiv (I := (𝓡∂ 1)) (fun _ : Ico (0 : ℝ) (cuttingCollarWidth δ) => cuttingSign b) q.2 t at hm
  erw [mvfderiv_const, zero_apply, mul_zero, add_zero] at hm
  change mfderiv (𝓡∂ 1) 𝓘(ℝ)
    (fun s : Ico (0 : ℝ) (cuttingCollarWidth δ) => cuttingSign b + cuttingSign b * s.val) q.2 t = _
  erw [mfderiv_add mdifferentiableAt_const ((contMDiff_const.mul hs).mdifferentiableAt (by simp)),
    mfderiv_const, zero_add]
  exact hm

open DifferentialGeometry.Topology.ThreeManifold.Surgery (originalTubularDomainMap)

local instance CuttingCollarDifferential.instFactLtRealNegOfNat_differentialGeometry : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

theorem mfderiv_originalTubularMap
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (f : bufferedCylinder δ → M)
    (hs : ContMDiff CuttingCollarDifferential.IC I ∞ f) (q : CuttingCollarDifferential.S2 × Icc (-2 : ℝ) 2)
    (q₀ : bufferedCylinder δ) (hq₀ : q₀.val = (q.1, q.2.val))
    (v : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin 1)) :
    mfderiv CuttingCollarDifferential.IR I (originalTubularMap hδ hδ1 f) q (v, t) =
      mfderiv CuttingCollarDifferential.IC I f q₀
        (v, mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (-2 : ℝ) 2 → ℝ) q.2 t) := by
  let j := originalTubularDomainMap hδ hδ1
  have hj : IsSmoothEmbedding CuttingCollarDifferential.IR CuttingCollarDifferential.IC ∞ j :=
    isSmoothEmbedding_intoOpen CuttingCollarDifferential.IR CuttingCollarDifferential.IC (bufferedCylinder δ) j
      ((IsSmoothEmbedding.id : IsSmoothEmbedding (𝓡 2) (𝓡 2) ∞ (id : CuttingCollarDifferential.S2 → CuttingCollarDifferential.S2)).prodMap
        (isSmoothEmbedding_subtypeVal_Icc (x := (-2 : ℝ)) (y := 2)))
  have heq : j q = q₀ := Subtype.ext hq₀.symm
  change mfderiv CuttingCollarDifferential.IR I (f ∘ j) q (v, t) = _
  erw [mfderiv_comp_apply q (hs.mdifferentiableAt (by simp))
    (hj.contMDiff.mdifferentiableAt (by simp))]
  have hD : mfderiv CuttingCollarDifferential.IR CuttingCollarDifferential.IC j q (v, t) =
      (v, mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (-2 : ℝ) 2 → ℝ) q.2 t) := by
    erw [← DifferentialGeometry.mfderiv_subtypeVal_comp (I := CuttingCollarDifferential.IR) (J := CuttingCollarDifferential.IC) j q]
    change mfderiv CuttingCollarDifferential.IR CuttingCollarDifferential.IC (Prod.map (id : CuttingCollarDifferential.S2 → CuttingCollarDifferential.S2)
      (Subtype.val : Icc (-2 : ℝ) 2 → ℝ)) q (v, t) = _
    erw [mfderiv_prodMap mdifferentiableAt_id
      ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)), mfderiv_id]
    rfl
  rw [hD, heq]
  rfl

end DifferentialGeometry.Topology.ThreeManifold.Surgery
