module

public import Mathlib.Topology.Order.LeftRight
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCostTimeLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCostTimeUpperBound
public import DifferentialGeometry.Analysis.Calculus.Continuity.Sandwich

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set Filter
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance AncientCostTimeContinuity.topology : TopologicalSpace F.M := F.topology
local instance AncientCostTimeContinuity.charted : ChartedSpace H F.M := F.charted
local instance AncientCostTimeContinuity.smooth : IsManifold I ∞ F.M := F.smooth
private local instance t2 : T2Space F.M := F.t2
private local instance sigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem ancient_lCost_continuousOn
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p q : F.M) :
    ContinuousOn (fun b ↦ lCost F.S 0 p q (b ^ 2)) (Ioi 0) := by
  let f : ℝ → ℝ := fun b ↦ lCost F.S 0 p q (b ^ 2)
  let k : ℝ → ℝ → ℝ := fun a b ↦
    1 + (Real.sqrt (2 * a) * Real.sqrt 3 / (2 * a)) *
      Real.sqrt (b - a) * Real.sqrt 2
  have hf : ∀ a, 0 < a → 0 ≤ f a := by
    intro a ha
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    apply lCost_nonneg_of_scalar_nonneg F.S 0 (sq_nonneg a)
    intro r hr x
    exact (hC (0 - r) (by
      simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using
        neg_nonpos.mpr hr.1) x).1
  have hkpos : ∀ a, 0 < a → ∀ b, 0 < k a b := by
    intro a ha b
    dsimp only [k]
    positivity
  have hkdiag : ∀ a, 0 < a → k a a = 1 := by
    intro a _
    simp only [k, sub_self, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
  have hkcont : ∀ a, 0 < a → ContinuousAt (Function.uncurry k) (a, a) := by
    intro a ha
    dsimp only [Function.uncurry, k]
    fun_prop (disch := positivity)
  have hlower : ∀ a b, 0 < a → a ≤ b → f a ≤ (k a b) ^ 2 * f b := by
    intro a b ha hab
    have hb : 0 < b := ha.trans_le hab
    have hroot : Real.sqrt (f a) ≤ k a b * Real.sqrt (f b) :=
      ancient_sqrt_lCost_le_mul_of_le F hF p q ha hab
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg (f a))
      (mul_nonneg (hkpos a ha b).le (Real.sqrt_nonneg (f b)))).mpr hroot
    simpa only [mul_pow, Real.sq_sqrt (hf a ha), Real.sq_sqrt (hf b hb)] using hsquare
  have hupper : ∀ a b, 0 < a → a ≤ b → a ^ 3 * f b ≤ b ^ 3 * f a := by
    intro a b ha hab
    exact ancient_lCost_mul_cube_le_of_le F hF p q ha hab
  exact DifferentialGeometry.Analysis.continuousOn_of_cube_and_sqrt_bounds
    hf hkcont hkdiag hlower hupper

theorem ancient_redLength_continuousOn_time
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p q : F.M) :
    ContinuousOn (fun tau ↦ redLength F.S 0 p q tau) (Ioi 0) := by
  have hcost : ContinuousOn (fun tau ↦ lCost F.S 0 p q tau) (Ioi 0) := by
    have hcomp := (ancient_lCost_continuousOn F hF p q).comp
      Real.continuous_sqrt.continuousOn (fun t ht ↦ Real.sqrt_pos.mpr ht)
    apply hcomp.congr
    intro t ht
    have htpos : 0 < t := ht
    simp only [Function.comp_apply, Real.sq_sqrt htpos.le]
  exact hcost.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
    (fun t ht ↦ mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr ht).ne')

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
