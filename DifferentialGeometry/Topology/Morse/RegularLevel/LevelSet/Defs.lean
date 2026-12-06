module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.ChartedSpace
public import DifferentialGeometry.Topology.Morse.NormalForm.Local
public import DifferentialGeometry.Topology.Morse.Defs
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Calculus.ImplicitContDiff
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Logic.Function.CompTypeclasses
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Noetherian.Basic
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Pi
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.Lattice
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.UniformSpace.Pi

@[expose] public section

open scoped Manifold Topology

namespace DifferentialGeometry.Topology.Morse

noncomputable section

abbrev LevelSetSpace {M : Type*} (f : M → ℝ) (a : ℝ) : Type _ := {x : M // f x = a}

noncomputable def levelSetReindex {m : ℕ} (e : Fin (m + 1) ≃ Fin (m + 1)) :
    MorseModel (m + 1) ≃ₗ[ℝ] MorseModel (m + 1) where
  toFun := fun v j => v (e.symm j)
  map_add' := by
    intro x y
    ext j
    rfl
  map_smul' := by
    intro a x
    ext j
    rfl
  invFun := fun v j => v (e j)
  left_inv := by
    intro v
    ext j
    simp
  right_inv := by
    intro v
    ext j
    simp

noncomputable def levelSetSplit (m : ℕ) : (MorseModel m × ℝ) ≃ₗ[ℝ] MorseModel (m + 1) where
  toFun := fun p j =>
    if h : j = Fin.last m then p.2 else p.1 (Fin.castPred j h)
  map_add' := by
    intro x y
    ext j
    by_cases h : j = Fin.last m <;> simp [h]
  map_smul' := by
    intro a x
    ext j
    by_cases h : j = Fin.last m <;> simp [h]
  invFun := fun v => ((fun i : Fin m => v (Fin.castSucc i)), v (Fin.last m))
  left_inv := by
    intro p
    ext i
    · change (fun j : Fin (m + 1) => if h : j = Fin.last m then p.2 else p.1 (Fin.castPred j h))
          (Fin.castSucc i) = p.1 i
      have h : Fin.castSucc i ≠ Fin.last m := Fin.castSucc_ne_last i
      simp [h]
    · change (fun j : Fin (m + 1) => if h : j = Fin.last m then p.2 else p.1 (Fin.castPred j h))
          (Fin.last m) = p.2
      simp
  right_inv := by
    intro v
    ext j
    by_cases h : j = Fin.last m
    · subst j
      simp
    · change (if h : Fin.castSucc (Fin.castPred j h) = Fin.last m then v (Fin.last m)
          else v (Fin.castSucc (Fin.castPred j h))) = v j
      have hne : Fin.castSucc (Fin.castPred j h) ≠ Fin.last m := Fin.castSucc_ne_last (Fin.castPred j h)
      rw [dite_eq_right hne]
      rw [Fin.castSucc_castPred j h]

noncomputable def scalarLinearEquiv {𝕜 : Type*} [NormedField 𝕜] (c : 𝕜) (hc : c ≠ 0) :
    𝕜 ≃L[𝕜] 𝕜 where
  toFun := fun z => c • z
  invFun := fun z => c⁻¹ • z
  map_add' := by
    intro x y
    simp [smul_eq_mul, mul_add]
  map_smul' := by
    intro a x
    simp [smul_eq_mul]
    ring
  continuous_toFun := continuous_id.const_smul c
  continuous_invFun := continuous_id.const_smul c⁻¹
  left_inv := by
    intro x
    change c⁻¹ • (c • x) = x
    rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  right_inv := by
    intro x
    change c • (c⁻¹ • x) = x
    rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

def levelSetLastBasis {m : ℕ} : MorseModel (m + 1) :=
  fun j : Fin (m + 1) => if j = Fin.last m then (1 : ℝ) else 0

def levelSetSplitFst (m : ℕ) : MorseModel (m + 1) →L[ℝ] MorseModel m :=
  (ContinuousLinearMap.fst ℝ (MorseModel m) ℝ).comp
    ((levelSetSplit m).symm.toContinuousLinearEquiv : MorseModel (m + 1) →L[ℝ] (MorseModel m × ℝ))

noncomputable def levelSetChartDerivInvFun {m : ℕ} (D : MorseModel (m + 1) →L[ℝ] ℝ) :
    (ℝ × MorseModel m) → MorseModel (m + 1) :=
  fun q => levelSetSplit m (q.2, (q.1 - D (levelSetSplit m (q.2, 0))) / D levelSetLastBasis)

noncomputable def levelSetChartMap {m : ℕ} (g : MorseModel (m + 1) → ℝ)
    (e : Fin (m + 1) ≃ Fin (m + 1)) : MorseModel (m + 1) → ℝ × MorseModel m :=
  fun w => (g (levelSetReindex e w), levelSetSplitFst m w)

def levelSetLastDerivSet {m : ℕ} (g : MorseModel (m + 1) → ℝ)
    (e : Fin (m + 1) ≃ Fin (m + 1)) : Set (MorseModel (m + 1)) :=
  {w | (fderiv ℝ (fun v => g (levelSetReindex e v)) w) levelSetLastBasis ≠ 0}

structure LevelSetChartData {m : ℕ} (g : MorseModel (m + 1) → ℝ) (a : ℝ)
    (x : LevelSetSpace g a) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hreg : fderiv ℝ g x.1 ≠ 0) where
  i : Fin (m + 1)
  hi : (fderiv ℝ g x.1) (fun j : Fin (m + 1) => if j = i then (1 : ℝ) else 0) ≠ 0
  e : Fin (m + 1) ≃ Fin (m + 1)
  he : e = Equiv.swap i (Fin.last m)
  u₁ : MorseModel (m + 1)
  hu₁ : u₁ = levelSetReindex e x.1
  hc : (fderiv ℝ (fun v => g (levelSetReindex e v)) u₁) levelSetLastBasis ≠ 0
  φ : OpenPartialHomeomorph (MorseModel (m + 1)) (ℝ × MorseModel m)
  ψ : OpenPartialHomeomorph (MorseModel (m + 1)) (ℝ × MorseModel m)
  hψ : (ψ : MorseModel (m + 1) → ℝ × MorseModel m) = levelSetChartMap g e
  hψsource : ψ.source = φ.source ∩ levelSetLastDerivSet g e

end

abbrev MorseHalfSpace (m : ℕ) : Type := {x : MorseModel (m + 1) // 0 ≤ x (Fin.last m)}

noncomputable def morseHalfSpaceClamp {m : ℕ} (x : MorseModel (m + 1)) : MorseModel (m + 1) :=
  HAdd.hAdd x (HSMul.hSMul (max (-(x (Fin.last m))) 0) levelSetLastBasis)

noncomputable def morseHalfSpaceShift {m : ℕ} (c : ℝ) (x : MorseModel (m + 1)) :
    MorseModel (m + 1) :=
  HAdd.hAdd x (HSMul.hSMul c levelSetLastBasis)

theorem morseHalfSpaceShift_last {m : ℕ} (c : ℝ) (x : MorseModel (m + 1)) :
    morseHalfSpaceShift c x (Fin.last m) = x (Fin.last m) + c := by
  simp [morseHalfSpaceShift, levelSetLastBasis, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm]

theorem morseHalfSpaceShift_neg_left_inv {m : ℕ} (c : ℝ) (x : MorseModel (m + 1)) :
    morseHalfSpaceShift (-c) (morseHalfSpaceShift c x) = x := by
  ext i
  simp [morseHalfSpaceShift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem morseHalfSpaceShift_neg_right_inv {m : ℕ} (c : ℝ) (x : MorseModel (m + 1)) :
    morseHalfSpaceShift c (morseHalfSpaceShift (-c) x) = x := by
  simpa using morseHalfSpaceShift_neg_left_inv (-c) x

noncomputable def sublevelInteriorChart {m : ℕ} (g : MorseModel (m + 1) → ℝ) (a : ℝ)
    (x : SublevelSpace g a) (hx : g x.1 < a) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    OpenPartialHomeomorph (SublevelSpace g a) (MorseHalfSpace m) := by
  classical
  have hspec : ∃ ε > 0, Metric.ball x.1 ε ⊆ {y : MorseModel (m + 1) | g y < a} := by
    exact Metric.mem_nhds_iff.mp ((isOpen_Iio.preimage hg.continuous).mem_nhds hx)
  let ρ : ℝ := Classical.choose hspec
  have hρ : 0 < ρ ∧ Metric.ball x.1 ρ ⊆ {y : MorseModel (m + 1) | g y < a} :=
    Classical.choose_spec hspec
  let c : ℝ := ρ + ‖x.1‖ + 1
  have hcpos : 0 < c := by
    dsimp [c]
    linarith [hρ.1, norm_nonneg x.1]
  have hnormx : |x.1 (Fin.last m)| ≤ ‖x.1‖ := by
    have hle : ‖x.1 (Fin.last m)‖ ≤ ‖x.1‖ := by
      have h := (pi_norm_le_iff_of_nonempty (ι := Fin (m + 1)) (f := x.1) (r := ‖x.1‖))
      exact h.mp le_rfl (Fin.last m)
    simpa using hle
  have hxlow : -(‖x.1‖) ≤ x.1 (Fin.last m) := (abs_le.mp hnormx).1
  have hxpos : 0 < morseHalfSpaceShift c x.1 (Fin.last m) := by
    rw [morseHalfSpaceShift_last]
    dsimp [c] at hcpos
    linarith [hxlow, hcpos]
  let toFun' : SublevelSpace g a → MorseHalfSpace m := fun y =>
    if hy : dist y.1 x.1 < ρ then
      ⟨morseHalfSpaceShift c y.1, by
        have hnorm : ‖y.1 - x.1‖ < ρ := hy
        have habs : |(y.1 - x.1) (Fin.last m)| < ρ := by
          have hle : ‖(y.1 - x.1) (Fin.last m)‖ ≤ ‖y.1 - x.1‖ := by
            have h := (pi_norm_le_iff_of_nonempty (ι := Fin (m + 1)) (f := y.1 - x.1) (r := ‖y.1 - x.1‖))
            exact h.mp le_rfl (Fin.last m)
          exact lt_of_le_of_lt (by simpa using hle) hnorm
        have hleft : -(ρ) < (y.1 - x.1) (Fin.last m) := (abs_lt.mp habs).1
        have hlast : x.1 (Fin.last m) - ρ < y.1 (Fin.last m) := by
          change -(ρ) < y.1 (Fin.last m) - x.1 (Fin.last m) at hleft
          linarith
        have hpos : 0 < morseHalfSpaceShift c y.1 (Fin.last m) := by
          rw [morseHalfSpaceShift_last]
          dsimp [c]
          linarith [hlast, hxlow]
        exact le_of_lt hpos⟩
    else ⟨morseHalfSpaceShift c x.1, le_of_lt hxpos⟩
  let invFun' : MorseHalfSpace m → SublevelSpace g a := fun z =>
    if hz : dist (morseHalfSpaceShift (-c) (z : MorseModel (m + 1))) x.1 < ρ then
      ⟨morseHalfSpaceShift (-c) (z : MorseModel (m + 1)), by
        have hg' : g (morseHalfSpaceShift (-c) (z : MorseModel (m + 1))) < a := hρ.2 hz
        exact le_of_lt hg'⟩
    else ⟨x.1, by
      change g x.1 ≤ a
      exact le_of_lt hx⟩
  exact
    { toPartialEquiv :=
        { toFun := toFun'
          invFun := invFun'
          source := {y : SublevelSpace g a | dist y.1 x.1 < ρ}
          target := {z : MorseHalfSpace m |
            dist (morseHalfSpaceShift (-c) (z : MorseModel (m + 1))) x.1 < ρ}
          map_source' := by
            intro y hy
            change dist (morseHalfSpaceShift (-c) (toFun' y).1) x.1 < ρ
            have hy' : dist y.1 x.1 < ρ := hy
            simp only [toFun']
            rw [dite_eq_left hy']
            change dist (morseHalfSpaceShift (-c) (morseHalfSpaceShift c y.1)) x.1 < ρ
            rw [morseHalfSpaceShift_neg_left_inv]
            exact hy'
          map_target' := by
            intro z hz
            change dist (invFun' z).1 x.1 < ρ
            have hz' : dist (morseHalfSpaceShift (-c) (z : MorseModel (m + 1))) x.1 < ρ := hz
            simp only [invFun']
            rw [dite_eq_left hz']
            exact hz'
          left_inv' := by
            intro y hy
            have hy' : dist y.1 x.1 < ρ := hy
            apply Subtype.ext
            simp only [toFun']
            simp only [dite_eq_left hy']
            have hz' : dist (morseHalfSpaceShift (-c) (morseHalfSpaceShift c y.1)) x.1 < ρ := by
              rw [morseHalfSpaceShift_neg_left_inv]
              exact hy'
            simp only [invFun']
            simp only [dite_eq_left hz']
            rw [morseHalfSpaceShift_neg_left_inv]
          right_inv' := by
            intro z hz
            have hz' : dist (morseHalfSpaceShift (-c) (z : MorseModel (m + 1))) x.1 < ρ := hz
            apply Subtype.ext
            simp only [invFun']
            simp only [dite_eq_left hz']
            have hy' : dist (morseHalfSpaceShift (-c) (z : MorseModel (m + 1))) x.1 < ρ := hz'
            simp only [toFun']
            simp only [dite_eq_left hy']
            rw [morseHalfSpaceShift_neg_right_inv] }
      open_source := by
        have hcont : Continuous (fun y : SublevelSpace g a => (y.1 : MorseModel (m + 1))) :=
          continuous_subtype_val
        exact Metric.isOpen_ball.preimage hcont
      open_target := by
        have hcont : Continuous (fun z : MorseHalfSpace m =>
            morseHalfSpaceShift (-c) (z : MorseModel (m + 1))) := by
          unfold morseHalfSpaceShift
          fun_prop
        exact Metric.isOpen_ball.preimage hcont
      continuousOn_toFun := by
        refine continuousOn_iff_continuous_domRestrict.mpr ?_
        have hcont : Continuous (fun y : {y : SublevelSpace g a | dist y.1 x.1 < ρ} =>
            morseHalfSpaceShift c (y.1 : MorseModel (m + 1))) := by
          unfold morseHalfSpaceShift
          fun_prop
        have hsub : Continuous (fun y : {y : SublevelSpace g a | dist y.1 x.1 < ρ} =>
            (⟨morseHalfSpaceShift c (y.1 : MorseModel (m + 1)), by
              have h1 : (toFun' y.1).1 = morseHalfSpaceShift c (y.1 : MorseModel (m + 1)) := by
                simp only [toFun',
                  dite_eq_left (show dist (y.1 : MorseModel (m + 1)) x.1 < ρ from y.2)]
              rw [← h1]
              exact (toFun' y.1).2⟩ : MorseHalfSpace m)) :=
          Continuous.subtype_mk hcont (fun y => by
            have h1 : (toFun' y.1).1 = morseHalfSpaceShift c (y.1 : MorseModel (m + 1)) := by
              simp only [toFun',
                dite_eq_left (show dist (y.1 : MorseModel (m + 1)) x.1 < ρ from y.2)]
            rw [← h1]
            exact (toFun' y.1).2)
        refine hsub.congr ?_
        intro y
        simp only [Set.domRestrict]
        exact Subtype.ext (by
          change morseHalfSpaceShift c (y.1 : MorseModel (m + 1)) = (toFun' y.1).1
          simp only [toFun']
          simp only [dite_eq_left (show dist (y.1 : MorseModel (m + 1)) x.1 < ρ from y.2)])
      continuousOn_invFun := by
        refine continuousOn_iff_continuous_domRestrict.mpr ?_
        have hcont : Continuous (fun z : {z : MorseHalfSpace m |
            dist (morseHalfSpaceShift (-c) (z : MorseModel (m + 1))) x.1 < ρ} =>
            morseHalfSpaceShift (-c) ((z : MorseHalfSpace m) : MorseModel (m + 1))) := by
          unfold morseHalfSpaceShift
          fun_prop
        have hsub : Continuous (fun z : {z : MorseHalfSpace m |
            dist (morseHalfSpaceShift (-c) (z : MorseModel (m + 1))) x.1 < ρ} =>
            (⟨morseHalfSpaceShift (-c) ((z : MorseHalfSpace m) : MorseModel (m + 1)), by
              have h1 : (invFun' z.1).1 = morseHalfSpaceShift (-c) ((z : MorseHalfSpace m) : MorseModel (m + 1)) := by
                simp only [invFun', dite_eq_left (show dist (morseHalfSpaceShift (-c)
                  ((z : MorseHalfSpace m) : MorseModel (m + 1))) x.1 < ρ from z.2)]
              rw [← h1]
              exact (invFun' z.1).2⟩ : SublevelSpace g a)) :=
          Continuous.subtype_mk hcont (fun z => by
            have h1 : (invFun' z.1).1 = morseHalfSpaceShift (-c) ((z : MorseHalfSpace m) : MorseModel (m + 1)) := by
              simp only [invFun', dite_eq_left (show dist (morseHalfSpaceShift (-c)
                ((z : MorseHalfSpace m) : MorseModel (m + 1))) x.1 < ρ from z.2)]
            rw [← h1]
            exact (invFun' z.1).2)
        refine hsub.congr ?_
        intro z
        simp only [Set.domRestrict]
        exact Subtype.ext (by
          change morseHalfSpaceShift (-c) ((z : MorseHalfSpace m) : MorseModel (m + 1)) =
            (invFun' z.1).1
          simp only [invFun']
          simp only [dite_eq_left (show dist (morseHalfSpaceShift (-c)
            ((z : MorseHalfSpace m) : MorseModel (m + 1))) x.1 < ρ from z.2)]) }

noncomputable def sublevelInteriorRadius {m : ℕ} (g : MorseModel (m + 1) → ℝ) (a : ℝ)
    (x : SublevelSpace g a) (hx : g x.1 < a) (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ℝ :=
  Classical.choose (Metric.mem_nhds_iff.mp ((isOpen_Iio.preimage hg.continuous).mem_nhds hx))

noncomputable def sublevelInteriorShift {m : ℕ} (g : MorseModel (m + 1) → ℝ) (a : ℝ)
    (x : SublevelSpace g a) (hx : g x.1 < a) (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ℝ :=
  sublevelInteriorRadius g a x hx hg + ‖x.1‖ + 1

noncomputable def sublevelInteriorTransitionUnderlying {m : ℕ} (c₁ c₂ : ℝ) :
    MorseModel (m + 1) → MorseModel (m + 1) :=
  fun x => HAdd.hAdd (HAdd.hAdd x (HSMul.hSMul c₁ levelSetLastBasis))
    (HSMul.hSMul c₂ levelSetLastBasis)

end DifferentialGeometry.Topology.Morse
