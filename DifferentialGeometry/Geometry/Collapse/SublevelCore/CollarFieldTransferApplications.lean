import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import DifferentialGeometry.Geometry.Collapse.SublevelCore.CommonFieldCoreApplications

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

theorem real_halfLine_isotopic_of_collar {a b h₀ ρ δ : ℝ} (hah : a < h₀) (hhb : h₀ < b)
    (hρ : ρ ∈ Ioo a b) (hδ : 0 < δ) :
    ∃ Hs : ℝ → Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞,
      Hs 0 = Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞ ∧
      (∃ S : Set ℝ, IsCompact S ∧ S ⊆ Ioo a b ∧
        ∀ t x, x ∉ S → Hs t x = x ∧ (Hs t).symm x = x) ∧
      Hs 1 '' Iic h₀ = Iic ρ := by
  let Y₀ : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x := fun _ => (1 : ℝ)
  let Z : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x := fun _ => (2 : ℝ)
  have hid : ∀ x v : ℝ, mvfderiv (I := 𝓘(ℝ, ℝ)) (fun y : ℝ => y) x v = v := by
    intro x v
    simpa using mvfderiv_real_sub_const 0 x v
  obtain ⟨Hs, h0, -, -, hS, hD⟩ := exists_isotopy_of_collar_field (I := 𝓘(ℝ, ℝ))
    (η := fun x : ℝ => x) continuous_id isOpen_univ contMDiffOn_id hρ isCompact_Icc
    (subset_univ _) Y₀ (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const).contMDiffOn
    (fun x _ => by rw [hid]; exact one_pos) isClosed_Iic
    (fun x hx => by
      rw [interior_Iic]
      exact lt_of_le_of_lt (show x ≤ a from hx) hah)
    (fun x hx => lt_of_le_of_lt (show x ≤ h₀ from hx) hhb)
    (Wc := Ioo (h₀ - δ) (h₀ + δ)) isOpen_Ioo
    (fun q hq => by
      rw [frontier_Iic, mem_singleton_iff] at hq
      rw [hq]
      constructor <;> linarith)
    Z (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const).contMDiffOn
    (fun x _ => by rw [hid]; norm_num)
    (fun q hq => by
      refine ⟨univ, isOpen_univ, mem_univ _, fun y => y - h₀,
        (contMDiff_id.sub contMDiff_const).contMDiffOn, ?_, ?_⟩
      · ext y
        simp
      · rw [mvfderiv_real_sub_const]
        norm_num)
  exact ⟨Hs, h0, hS, hD⟩

end DifferentialGeometry.Geometry.Collapse
