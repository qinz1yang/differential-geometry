import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.ODE.Basic
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

theorem hasMFDerivAt_parabolaModel (p : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, q.2 * q.2)) p
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
  (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.mul hasFDerivAt_snd)).hasMFDerivAt

theorem mfderiv_parabolaModel_apply (p X : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, q.2 * q.2)) p X =
      (X.1, p.2 * X.2 + p.2 * X.2) := by
  rw [(hasMFDerivAt_parabolaModel p).mfderiv]
  rfl

private theorem plane_finrank : Module.finrank ℝ (ℝ × ℝ) = 0 + 1 + Module.finrank ℝ ℝ := by
  simp

theorem shiftedParabola_disk_bundle {a b : ℝ} (ha : |a| ≤ 1 / 10) (hb : |b| ≤ 1 / 10) :
    Nonempty ({x : ℝ × ℝ // x.1 = 0 ∧ 0 ≤ 1 - x.2 * x.2} ≃ₜ
      {y : ℝ × ℝ // y.1 + a = 0 ∧ 0 ≤ 1 - (y.2 * y.2 + b)}) ∧
    ∃ Θ : {y : ℝ × ℝ // y.1 + a = 0 ∧ 0 ≤ 1 - (y.2 * y.2 + b)} × Ioo (-(1 / 2) : ℝ) (1 / 2) →
        ℝ × ℝ,
      Continuous Θ ∧ Injective Θ ∧ (∀ p, (Θ p).1 + a = p.2) ∧
      ∀ y : ℝ × ℝ, y.1 + a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → 0 ≤ 1 - (y.2 * y.2 + b) →
        ∃ p, Θ p = y := by
  have hb2 : b ≤ 1 / 10 := (abs_le.mp hb).2
  have ha2 : a ≤ 1 / 10 := (abs_le.mp ha).2
  have h1b : 0 < 1 - b := by linarith
  have hs : 0 < Real.sqrt (1 - b) := Real.sqrt_pos.2 h1b
  have hsne : Real.sqrt (1 - b) ≠ 0 := ne_of_gt hs
  have hss : Real.sqrt (1 - b) * Real.sqrt (1 - b) = 1 - b :=
    Real.mul_self_sqrt (le_of_lt h1b)
  have hmem1 : ∀ x : {p : ℝ × ℝ // p.1 = 0 ∧ 0 ≤ 1 - p.2 * p.2},
      (-a) + a = 0 ∧
        0 ≤ 1 - (Real.sqrt (1 - b) * (x : ℝ × ℝ).2 *
          (Real.sqrt (1 - b) * (x : ℝ × ℝ).2) + b) := by
    intro x
    constructor
    · ring
    · nlinarith [x.2.2, hss, h1b]
  have hmem2 : ∀ y : {q : ℝ × ℝ // q.1 + a = 0 ∧ 0 ≤ 1 - (q.2 * q.2 + b)},
      (0 : ℝ) = 0 ∧ 0 ≤ 1 - ((y : ℝ × ℝ).2 / Real.sqrt (1 - b) *
        ((y : ℝ × ℝ).2 / Real.sqrt (1 - b))) := by
    intro y
    constructor
    · rfl
    · have hy : (y : ℝ × ℝ).2 * (y : ℝ × ℝ).2 ≤ Real.sqrt (1 - b) * Real.sqrt (1 - b) := by
        nlinarith [y.2.2, hss]
      field_simp
      linarith
  have hcont1 : Continuous fun x : {p : ℝ × ℝ // p.1 = 0 ∧ 0 ≤ 1 - p.2 * p.2} =>
      (-a, Real.sqrt (1 - b) * (x : ℝ × ℝ).2) :=
    continuous_const.prodMk (continuous_const.mul (continuous_snd.comp continuous_subtype_val))
  have hcont2 : Continuous fun y : {q : ℝ × ℝ // q.1 + a = 0 ∧ 0 ≤ 1 - (q.2 * q.2 + b)} =>
      ((0 : ℝ), (y : ℝ × ℝ).2 / Real.sqrt (1 - b)) :=
    continuous_const.prodMk
      ((continuous_snd.comp continuous_subtype_val).div_const (Real.sqrt (1 - b)))
  have hhomeo : {p : ℝ × ℝ // p.1 = 0 ∧ 0 ≤ 1 - p.2 * p.2} ≃ₜ
      {q : ℝ × ℝ // q.1 + a = 0 ∧ 0 ≤ 1 - (q.2 * q.2 + b)} :=
    { toFun := fun x => ⟨(-a, Real.sqrt (1 - b) * (x : ℝ × ℝ).2), hmem1 x⟩
      invFun := fun y => ⟨(0, (y : ℝ × ℝ).2 / Real.sqrt (1 - b)), hmem2 y⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Prod.ext
        · exact x.2.1.symm
        · field_simp
      right_inv := by
        intro y
        apply Subtype.ext
        apply Prod.ext
        · linarith [y.2.1]
        · field_simp
      continuous_toFun := hcont1.subtype_mk hmem1
      continuous_invFun := hcont2.subtype_mk hmem2 }
  refine ⟨⟨hhomeo⟩, fun p => ((p.1 : ℝ × ℝ).1 + (p.2 : ℝ), (p.1 : ℝ × ℝ).2), ?_, ?_, ?_, ?_⟩
  · exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).add
      (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  · rintro ⟨⟨f, hf⟩, t⟩ ⟨⟨g, hg⟩, u⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have h1' : (f : ℝ × ℝ).1 + (t : ℝ) = (g : ℝ × ℝ).1 + (u : ℝ) := by simpa using h1
    have h2' : (f : ℝ × ℝ).2 = (g : ℝ × ℝ).2 := by simpa using h2
    have hfg : (f : ℝ × ℝ).1 = (g : ℝ × ℝ).1 := by linarith [hf.1, hg.1]
    have htu : (t : ℝ) = (u : ℝ) := by linarith [h1', hfg]
    exact Prod.ext (Subtype.ext (Prod.ext hfg h2')) (Subtype.ext htu)
  · intro p
    linarith [p.1.2.1]
  · rintro y hy hB
    refine ⟨(⟨(-a, (y : ℝ × ℝ).2), ⟨?_, hB⟩⟩, ⟨(y : ℝ × ℝ).1 + a, hy⟩), ?_⟩
    · change (-a) + a = 0
      ring
    · apply Prod.ext
      · ring
      · rfl

end DifferentialGeometry.Geometry.Collapse
