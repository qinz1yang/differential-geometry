import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryDomain
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.RiemannMapping
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Visible
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Finset.Interval
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Order.Bounds.Lattice
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Gluing
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.NatEmbedding
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.UniformSpace.OfCompactT2

set_option autoImplicit false

noncomputable section
open Set Complex Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace TwoConeFold

namespace Fold

open ConeShape

variable {σ : ConeShape} (D : σ.FoldData) {p₁ p₂ : ℕ} (hθ₁ : σ.θ₁ * p₁ = Real.pi)
  (hθ₂ : σ.θ₂ * p₂ = Real.pi)

include hθ₁ hθ₂ in
theorem triangle_diff_subset_mainSet {z : ℂ} (hz : z ∈ σ.triangle) (hne1 : z ≠ σ.vertexOne)
    (hne2 : z ≠ σ.vertexTwo) : z ∈ mainSet D hθ₁ hθ₂ := by
  by_cases hint : ∀ i, 0 < σ.wallSide i z
  · exact Or.inl (Or.inl (Or.inl ⟨hz.1, hint⟩))
  push Not at hint
  obtain ⟨i, hi⟩ := hint
  have hi0 : σ.wallSide i z = 0 := le_antisymm hi (hz.2 i)
  have hwall : z ∈ σ.foldWall i := ⟨hz, hi0⟩
  have hfix : σ.refl i z = z := σ.refl_of_wallSide_eq_zero hz.1 hi0
  have hp₁ : (0 : ℝ) < p₁ := by exact_mod_cast Nat.pos_of_ne_zero (p₁_ne_zero hθ₁)
  have hp₂ : (0 : ℝ) < p₂ := by exact_mod_cast Nat.pos_of_ne_zero (p₂_ne_zero hθ₂)
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · left; left; right
    have hx : z.re = 0 := hi0
    obtain ⟨hω0, hωa⟩ := coneDisc_vertexTwo_wallZero σ hwall hne2 (θ₂_pos hθ₂)
    refine ⟨hz.1, D.foldWall_subset_V 0 hwall, by rw [hx, abs_zero]; linarith [σ.width_pos],
      wallSide_two_pos_of_wallZero σ hwall hne2, ?_,
      (re_f_of_mem_foldWall_zero D hθ₂ hwall hne2).2, Or.inr ⟨hω0, ?_⟩⟩
    · change 0 < σ.wallSide 2 (σ.refl 0 z)
      rw [hfix]
      exact wallSide_two_pos_of_wallZero σ hwall hne2
    · rw [hωa, abs_zero]; positivity
  · left; right
    have hx : z.re = σ.width := by change σ.width - z.re = 0 at hi0; linarith
    obtain ⟨hω0, hωa⟩ := coneDisc_vertexOne_wallOne σ hwall hne1
    refine ⟨hz.1, D.foldWall_subset_V 1 hwall, by rw [hx]; linarith [σ.width_pos],
      by rw [hx]; linarith [σ.width_pos], wallSide_two_pos_of_wallOne σ hwall hne1, ?_,
      (re_f_of_mem_foldWall_one D hθ₁ hwall hne1).1, Or.inr ⟨hω0, ?_⟩⟩
    · change 0 < σ.wallSide 2 (σ.refl 1 z)
      rw [hfix]
      exact wallSide_two_pos_of_wallOne σ hwall hne1
    · rw [hωa, abs_zero]; positivity
  · right
    have hx0 : 0 < z.re := by
      rcases (hz.2 0).lt_or_eq with h | h
      · exact h
      · exfalso
        have := wallSide_two_pos_of_wallZero σ ⟨hz, h.symm⟩ hne2
        change σ.wallSide 2 z = 0 at hi0
        linarith
    have hx1 : z.re < σ.width := by
      rcases (hz.2 1).lt_or_eq with h | h
      · change 0 < σ.width - z.re at h; linarith
      · exfalso
        have := wallSide_two_pos_of_wallOne σ ⟨hz, h.symm⟩ hne1
        change σ.wallSide 2 z = 0 at hi0
        linarith
    obtain ⟨t₁, ht₁, he₁⟩ := rot_coneDisc_one_of_wallTwo σ hwall hx1
    obtain ⟨t₂, ht₂, he₂⟩ := xi_of_wallTwo σ hwall hx0 (θ₂_pos hθ₂)
    have hre := re_f_of_mem_foldWall_two D hθ₁ hθ₂ hwall hne1 hne2
    refine ⟨hz.1, D.foldWall_subset_V 2 hwall, hx0, hx1, by rw [hfix]; exact hx0,
      by rw [hfix]; exact hx1, hre.1, hre.2, Or.inr ⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩⟩
    · rw [he₁]; exact_mod_cast ht₁.ne'
    · rw [he₁, arg_ofReal_of_nonneg ht₁.le, abs_zero]; positivity
    · rw [he₂]; exact_mod_cast ht₂.ne'
    · rw [he₂, arg_ofReal_of_nonneg ht₂.le, abs_zero]; positivity

theorem patchZero_cases {z : ℂ} (hz : z ∈ patchZero D hθ₂) :
    z ∈ σ.triangle ∨ σ.refl 0 z ∈ σ.triangle := by
  obtain ⟨h0, -, hx, hw2, hw2', -, -⟩ := hz
  rw [abs_lt] at hx
  rcases le_or_gt 0 z.re with h | h
  · left
    refine ⟨h0, fun i => ?_⟩
    fin_cases i
    · exact h
    · change 0 ≤ σ.width - z.re; linarith
    · exact hw2.le
  · right
    refine ⟨by simpa [ConeShape.refl] using h0, fun i => ?_⟩
    fin_cases i
    · change 0 ≤ (σ.refl 0 z).re; simp [ConeShape.refl]; linarith
    · change 0 ≤ σ.width - (σ.refl 0 z).re; simp [ConeShape.refl]; linarith
    · exact hw2'.le

theorem patchOne_cases {z : ℂ} (hz : z ∈ patchOne D hθ₁) :
    z ∈ σ.triangle ∨ σ.refl 1 z ∈ σ.triangle := by
  obtain ⟨h0, -, hx1, hx2, hw2, hw2', -, -⟩ := hz
  rcases le_or_gt z.re σ.width with h | h
  · left
    refine ⟨h0, fun i => ?_⟩
    fin_cases i
    · change 0 ≤ z.re; linarith [σ.width_pos]
    · change 0 ≤ σ.width - z.re; linarith
    · exact hw2.le
  · right
    refine ⟨σ.refl_im_pos h0 1, fun i => ?_⟩
    fin_cases i
    · change 0 ≤ (σ.refl 1 z).re; simp [ConeShape.refl]; linarith
    · change 0 ≤ σ.width - (σ.refl 1 z).re; simp [ConeShape.refl]; linarith
    · exact hw2'.le

theorem patchTwo_cases {z : ℂ} (hz : z ∈ patchTwo D hθ₁ hθ₂) :
    z ∈ σ.triangle ∨ σ.refl 2 z ∈ σ.triangle := by
  obtain ⟨h0, -, hx1, hx2, hy1, hy2, -, -, -, -⟩ := hz
  rcases le_or_gt 0 (σ.wallSide 2 z) with h | h
  · left
    refine ⟨h0, fun i => ?_⟩
    fin_cases i
    · exact hx1.le
    · change 0 ≤ σ.width - z.re; linarith
    · exact h
  · right
    refine ⟨σ.refl_im_pos h0 2, fun i => ?_⟩
    fin_cases i
    · exact hy1.le
    · change 0 ≤ σ.width - (σ.refl 2 z).re; linarith
    · change 0 ≤ σ.wallSide 2 (σ.refl 2 z)
      rw [σ.wallSide_refl_two h0]
      have hn : 0 < normSq (z - σ.centre) := normSq_pos.2 (σ.centre_ne h0)
      have : 0 < -σ.wallSide 2 z / (16 * normSq (z - σ.centre)) := by
        apply div_pos (by linarith) (by positivity)
      exact this.le

theorem norm_f_refl {i : Fin 3} {z : ℂ} (hz : z ∈ D.V i) : ‖D.f (σ.refl i z)‖ = ‖D.f z‖ := by
  rw [D.f_refl i z hz, norm_conj]

include hθ₁ hθ₂ in
theorem norm_f_lt_three_of_mainSet {z : ℂ} (hz : z ∈ mainSet D hθ₁ hθ₂) : ‖D.f z‖ < 3 := by
  rcases hz with ((h | h) | h) | h
  · exact norm_f_lt_three D ⟨h.1, fun i => (h.2 i).le⟩
  · rcases patchZero_cases D hθ₂ h with h' | h'
    · exact norm_f_lt_three D h'
    · rw [← norm_f_refl D h.2.1]; exact norm_f_lt_three D h'
  · rcases patchOne_cases D hθ₁ h with h' | h'
    · exact norm_f_lt_three D h'
    · rw [← norm_f_refl D h.2.1]; exact norm_f_lt_three D h'
  · rcases patchTwo_cases D hθ₁ hθ₂ h with h' | h'
    · exact norm_f_lt_three D h'
    · rw [← norm_f_refl D h.2.1]; exact norm_f_lt_three D h'

theorem re_gt_of_mainSet {z : ℂ} (hz : z ∈ mainSet D hθ₁ hθ₂) : -(σ.width / 2) < z.re := by
  have hw := σ.width_pos
  rcases hz with ((h | h) | h) | h
  · linarith [h.2 0, show σ.wallSide 0 z = z.re from rfl]
  · have := h.2.2.1; rw [abs_lt] at this; exact this.1
  · linarith [h.2.2.1]
  · linarith [h.2.2.1]

theorem re_lt_of_mirror_discOne {z : ℂ} (hz : z ∈ mirrorSet σ (discOne D hθ₁)) :
    z.re < -(σ.width / 2) := by
  have := re_of_mem_discOne D hθ₁ hz.2
  simp [ConeShape.refl] at this
  linarith

theorem refl_zero_mem_discTwo {z : ℂ} (hz : z ∈ discTwo D hθ₂) :
    σ.refl 0 z ∈ discTwo D hθ₂ := by
  refine ⟨by simpa [ConeShape.refl] using hz.1, ?_⟩
  rw [σ.coneDisc_vertexTwo_refl_zero, norm_conj]
  exact hz.2

theorem mirror_discTwo {z : ℂ} (hz : z ∈ discTwo D hθ₂) : z ∈ mirrorSet σ (discTwo D hθ₂) :=
  ⟨hz.1, refl_zero_mem_discTwo D hθ₂ hz⟩

theorem not_mem_discOne_of_mirrorMain {z : ℂ} (hz : z ∈ mirrorSet σ (mainSet D hθ₁ hθ₂)) :
    z ∉ discOne D hθ₁ := by
  intro hd
  have h1 := re_of_mem_discOne D hθ₁ hd
  have h2 := re_gt_of_mainSet D hθ₁ hθ₂ hz.2
  simp [ConeShape.refl] at h2
  linarith

theorem not_mem_mirrorDiscOne_of_main {z : ℂ} (hz : z ∈ mainSet D hθ₁ hθ₂) :
    z ∉ mirrorSet σ (discOne D hθ₁) := fun hd => by
  linarith [re_gt_of_mainSet D hθ₁ hθ₂ hz, re_lt_of_mirror_discOne D hθ₁ hd]

theorem not_mem_mirrorDiscOne_of_discOne {z : ℂ} (hz : z ∈ discOne D hθ₁) :
    z ∉ mirrorSet σ (discOne D hθ₁) := fun hd => by
  linarith [re_of_mem_discOne D hθ₁ hz, re_lt_of_mirror_discOne D hθ₁ hd, σ.width_pos]

theorem not_mem_discTwo_of_discOne {z : ℂ} (hz : z ∈ discOne D hθ₁) :
    z ∉ discTwo D hθ₂ := fun hd => by
  have h1 := re_of_mem_discOne D hθ₁ hz
  have h2 := re_of_mem_discTwo D hθ₂ hd
  rw [abs_lt] at h2
  linarith

theorem not_mem_discTwo_of_mirrorDiscOne {z : ℂ} (hz : z ∈ mirrorSet σ (discOne D hθ₁)) :
    z ∉ discTwo D hθ₂ := fun hd => by
  have h1 := re_lt_of_mirror_discOne D hθ₁ hz
  have h2 := re_of_mem_discTwo D hθ₂ hd
  rw [abs_lt] at h2
  linarith

theorem mainSet_inter_mirror_subset {z : ℂ} (hz : z ∈ mainSet D hθ₁ hθ₂)
    (hz' : z ∈ mirrorSet σ (mainSet D hθ₁ hθ₂)) : z ∈ patchZero D hθ₂ := by
  have hrefl : σ.refl 0 (σ.refl 0 z) = z := σ.refl_refl hz'.1 0
  have key : ∀ w : ℂ, w ∈ mainSet D hθ₁ hθ₂ → 0 ≤ w.re ∨ w ∈ patchZero D hθ₂ := by
    intro w hw
    rcases hw with ((h | h) | h) | h
    · exact Or.inl (h.2 0).le
    · exact Or.inr h
    · exact Or.inl (by linarith [h.2.2.1, σ.width_pos])
    · exact Or.inl h.2.2.1.le
  have hstab : ∀ w : ℂ, w ∈ patchZero D hθ₂ → σ.refl 0 w ∈ patchZero D hθ₂ := by
    rintro w ⟨h0, hV, hx, hw2, hw2', hre, hwedge⟩
    have hw0 := σ.refl_refl h0 0
    refine ⟨by simpa [ConeShape.refl] using h0, D.refl_mapsTo_V 0 hV,
      by simpa [ConeShape.refl] using hx, hw2', by rw [hw0]; exact hw2, ?_, ?_⟩
    · rw [D.f_refl 0 w hV, conj_re]; exact hre
    · rw [σ.coneDisc_vertexTwo_refl_zero, norm_conj]
      rcases hwedge with h | ⟨hne, ha⟩
      · exact Or.inl h
      · refine Or.inr ⟨by simpa using hne, ?_⟩
        rw [arg_conj, ite_eq_right (fun h => by
          rw [h, abs_of_pos Real.pi_pos] at ha
          have := pi_div_le_two hθ₂
          have hp : (1 : ℝ) < 2 * p₂ := by
            have : (1 : ℝ) ≤ p₂ := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr (p₂_ne_zero hθ₂)
            linarith
          have : Real.pi / (2 * p₂) < Real.pi := by
            rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
          linarith), abs_neg]
        exact ha
  rcases key z hz with h | h
  · rcases key _ hz'.2 with h' | h'
    · have : z.re = 0 := by simp [ConeShape.refl] at h'; linarith
      rcases hz with ((h1 | h1) | h1) | h1
      · exfalso; have := h1.2 0; change 0 < z.re at this; linarith
      · exact h1
      · exfalso; linarith [h1.2.2.1, σ.width_pos]
      · exfalso; linarith [h1.2.2.1]
    · rw [← hrefl]; exact hstab _ h'
  · exact h

end Fold

end TwoConeFold

end DifferentialGeometry.Topology.ThreeManifold.Seifert
