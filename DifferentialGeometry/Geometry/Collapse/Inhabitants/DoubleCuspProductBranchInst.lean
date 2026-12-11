module

public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspBoundaryInst
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Collapse.CutPieceBalls
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspCurvature
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspDerivativeUniform
public import DifferentialGeometry.Geometry.Metric.WarpedProduct.FiberVolume
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PlanarModels
public import DifferentialGeometry.Geometry.Collapse.VolumeCollapse
public import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

theorem exists_doubleCusp_boundary_sequence (K : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (W : ℕ → CompactCarrier.{0}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
      (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
      (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
      ∀ n, (B n).count = 2 := by
  have hmem (n : ℕ) : ∃ (a : ℝ) (ha : 0 < a)
      (B : NearlyCuspidalBoundary annulusCircleCarrier.{0} (doubleCuspMetric.{0} a ha) K
        (boundaryCounterexampleRatio δ₀ (n + 1))), B.count = 2 := by
    obtain ⟨a, ha, _, B, hc, _⟩ := exists_doubleCuspNearlyCuspidalBoundary.{0} K
      (boundaryCounterexampleRatio_pos hδ₀ (Nat.le_add_left 1 n))
    exact ⟨a, ha, B, hc⟩
  choose a ha B hc using hmem
  exact ⟨fun _ => annulusCircleCarrier.{0}, fun _ => connectedSpace_productSet (Or.inl rfl),
    fun n => doubleCuspMetric.{0} (a n) (ha n), B, hc⟩

end

theorem doubleCuspBoundary_components_eq_torus_product
    {g : SmoothRiemannianMetric annulusCircleCarrier.{u}.model annulusCircleCarrier.{u}.Carrier}
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary annulusCircleCarrier.{u} g K δ)
    (hc : B.count = 2) (hcomp : ∀ i, B.component i = Collapse.cuspTruncationBoundaryComponent.{u} (Fin.cast hc i)) :
    ∃ (i j : Fin B.count), i ≠ j ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) annulusCircleCarrier.{u}.model
          (Topology.Torus × Set.Icc (0 : ℝ) 1) annulusCircleCarrier.{u}.Carrier ∞,
        (∀ p, D p ∈ B.component i ↔ p.2.1 = 0) ∧ ∀ p, D p ∈ B.component j ↔ p.2.1 = 1 := by
  refine ⟨Fin.cast hc.symm 0, Fin.cast hc.symm 1, fun h => ?_,
    torusMonodromyPolarDiffeomorph.{u}.symm, fun p => ?_, fun p => ?_⟩
  · have h' := congrArg (Fin.cast hc) h
    simp at h'
  · rw [hcomp, Fin.cast_cast, Fin.cast_eq_self]
    change (torusMonodromyPolarDiffeomorph.{u} (torusMonodromyPolarDiffeomorph.{u}.symm p)).2 =
      (if (0 : Fin 2) = 0 then 0 else 1) ↔ _
    rw [Diffeomorph.apply_symm_apply, ite_eq_left_of_eq_true _ _ (eq_self _), Subtype.ext_iff]
    rfl
  · rw [hcomp, Fin.cast_cast, Fin.cast_eq_self]
    change (torusMonodromyPolarDiffeomorph.{u} (torusMonodromyPolarDiffeomorph.{u}.symm p)).2 =
      (if (1 : Fin 2) = 0 then 0 else 1) ↔ _
    rw [Diffeomorph.apply_symm_apply, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      Subtype.ext_iff]
    rfl

theorem exists_doubleCusp_standing_sequence_product (K : ℕ) :
    ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧ ∀ δ₀ : ℝ, 0 < δ₀ →
      ∃ (W : ℕ → CompactCarrier.{0}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, (B n).count = 2) ∧
        (∀ n, ∃ (i j : Fin (B n).count), i ≠ j ∧
          ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (W n).model (Topology.Torus × Set.Icc (0 : ℝ) 1)
            (W n).Carrier ∞,
            (∀ p, D p ∈ (B n).component i ↔ p.2.1 = 0) ∧
              ∀ p, D p ∈ (B n).component j ↔ p.2.1 = 1) ∧
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) ∧
        ∀ n, Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1)) := by
  obtain ⟨A, hA, hctrl⟩ := doubleCusp_curvatureDerivativesControlled.{0} K
  obtain ⟨V, hV, hvol⟩ := exists_doubleCuspMetric_volume_bound.{0}
  obtain ⟨R, hR, _, hfloor⟩ := exists_doubleCuspMetric_curvatureRadius_floor.{0}
  obtain ⟨D, hD, hdiam⟩ := exists_standardCuspTorus_diameter
  refine ⟨A, hA, fun δ₀ hδ₀ => ?_⟩
  have hd (n : ℕ) : 0 < boundaryCounterexampleRatio δ₀ (n + 1) :=
    boundaryCounterexampleRatio_pos hδ₀ (Nat.le_add_left 1 n)
  have hscale (n : ℕ) := exists_doubleCuspStandingScale hD hV hR (hd n)
  choose a ha ha1 haD haV using hscale
  refine ⟨fun _ => annulusCircleCarrier.{0}, fun _ => connectedSpace_productSet (Or.inl rfl),
    fun n => doubleCuspMetric.{0} (a n) (ha n),
    fun n => doubleCuspNearlyCuspidalBoundaryAt.{0} (a n) (ha n) D hD.le hdiam K
      (boundaryCounterexampleRatio δ₀ (n + 1)) (haD n), fun _ => rfl,
    fun n => doubleCuspBoundary_components_eq_torus_product _ rfl (fun _ => rfl), fun n => ?_,
    fun n => hctrl (a n) (ha n) (ha1 n) _ (hd n)⟩
  exact boundaryVolumeCollapsed_of_curvatureRadius_floor annulusCircleCarrier.{0}
    (doubleCuspMetric.{0} (a n) (ha n)) (hd n) hR (hfloor (a n) (ha n))
    ((hvol (a n) (ha n)).trans (ENNReal.ofReal_le_ofReal (haV n)))

end DifferentialGeometry.Geometry.Collapse
