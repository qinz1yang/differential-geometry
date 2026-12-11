module

public import DifferentialGeometry.Geometry.Collapse.Inhabitants.BoundaryComponentCount
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollarAlternative
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.CompactDerivativeControl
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
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspBoundaryInst
public import DifferentialGeometry.Geometry.Collapse.VolumeCollapse
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PlanarModels

public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped ENNReal Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

private theorem smallBoundary_scale (D V R w : ℝ) (hD : 0 ≤ D) (hV : 0 ≤ V)
    (hR : 0 < R) (hw : 0 < w) :
    ∃ a : ℝ, 0 < a ∧ a * D ≤ w ∧ a ^ 2 * V ≤ w * R ^ 3 := by
  let a := min 1 (min (w / (D + 1)) (w * R ^ 3 / (V + 1)))
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have ha1 : a ≤ 1 := min_le_left _ _
  have haD : a ≤ w / (D + 1) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have haV : a ≤ w * R ^ 3 / (V + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have haDw := (le_div_iff₀ (by positivity : 0 < D + 1)).mp haD
  have haVw := (le_div_iff₀ (by positivity : 0 < V + 1)).mp haV
  refine ⟨a, ha, by nlinarith, ?_⟩
  have hs : a ^ 2 ≤ a := by nlinarith
  have hv := mul_le_mul_of_nonneg_right hs hV
  nlinarith

private theorem smallBoundary_curvature_floor (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) {C : ℝ} (hC : 0 < C)
    (hsec : ∀ q ∈ W.model.interior W.Carrier,
      DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelowAt g q (-C)) :
    ∀ p, ENNReal.ofReal boundaryBufferDistance < distanceToBoundary W g p →
      ENNReal.ofReal (1 / (C + 1)) ≤ Curvature.CurvatureRadius.curvatureRadius g p := by
  let R := 1 / (C + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : R ≤ 1 := by
    dsimp [R]
    apply (div_le_one (by positivity : 0 < C + 1)).2
    linarith
  have hCR : C * R ≤ 1 := by
    dsimp [R]
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one (by positivity : 0 < C + 1)).2 (by linarith)
  have hCRR : C * R ^ 2 ≤ 1 := by
    have hs : R ^ 2 ≤ R := by nlinarith
    exact (mul_le_mul_of_nonneg_left hs hC.le).trans hCR
  have hCI : C ≤ (R ^ 2)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ (pow_pos hR 2)).2 hCRR
  intro p hp
  refine Curvature.CurvatureRadius.ofReal_le_curvatureRadius g hR ?_
  intro q hq
  have hb : ENNReal.ofReal R ≤ distanceToBoundary W g p :=
    (ENNReal.ofReal_le_ofReal (hR1.trans (by norm_num [boundaryBufferDistance]))).trans hp.le
  exact (hsec q (riemannianBallOf_subset_interior W g hb hq)).mono (neg_le_neg hCI)

private theorem smallBoundary_volume (a : ℝ) (ha : 0 < a) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡∂ 3) (productSet.{u} 2)
      (doubleCuspMetric.{u} a ha) =
      ENNReal.ofReal (a ^ 2) • Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡∂ 3)
        (productSet.{u} 2) (doubleCuspMetric.{u} 1 zero_lt_one) := by
  let w : ℝ → ℝ := fun r => Real.exp (doubleCuspLogProfile r)
  have hw : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ w :=
    (Real.contDiff_exp.comp doubleCuspLogProfile_smooth).contMDiff
  have hp (r : ℝ) : 0 < w r := Real.exp_pos _
  have he : (DifferentialGeometry.euclideanMetric (E := ℝ)).warpedProduct
      Hyperbolic.standardCuspTorusMetric w hw hp =
      doubleCuspRealMetric 1 zero_lt_one := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v z
    rw [SmoothRiemannianMetric.warpedProduct_inner]
    rw [doubleCuspRealMetric, SmoothRiemannianMetric.warpedProduct_inner]
    simp only [doubleCuspWarp, one_mul]
    rfl
  have h := DifferentialGeometry.Geometry.Metric.WarpedProduct.volume_warped_fiber_scale_pullback
    (I := 𝓡∂ 3) (J := torusModel) (M := productSet.{u} 2) (N := Topology.Torus)
    (by simp : Module.finrank ℝ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2)
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
    Hyperbolic.standardCuspTorusMetric w hw hp
    doubleCuspCoordinate.{u} doubleCuspCoordinate_smooth.{u}
    doubleCuspCoordinate_immersion.{u} a ha
  change Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡∂ 3) (productSet.{u} 2)
    ((doubleCuspRealMetric a ha).pullback doubleCuspCoordinate.{u}
      doubleCuspCoordinate_smooth.{u} doubleCuspCoordinate_immersion.{u}) = _ at h
  rw [he] at h
  exact h

private theorem smallBoundary_volume_bound :
    ∃ V : ℝ, 0 < V ∧ ∀ (a : ℝ) (ha : 0 < a),
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡∂ 3) (productSet.{u} 2)
        (doubleCuspMetric.{u} a ha) univ ≤ ENNReal.ofReal (a ^ 2 * V) := by
  let μ := Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡∂ 3) (productSet.{u} 2)
    (doubleCuspMetric.{u} 1 zero_lt_one)
  let smallBoundaryFinite : IsFiniteMeasure μ :=
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  refine ⟨(μ univ).toReal + 1, by positivity, fun a ha => ?_⟩
  rw [smallBoundary_volume a ha, smul_apply, smul_eq_mul]
  change ENNReal.ofReal (a ^ 2) * μ univ ≤ _
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  apply mul_le_mul_right
  calc
    μ univ = ENNReal.ofReal (μ univ).toReal :=
      (ENNReal.ofReal_toReal (measure_lt_top μ univ).ne).symm
    _ ≤ ENNReal.ofReal ((μ univ).toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)

theorem exists_doubleCuspBoundaryExport (K : ℕ) (hK : 2 ≤ K) (w₀ ε : ℝ)
    (hw₀ : 0 < w₀) (hw₀small : w₀ ≤ 1 / 6408) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 1000) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧
      ∃ P : BoundaryCollarWithProductOrSeparation annulusCircleCarrier.{u}
        (doubleCuspMetric.{u} a ha) K A w₀ ε, P.cusp.count = 2 := by
  obtain ⟨C, hC, hsec⟩ := exists_doubleCuspRealMetric_sectionalBound
  obtain ⟨V, hV, hvol⟩ := smallBoundary_volume_bound.{u}
  obtain ⟨D, hD, hdiam⟩ := exists_standardCuspTorus_diameter
  let R : ℝ := 1 / (C + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨a, ha, haD, haV⟩ := smallBoundary_scale D V R w₀ hD.le hV.le hR hw₀
  let g := doubleCuspMetric.{u} a ha
  have hfloor : ∀ p, ENNReal.ofReal boundaryBufferDistance <
      distanceToBoundary annulusCircleCarrier.{u} g p →
      ENNReal.ofReal R ≤ Curvature.CurvatureRadius.curvatureRadius g p :=
    smallBoundary_curvature_floor annulusCircleCarrier.{u} g hC
      (fun p hp => doubleCuspMetric_sectional_interior a ha C (hsec a ha) p hp)
  have hvolume : boundaryVolumeCollapsed annulusCircleCarrier.{u} g w₀ :=
    boundaryVolumeCollapsed_of_curvatureRadius_floor annulusCircleCarrier.{u} g hw₀ hR hfloor
      ((hvol a ha).trans (ENNReal.ofReal_le_ofReal haV))
  obtain ⟨A, hA, hderiv⟩ := exists_compact_curvatureDerivativeControl
    annulusCircleCarrier.{u} g K hw₀
  let B := doubleCuspNearlyCuspidalBoundaryAt.{u} a ha D hD.le hdiam K w₀ haD
  let P₀ : BoundaryCollapsePremises annulusCircleCarrier.{u} g K A w₀ :=
    ⟨B, hvolume, hderiv⟩
  let P := BoundaryCollarWithProductOrSeparation.ofCollar
    (BoundaryCollar.ofPremises P₀ hK hw₀small hε (by linarith)) (by omega) hεsmall
  exact ⟨a, ha, A, hA, P, P.cusp.count_eq_two_of_annulus⟩

theorem exists_doubleCuspBoundaryCollar (K : ℕ) (hK : 2 ≤ K) (w₀ ε : ℝ)
    (hw₀ : 0 < w₀) (hw₀small : w₀ ≤ 1 / 6408) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 1000) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧
      ∃ P : BoundaryCollar annulusCircleCarrier.{u}
        (doubleCuspMetric.{u} a ha) K A w₀ ε, P.cusp.count = 2 := by
  obtain ⟨a, ha, A, hA, P, hc⟩ :=
    exists_doubleCuspBoundaryExport.{u} K hK w₀ ε hw₀ hw₀small hε hεsmall
  exact ⟨a, ha, A, hA, P.toBoundaryCollar, hc⟩

end DifferentialGeometry.Geometry.Collapse
