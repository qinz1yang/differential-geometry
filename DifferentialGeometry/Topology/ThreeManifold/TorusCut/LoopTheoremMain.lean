/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation
public import DifferentialGeometry.Topology.LocalDegree.ChartParity
public import DifferentialGeometry.Topology.ThreeManifold.LocalOrientation
public import DifferentialGeometry.Topology.LocalDegree.ManifoldParity
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Taming
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCutting
public import DifferentialGeometry.Topology.Connected.LoopTheoremComp
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Nat.Nth
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralTorusBicollar
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPieceAtlas
public import Mathlib.Analysis.Complex.Basic
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsCombinatorialTriangulation
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.LoopTheoremCore

@[expose] public section

set_option autoImplicit false

section Donor01_OrientationParity

open Set Filter
open scoped Topology Manifold ContDiff

noncomputable section

namespace DifferentialGeometry.Topology

open DifferentialGeometry.LocalDegree DifferentialGeometry.Topology.Manifold.Background

universe u

private theorem embeddingOrientationParity_eq_of_differentiableAt {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hf : ContinuousOn f U) (hfi : InjOn f U) (x : U) (hd : DifferentiableAt ℝ f x)
    (hdet : LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0) :
    embeddingOrientationParity hU hf hfi x =
      if 0 < LinearMap.det (fderiv ℝ f x).toLinearMap then 0 else 1 := by
  have hfd : fderiv ℝ (fun w => f w - f x) x = fderiv ℝ f x := fderiv_sub_const _
  unfold embeddingOrientationParity
  rw [euclideanLocalDegree_eq_sign_det_fderiv _ (hd.sub_const _) (by rwa [hfd]), hfd]
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · simp [sign_neg hneg, not_lt.mpr hneg.le]
  · simp [sign_pos hpos, hpos]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] {o : TangentOrientationSection M}

omit [IsManifold ThreeModel ∞ M] in
private theorem writtenInExtChartAt_chart (y : M) (c : OpenPartialHomeomorph M DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    writtenInExtChartAt ThreeModel ThreeModel y c = c ∘ (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace y).symm := by
  funext z
  simp [writtenInExtChartAt]

omit [IsManifold ThreeModel ∞ M] in
private theorem chartOrientationParity_chartAt {y : M} (c : OpenPartialHomeomorph M DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (hc : y ∈ c.source) (hd : MDifferentiableAt ThreeModel ThreeModel c y)
    (hdet : LinearMap.det (mfderiv ThreeModel ThreeModel c y).toLinearMap ≠ 0) :
    chartOrientationParity (d := 2) (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace y) c y
        (mem_chart_source DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace y) hc =
      if 0 < LinearMap.det (mfderiv ThreeModel ThreeModel c y).toLinearMap then 0 else 1 := by
  have hw := writtenInExtChartAt_chart y c
  have hdiff : DifferentiableAt ℝ (c ∘ (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace y).symm) (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace y y) := by
    have h := hd.differentiableWithinAt_writtenInExtChartAt
    rw [hw] at h
    simpa [differentiableWithinAt_univ] using h
  have hfd : fderiv ℝ (c ∘ (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace y).symm) (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace y y) =
      mfderiv ThreeModel ThreeModel c y := by
    rw [hd.mfderiv_abuse, hw]
    simp
  have hdet' : LinearMap.det
      (fderiv ℝ (c ∘ (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace y).symm) (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace y y)).toLinearMap ≠ 0 := by
    rw [hfd]
    exact hdet
  unfold chartOrientationParity
  exact (embeddingOrientationParity_eq_of_differentiableAt (d := 2) _ _ _ _ hdiff hdet').trans
    (congrArg (fun L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace =>
      if 0 < LinearMap.det (L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) then (0 : ZMod 2) else 1) hfd)

private theorem det_pos_iff_of_positive {y : M} (S : ThreeManifold.OrientedChartSimplex o y) :
    0 < LinearMap.det (mfderiv ThreeModel ThreeModel S.chart y).toLinearMap ↔
      ThreeManifold.standardThreeOrientation = o.orientation y := by
  let L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv ThreeModel ThreeModel S.chart y).toLinearMap S.derivative_bijective
  let ori : Orientation ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (Fin 3) := o.orientation y
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := by simp
  have h := Orientation.map_eq_iff_det_pos ori L hcard
  have hpos : Orientation.map (Fin 3) L ori = ThreeManifold.standardThreeOrientation := S.positive
  have hL : (L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      (mfderiv ThreeModel ThreeModel S.chart y).toLinearMap := LinearMap.ext fun _ => rfl
  exact (iff_of_eq (congrArg (fun A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => 0 < LinearMap.det A)
    hL)).symm.trans (h.symm.trans (Eq.congr_left hpos))

private theorem det_ne_zero_of_bijective {f : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hf : Function.Bijective f) : LinearMap.det f ≠ 0 := by
  have h := (LinearEquiv.ofBijective f hf).det.ne_zero
  rwa [LinearEquiv.coe_det,
    show ((LinearEquiv.ofBijective f hf : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) = f from
      LinearMap.ext fun _ => rfl] at h

theorem ThreeManifold.TorusCut.chartOrientationParity_eq_zero {y : M}
    (S T : OrientedChartSimplex o y) :
    chartOrientationParity (d := 2) S.chart T.chart y S.center_mem T.center_mem = 0 := by
  have hφ := mem_chart_source DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace y
  have hST := (det_pos_iff_of_positive S).trans (det_pos_iff_of_positive T).symm
  rw [← chartOrientationParity_add S.chart (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace y) T.chart y S.center_mem hφ
    T.center_mem, chartOrientationParity_symm S.chart _ y S.center_mem hφ,
    chartOrientationParity_chartAt S.chart S.center_mem S.differentiableAt
      (det_ne_zero_of_bijective S.derivative_bijective),
    chartOrientationParity_chartAt T.chart T.center_mem T.differentiableAt
      (det_ne_zero_of_bijective T.derivative_bijective)]
  by_cases h : 0 < LinearMap.det (mfderiv ThreeModel ThreeModel S.chart y).toLinearMap
  · simp only [h, hST.mp h, ↓reduceIte, add_zero]
  · simp only [h, mt hST.mpr h, ↓reduceIte]
    decide

def chartCompParity (c : OpenPartialHomeomorph M DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) {U : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hU : IsOpen U) {F : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → M} (hF : ContinuousOn F U) (hFi : InjOn F U)
    (x : U) (hx : F x ∈ c.source) : ZMod 2 :=
  DifferentialGeometry.LocalDegree.chartCompParity c hU hF hFi x hx

def orientedParity (o : TangentOrientationSection M) {U : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hU : IsOpen U)
    {F : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → M} (hF : ContinuousOn F U) (hFi : InjOn F U) (x : U) : ZMod 2 :=
  chartCompParity (Classical.choice (ThreeManifold.exists_orientedChartSimplex o (F x))).chart hU hF hFi x
    (Classical.choice (ThreeManifold.exists_orientedChartSimplex o (F x))).center_mem

section Parity

variable {U : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hU : IsOpen U) {F : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → M}
  (hF : ContinuousOn F U) (hFi : InjOn F U)

omit [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem chartCompParity_eq_add (c c' : OpenPartialHomeomorph M DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (x : U)
    (hx : F x ∈ c.source) (hx' : F x ∈ c'.source) :
    chartCompParity c' hU hF hFi x hx' =
      chartCompParity c hU hF hFi x hx + chartOrientationParity (d := 2) c c' (F x) hx hx' := by
  simp only [chartCompParity, DifferentialGeometry.LocalDegree.chartCompParity]
  have hW : IsOpen (U ∩ F ⁻¹' (c.source ∩ c'.source)) :=
    hF.isOpen_inter_preimage hU (c.open_source.inter c'.open_source)
  have hxW : (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ U ∩ F ⁻¹' (c.source ∩ c'.source) := ⟨x.2, hx, hx'⟩
  have hfc : ContinuousOn (c ∘ F) (U ∩ F ⁻¹' (c.source ∩ c'.source)) :=
    c.continuousOn.comp (hF.mono fun _ hz => hz.1) fun _ hz => hz.2.1
  have hfi : InjOn (c ∘ F) (U ∩ F ⁻¹' (c.source ∩ c'.source)) :=
    c.injOn.comp (hFi.mono fun _ hz => hz.1) fun _ hz => hz.2.1
  have hm : MapsTo (c ∘ F) (U ∩ F ⁻¹' (c.source ∩ c'.source)) (c.symm ≫ₕ c').source := by
    intro z hz
    refine ⟨c.map_source hz.2.1, ?_⟩
    change c.symm (c (F z)) ∈ c'.source
    rw [c.left_inv hz.2.1]
    exact hz.2.2
  have hcomp := embeddingOrientationParity_comp (d := 2) hW (c.symm ≫ₕ c').open_source hfc hfi
    (c.symm ≫ₕ c').continuousOn (c.symm ≫ₕ c').injOn hm ⟨x, hxW⟩
  have heq : ((c.symm ≫ₕ c') ∘ (c ∘ F)) =ᶠ[𝓝 (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)] (c' ∘ F) := by
    filter_upwards [hW.mem_nhds hxW] with z hz
    change c' (c.symm (c (F z))) = c' (F z)
    rw [c.left_inv hz.2.1]
  have h1 : embeddingOrientationParity (d := 2) hW hfc hfi ⟨x, hxW⟩ =
      embeddingOrientationParity (d := 2) (hF.isOpen_inter_preimage hU c.open_source)
        (c.continuousOn.comp (hF.mono inter_subset_left) fun _ hz => hz.2)
        (c.injOn.comp (hFi.mono inter_subset_left) fun _ hz => hz.2) ⟨x, x.2, hx⟩ :=
    embeddingOrientationParity_congr (d := 2) hW _ hfc hfi _ _ hxW _ EventuallyEq.rfl
  have h2 : embeddingOrientationParity (d := 2) hW ((c.symm ≫ₕ c').continuousOn.comp hfc hm)
      ((c.symm ≫ₕ c').injOn.comp hfi hm) ⟨x, hxW⟩ =
      embeddingOrientationParity (d := 2) (hF.isOpen_inter_preimage hU c'.open_source)
        (c'.continuousOn.comp (hF.mono inter_subset_left) fun _ hz => hz.2)
        (c'.injOn.comp (hFi.mono inter_subset_left) fun _ hz => hz.2) ⟨x, x.2, hx'⟩ :=
    embeddingOrientationParity_congr (d := 2) hW _ _ _ _ _ hxW _ heq
  rw [← h1, ← h2]
  exact hcomp

theorem orientedParity_eq_of_chart (x : U) (S : ThreeManifold.OrientedChartSimplex o (F x)) :
    orientedParity o hU hF hFi x = chartCompParity S.chart hU hF hFi x S.center_mem := by
  unfold orientedParity
  rw [chartCompParity_eq_add hU hF hFi _ S.chart x _ S.center_mem,
    ThreeManifold.TorusCut.chartOrientationParity_eq_zero, add_zero]

private theorem orientedParity_eq_of_chart_of_eq {z : M} (S : ThreeManifold.OrientedChartSimplex o z) (x : U)
    (hz : F x = z) :
    orientedParity o hU hF hFi x =
      chartCompParity S.chart hU hF hFi x (by rw [hz]; exact S.center_mem) := by
  subst hz
  exact orientedParity_eq_of_chart hU hF hFi x S

theorem isLocallyConstant_orientedParity :
    IsLocallyConstant (orientedParity o hU hF hFi) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x₀
  obtain ⟨e, V, hV, hx₀V, hT⟩ := ThreeManifold.exists_open_orientedChartSimplex o (F x₀)
  have hVe : V ⊆ e.source := fun z hz => by
    obtain ⟨T, rfl⟩ := hT z hz
    exact T.center_mem
  have hW : IsOpen (U ∩ F ⁻¹' V) := hF.isOpen_inter_preimage hU hV
  have hx₀W : (x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ U ∩ F ⁻¹' V := ⟨x₀.2, hx₀V⟩
  have hQW := connectedComponentIn_subset (U ∩ F ⁻¹' V) (x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
  have hx₀Q := mem_connectedComponentIn hx₀W
  have hQe : connectedComponentIn (U ∩ F ⁻¹' V) (x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ⊆ U ∩ F ⁻¹' e.source :=
    fun z hz => ⟨(hQW hz).1, hVe (hQW hz).2⟩
  have key : ∀ (x : U)
      (hx : (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ connectedComponentIn (U ∩ F ⁻¹' V) (x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
      orientedParity o hU hF hFi x =
        DifferentialGeometry.LocalDegree.chartCompParity e hU hF hFi x (hVe (hQW hx).2) := by
    intro x hx
    obtain ⟨T, hTe⟩ := hT (F x) (hQW hx).2
    subst hTe
    exact orientedParity_eq_of_chart hU hF hFi x T
  refine ⟨Subtype.val ⁻¹' connectedComponentIn (U ∩ F ⁻¹' V) (x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace),
    hW.connectedComponentIn.preimage continuous_subtype_val, hx₀Q, fun x hx => ?_⟩
  rw [key x hx, key x₀ hx₀Q]
  simp only [DifferentialGeometry.LocalDegree.chartCompParity]
  exact embeddingOrientationParity_eq_of_isPreconnected (d := 2) _ _ _
    isPreconnected_connectedComponentIn hQe hx hx₀Q

theorem orientedParity_eq_of_isPreconnected {A : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hA : IsPreconnected A)
    (hAU : A ⊆ U) {x y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hx : x ∈ A) (hy : y ∈ A) :
    orientedParity o hU hF hFi ⟨x, hAU hx⟩ = orientedParity o hU hF hFi ⟨y, hAU hy⟩ := by
  have hA' : IsPreconnected ((Subtype.val : U → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ⁻¹' A) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.mpr hAU]
    exact hA
  exact (isLocallyConstant_orientedParity hU hF hFi).apply_eq_of_isPreconnected hA' hx hy

theorem orientedParity_congr {V : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hV : IsOpen V) {G : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → M}
    (hG : ContinuousOn G V) (hGi : InjOn G V) {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hxU : x ∈ U) (hxV : x ∈ V)
    (hFG : F =ᶠ[𝓝 x] G) :
    orientedParity o hU hF hFi ⟨x, hxU⟩ = orientedParity o hV hG hGi ⟨x, hxV⟩ := by
  obtain ⟨S⟩ := ThreeManifold.exists_orientedChartSimplex o (F x)
  rw [orientedParity_eq_of_chart hU hF hFi ⟨x, hxU⟩ S,
    orientedParity_eq_of_chart_of_eq hV hG hGi S ⟨x, hxV⟩ hFG.self_of_nhds.symm]
  simp only [chartCompParity, DifferentialGeometry.LocalDegree.chartCompParity]
  exact embeddingOrientationParity_congr (d := 2) _ _ _ _ _ _ _ _ (hFG.fun_comp S.chart)

theorem orientedParity_comp {V : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hV : IsOpen V) {g : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hg : ContinuousOn g V) (hgi : InjOn g V) (hm : MapsTo g V U) (x : V) :
    orientedParity o hV (hF.comp hg hm) (hFi.comp hgi hm) x =
      embeddingOrientationParity (d := 2) hV hg hgi x +
        orientedParity o hU hF hFi ⟨g x, hm x.2⟩ := by
  obtain ⟨S⟩ := ThreeManifold.exists_orientedChartSimplex o (F (g x))
  rw [orientedParity_eq_of_chart hV (hF.comp hg hm) (hFi.comp hgi hm) x S,
    orientedParity_eq_of_chart hU hF hFi ⟨g x, hm x.2⟩ S]
  simp only [chartCompParity, DifferentialGeometry.LocalDegree.chartCompParity]
  have hW : IsOpen (V ∩ (F ∘ g) ⁻¹' S.chart.source) :=
    (hF.comp hg hm).isOpen_inter_preimage hV S.chart.open_source
  have hxW : (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ V ∩ (F ∘ g) ⁻¹' S.chart.source := ⟨x.2, S.center_mem⟩
  have hmW : MapsTo g (V ∩ (F ∘ g) ⁻¹' S.chart.source) (U ∩ F ⁻¹' S.chart.source) :=
    fun _ hz => ⟨hm hz.1, hz.2⟩
  have hcomp := embeddingOrientationParity_comp (d := 2) hW
    (hF.isOpen_inter_preimage hU S.chart.open_source) (hg.mono inter_subset_left)
    (hgi.mono inter_subset_left)
    (S.chart.continuousOn.comp (hF.mono inter_subset_left) fun _ hz => hz.2)
    (S.chart.injOn.comp (hFi.mono inter_subset_left) fun _ hz => hz.2) hmW ⟨x, hxW⟩
  have h1 : embeddingOrientationParity (d := 2) hW (hg.mono inter_subset_left)
      (hgi.mono inter_subset_left) ⟨x, hxW⟩ = embeddingOrientationParity (d := 2) hV hg hgi x :=
    embeddingOrientationParity_congr (d := 2) _ _ _ _ _ _ _ _ EventuallyEq.rfl
  rw [h1] at hcomp
  exact hcomp

private theorem hasFDerivAt_affineEquiv (A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ᵃ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    HasFDerivAt (A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
      (LinearMap.toContinuousLinearMap (A.linear : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) x := by
  have h : (A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = fun z => A.linear z + A 0 := by
    funext z
    simpa using A.map_vadd 0 z
  rw [h]
  exact (LinearMap.toContinuousLinearMap
    (A.linear : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)).hasFDerivAt.add_const (A 0)

omit [IsManifold ThreeModel ∞ M] in
private theorem embeddingOrientationParity_affineEquiv (A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ᵃ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    {V : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hV : IsOpen V) (x : V) :
    embeddingOrientationParity (d := 2) hV
        (A.continuous_of_finiteDimensional.continuousOn) (A.injective.injOn) x =
      if 0 < LinearMap.det (A.linear : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) then 0 else 1 := by
  have hA := hasFDerivAt_affineEquiv A x
  rw [embeddingOrientationParity_eq_of_differentiableAt (d := 2) hV _ _ x hA.differentiableAt
    (by
      rw [hA.fderiv, LinearMap.coe_toContinuousLinearMap, ← LinearEquiv.coe_det]
      exact (LinearEquiv.det A.linear).ne_zero), hA.fderiv]
  rfl

theorem orientedParity_comp_affineEquiv (A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ᵃ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) {V : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hV : IsOpen V) (hG : ContinuousOn (F ∘ A) V) (hGi : InjOn (F ∘ A) V) (hm : MapsTo A V U)
    (x : V) :
    orientedParity o hV hG hGi x = orientedParity o hU hF hFi ⟨A x, hm x.2⟩ +
      if 0 < LinearMap.det (A.linear : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) then 0 else 1 := by
  rw [add_comm, ← embeddingOrientationParity_affineEquiv A hV x]
  exact orientedParity_comp hU hF hFi hV A.continuous_of_finiteDimensional.continuousOn
    A.injective.injOn hm x

private theorem ite_zero_one_eq_zero_iff (p : Prop) [Decidable p] :
    (if p then 0 else 1 : ZMod 2) = 0 ↔ p := by
  by_cases h : p
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    decide

theorem orientedParity_eq_zero_iff_of_mdifferentiableAt (x : U)
    (hd : MDifferentiableAt ThreeModel ThreeModel F x)
    (hb : Function.Bijective (mfderiv ThreeModel ThreeModel F x)) :
    orientedParity o hU hF hFi x = 0 ↔
      Orientation.map (Fin 3) (LinearEquiv.ofBijective
          (mfderiv ThreeModel ThreeModel F x).toLinearMap hb) ThreeManifold.standardThreeOrientation =
        o.orientation (F x) := by
  obtain ⟨S⟩ := ThreeManifold.exists_orientedChartSimplex o (F x)
  rw [orientedParity_eq_of_chart hU hF hFi x S]
  simp only [chartCompParity, DifferentialGeometry.LocalDegree.chartCompParity]
  have hcd : MDifferentiableAt ThreeModel ThreeModel (S.chart ∘ F) x :=
    S.differentiableAt.comp (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) hd
  have hdiff : DifferentiableAt ℝ (S.chart ∘ F) x :=
    mdifferentiableAt_iff_differentiableAt.mp hcd
  have hfd : fderiv ℝ (S.chart ∘ F) x = (mfderiv ThreeModel ThreeModel S.chart (F x)).comp
      (mfderiv ThreeModel ThreeModel F x) := by
    rw [← mfderiv_comp (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) S.differentiableAt hd, mfderiv_eq_fderiv]
    rfl
  let DF := LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel F x).toLinearMap hb
  let DS := LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel S.chart (F x)).toLinearMap
    S.derivative_bijective
  let L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := DF.trans DS
  have hL : (L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = (fderiv ℝ (S.chart ∘ F) x).toLinearMap := by
    rw [hfd]
    rfl
  have hdet : LinearMap.det (fderiv ℝ (S.chart ∘ F) x).toLinearMap ≠ 0 := by
    rw [← hL, ← LinearEquiv.coe_det]
    exact (LinearEquiv.det L).ne_zero
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := by simp
  have h1 := Orientation.map_eq_iff_det_pos ThreeManifold.standardThreeOrientation L hcard
  have h2 : Orientation.map (Fin 3) L ThreeManifold.standardThreeOrientation =
      Orientation.map (Fin 3) DS (Orientation.map (Fin 3) DF ThreeManifold.standardThreeOrientation) :=
    DifferentialGeometry.orientation_map_trans DF DS _
  have h3 : Orientation.map (Fin 3) DS (o.orientation (F x)) = ThreeManifold.standardThreeOrientation :=
    S.positive
  have he := embeddingOrientationParity_eq_of_differentiableAt (d := 2)
    (hF.isOpen_inter_preimage hU S.chart.open_source)
    (S.chart.continuousOn.comp (hF.mono inter_subset_left) fun _ hz => hz.2)
    (S.chart.injOn.comp (hFi.mono inter_subset_left) fun _ hz => hz.2)
    ⟨x, x.2, S.center_mem⟩ hdiff hdet
  have key : 0 < LinearMap.det (fderiv ℝ (S.chart ∘ F) x).toLinearMap ↔
      Orientation.map (Fin 3) DF ThreeManifold.standardThreeOrientation = o.orientation (F x) := by
    rw [← hL, ← h1, h2]
    exact (Eq.congr_right h3.symm).trans (Orientation.map (Fin 3) DS).injective.eq_iff
  exact (Eq.congr_left he).trans ((ite_zero_one_eq_zero_iff _).trans key)

end Parity

end DifferentialGeometry.Topology
end
end Donor01_OrientationParity

section Donor02_SimplexParametrisation

open Set Filter Topology

namespace DifferentialGeometry.Topology.ThreeManifold.TorusCut

open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)

variable {E : Type*}

section Param

variable [AddCommGroup E] [Module ℝ E]

noncomputable def tetraLinear (q : Fin 4 → E) : ThreeSpace →ₗ[ℝ] E :=
  ∑ i : Fin 3, (EuclideanSpace.proj i : ThreeSpace →L[ℝ] ℝ).toLinearMap.smulRight
    (q i.succ - q 0)

noncomputable def tetraParam (q : Fin 4 → E) : ThreeSpace →ᵃ[ℝ] E :=
  (tetraLinear q).toAffineMap + AffineMap.const ℝ ThreeSpace (q 0)

theorem tetraParam_apply (q : Fin 4 → E) (y : ThreeSpace) :
    tetraParam q y =
      q 0 + y 0 • (q 1 - q 0) + y 1 • (q 2 - q 0) + y 2 • (q 3 - q 0) := by
  simp [tetraParam, tetraLinear, Fin.sum_univ_three]
  abel

noncomputable def stdWeights (y : ThreeSpace) : Fin 4 → ℝ :=
  ![1 - y 0 - y 1 - y 2, y 0, y 1, y 2]

omit [AddCommGroup E] [Module ℝ E] in
theorem sum_stdWeights (y : ThreeSpace) : ∑ i, stdWeights y i = 1 := by
  simp [stdWeights, Fin.sum_univ_four]
  ring

theorem tetraParam_eq_sum (q : Fin 4 → E) (y : ThreeSpace) :
    tetraParam q y = ∑ i, stdWeights y i • q i := by
  rw [tetraParam_apply]
  simp [stdWeights, Fin.sum_univ_four]
  module

theorem tetraParam_injective {q : Fin 4 → E} (hq : AffineIndependent ℝ q) :
    Function.Injective (tetraParam q) := by
  intro y z hyz
  rw [tetraParam_eq_sum, tetraParam_eq_sum] at hyz
  have key := (hq.affineCombination_eq_iff_eq (s := Finset.univ) (sum_stdWeights y)
    (sum_stdWeights z)).mp (by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_stdWeights y),
        Finset.affineCombination_eq_linear_combination _ _ _ (sum_stdWeights z)]
      exact hyz)
  ext i
  fin_cases i
  · simpa [stdWeights] using key 1 (Finset.mem_univ _)
  · simpa [stdWeights] using key 2 (Finset.mem_univ _)
  · simpa [stdWeights] using key 3 (Finset.mem_univ _)

theorem tetraParam_mem_convexHull {S : Finset E} {q : Fin 4 → E} (hq : ∀ i, q i ∈ S)
    {y : ThreeSpace} (h0 : 0 ≤ y 0) (h1 : 0 ≤ y 1) (h2 : 0 ≤ y 2)
    (hs : y 0 + y 1 + y 2 ≤ 1) : tetraParam q y ∈ convexHull ℝ (S : Set E) := by
  rw [tetraParam_eq_sum]
  refine (convex_convexHull ℝ (S : Set E)).sum_mem (fun i _ => ?_) (sum_stdWeights y)
    (fun i _ => subset_convexHull ℝ (S : Set E) (Finset.mem_coe.mpr (hq i)))
  fin_cases i <;> simp [stdWeights] <;> linarith

noncomputable def simplexParam (r : LinearOrder E) {S : Finset E} (hS : S.card = 4) :
    ThreeSpace →ᵃ[ℝ] E :=
  tetraParam fun i => S.orderEmbOfFin hS i

theorem affineIndependent_orderEmbOfFin (r : LinearOrder E) {S : Finset E} (hS : S.card = 4)
    (hindep : AffineIndependent ℝ ((↑) : S → E)) :
    AffineIndependent ℝ fun i => S.orderEmbOfFin hS i := by
  have h := hindep.comp_embedding (S.orderIsoOfFin hS).toEquiv.toEmbedding
  convert h using 1
  funext i
  simp

theorem simplexParam_injective (r : LinearOrder E) {K : Geometry.SimplicialComplex ℝ E}
    {S : Finset E} (hSK : S ∈ K.faces) (hS : S.card = 4) :
    Function.Injective (simplexParam r hS) :=
  tetraParam_injective (affineIndependent_orderEmbOfFin r hS (K.indep hSK))

end Param

def openStdSimplex3 : Set ThreeSpace :=
  {y | 0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2 ∧ y 0 + y 1 + y 2 < 1}

noncomputable def barycentre3 : ThreeSpace :=
  WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 4]

theorem barycentre3_mem_openStdSimplex3 : barycentre3 ∈ openStdSimplex3 := by
  norm_num [barycentre3, openStdSimplex3]

theorem isOpen_openStdSimplex3 : IsOpen openStdSimplex3 := by
  have h0 : Continuous fun y : ThreeSpace => y 0 := by fun_prop
  have h1 : Continuous fun y : ThreeSpace => y 1 := by fun_prop
  have h2 : Continuous fun y : ThreeSpace => y 2 := by fun_prop
  exact (isOpen_lt continuous_const h0).inter ((isOpen_lt continuous_const h1).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt ((h0.add h1).add h2) continuous_const)))

theorem convex_openStdSimplex3 : Convex ℝ openStdSimplex3 := by
  intro y hy z hz a b ha hb hab
  obtain ⟨hy0, hy1, hy2, hys⟩ := hy
  obtain ⟨hz0, hz1, hz2, hzs⟩ := hz
  simp only [openStdSimplex3, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab
    subst hab
    simp only [zero_mul, zero_add, one_mul]
    exact ⟨hz0, hz1, hz2, hzs⟩
  · refine ⟨by positivity, by positivity, by positivity, ?_⟩
    nlinarith

theorem isPreconnected_openStdSimplex3 : IsPreconnected openStdSimplex3 :=
  convex_openStdSimplex3.isPreconnected

theorem simplexParam_mapsTo [AddCommGroup E] [Module ℝ E] (r : LinearOrder E) {S : Finset E}
    (hS : S.card = 4) : MapsTo (simplexParam r hS) openStdSimplex3 (Analysis.Convex.openSimplex S) := by
  intro y hy
  obtain ⟨hy0, hy1, hy2, hys⟩ := hy
  have h : simplexParam r hS y ∈ Analysis.Convex.openSimplex (Finset.univ.image (S.orderEmbOfFin hS)) := by
    refine (PiecewiseLinear.mem_openSimplex_image_iff (S.orderEmbOfFin hS).injective.injOn).mpr
      ⟨stdWeights y, ?_, sum_stdWeights y, (tetraParam_eq_sum _ y).symm⟩
    intro i _
    fin_cases i <;> simp [stdWeights] <;> linarith
  rwa [Finset.image_orderEmbOfFin_univ S hS] at h

theorem simplexParam_mapsTo_space [AddCommGroup E] [Module ℝ E] (r : LinearOrder E)
    {K : Geometry.SimplicialComplex ℝ E} {S : Finset E} (hSK : S ∈ K.faces) (hS : S.card = 4) :
    MapsTo (simplexParam r hS) openStdSimplex3 K.space := fun _ hy =>
  K.convexHull_subset_space hSK (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull S (simplexParam_mapsTo r hS hy))

theorem continuous_simplexParam [NormedAddCommGroup E] [NormedSpace ℝ E] (r : LinearOrder E)
    {S : Finset E} (hS : S.card = 4) : Continuous (simplexParam r hS) :=
  (simplexParam r hS).continuous_of_finiteDimensional

noncomputable def detSign (A : ThreeSpace ≃ᵃ[ℝ] ThreeSpace) : ℤ :=
  if 0 < LinearMap.det (A.linear : ThreeSpace →ₗ[ℝ] ThreeSpace) then 1 else -1

section StandardMaps

private noncomputable def stdBasis3 : Module.Basis (Fin 3) ℝ ThreeSpace :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private noncomputable def affineEquivOfMatrix (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : IsUnit M.det) (c : ThreeSpace) : ThreeSpace ≃ᵃ[ℝ] ThreeSpace :=
  AffineEquiv.mk' (fun y => c + M.toLinearEquiv stdBasis3 hM y) (M.toLinearEquiv stdBasis3 hM) 0
    (by intro y; simp [add_comm])

private theorem affineEquivOfMatrix_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : IsUnit M.det)
    (c y : ThreeSpace) (i : Fin 3) :
    affineEquivOfMatrix M hM c y i = c i + ∑ j, M i j * y j := by
  change (c + M.toLinearEquiv stdBasis3 hM y) i = _
  simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq, stdBasis3, Matrix.toLin_apply,
    Matrix.mulVec, dotProduct]

private theorem det_affineEquivOfMatrix (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : IsUnit M.det)
    (c : ThreeSpace) :
    LinearMap.det ((affineEquivOfMatrix M hM c).linear : ThreeSpace →ₗ[ℝ] ThreeSpace) =
      M.det :=
  LinearMap.det_toLin stdBasis3 M

private theorem det_linear_trans (A B : ThreeSpace ≃ᵃ[ℝ] ThreeSpace) :
    LinearMap.det ((A.trans B).linear : ThreeSpace →ₗ[ℝ] ThreeSpace) =
      LinearMap.det (B.linear : ThreeSpace →ₗ[ℝ] ThreeSpace) *
        LinearMap.det (A.linear : ThreeSpace →ₗ[ℝ] ThreeSpace) := by
  change LinearMap.det ((A.linear.trans B.linear : ThreeSpace ≃ₗ[ℝ] ThreeSpace) :
    ThreeSpace →ₗ[ℝ] ThreeSpace) = _
  rw [LinearEquiv.coe_trans, LinearMap.det_comp]

private noncomputable def stdPermMatrix (p : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![-1, -1, -1; 1, 0, 0; 0, 1, 0], !![0, 0, 1; 1, 0, 0; 0, 1, 0],
    !![1, 0, 0; 0, 0, 1; 0, 1, 0], 1] p

private theorem det_stdPermMatrix (p : Fin 4) : (stdPermMatrix p).det = -(-1) ^ (p : ℕ) := by
  fin_cases p <;> norm_num [stdPermMatrix, Matrix.det_fin_three]

private theorem isUnit_det_stdPermMatrix (p : Fin 4) : IsUnit (stdPermMatrix p).det := by
  rw [det_stdPermMatrix]
  exact isUnit_iff_ne_zero.mpr (by simp)

private noncomputable def stdPermOffset (p : Fin 4) : ThreeSpace :=
  ![WithLp.toLp 2 ![1, 0, 0], 0, 0, 0] p

private noncomputable def stdPerm (p : Fin 4) : ThreeSpace ≃ᵃ[ℝ] ThreeSpace :=
  affineEquivOfMatrix (stdPermMatrix p) (isUnit_det_stdPermMatrix p) (stdPermOffset p)

private theorem tetraParam_stdPerm [AddCommGroup E] [Module ℝ E] (q : Fin 4 → E) (p : Fin 4)
    (y : ThreeSpace) :
    tetraParam q (stdPerm p y) =
      q (p.succAbove 0) + y 0 • (q (p.succAbove 1) - q (p.succAbove 0)) +
        y 1 • (q (p.succAbove 2) - q (p.succAbove 0)) + y 2 • (q p - q (p.succAbove 0)) := by
  rw [tetraParam_apply]
  simp only [stdPerm, affineEquivOfMatrix_apply, Fin.sum_univ_three]
  fin_cases p <;>
    simp [stdPermMatrix, stdPermOffset, Fin.succAbove, Fin.lt_def] <;> module

private theorem detSign_stdPerm_mul (p : Fin 4) :
    detSign (stdPerm p) * (-1) ^ (p : ℕ) = -1 := by
  rw [detSign, stdPerm, det_affineEquivOfMatrix, det_stdPermMatrix]
  fin_cases p <;> norm_num

private theorem stdPerm_barycentre3 (p : Fin 4) : stdPerm p barycentre3 = barycentre3 := by
  ext i
  fin_cases p <;> fin_cases i <;>
    norm_num [stdPerm, affineEquivOfMatrix_apply, Fin.sum_univ_three, stdPermMatrix,
      stdPermOffset, barycentre3]

private noncomputable def stdRefl : ThreeSpace ≃ᵃ[ℝ] ThreeSpace :=
  affineEquivOfMatrix !![1, 0, 0; 0, 1, 0; 0, 0, -1]
    (isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_three])) 0

private theorem stdRefl_apply (y : ThreeSpace) :
    stdRefl y = WithLp.toLp 2 ![y 0, y 1, -y 2] := by
  ext i
  fin_cases i <;> simp [stdRefl, affineEquivOfMatrix_apply, Fin.sum_univ_three]

private theorem detSign_stdRefl_trans_mul (p : Fin 4) :
    detSign (stdRefl.trans (stdPerm p)) * (-1) ^ (p : ℕ) = 1 := by
  rw [detSign, det_linear_trans, stdPerm, stdRefl, det_affineEquivOfMatrix,
    det_affineEquivOfMatrix, det_stdPermMatrix]
  fin_cases p <;> norm_num [Matrix.det_fin_three]

private theorem stdRefl_trans_stdPerm_apply (p : Fin 4) :
    stdRefl.trans (stdPerm p) (WithLp.toLp 2 ![1 / 4, 1 / 4, -(1 / 4)]) = barycentre3 := by
  rw [AffineEquiv.trans_apply, stdRefl_apply, ← stdPerm_barycentre3 p]
  norm_num [barycentre3]

end StandardMaps

section Position

theorem orderEmbOfFin_position (r : LinearOrder E) {S : Finset E} {N : ℕ} (hS : S.card = N)
    {a : E} (ha : a ∈ S) : S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm ⟨a, ha⟩) = a := by
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem orderEmbOfFin_succAbove_position (r : LinearOrder E) {S T : Finset E} {n : ℕ}
    (hS : S.card = n + 1) (hT : T.card = n) {a : E} (ha : a ∈ S) (herase : S.erase a = T)
    (i : Fin n) :
    S.orderEmbOfFin hS (((S.orderIsoOfFin hS).symm ⟨a, ha⟩).succAbove i) =
      T.orderEmbOfFin hT i := by
  set p := (S.orderIsoOfFin hS).symm ⟨a, ha⟩
  have hmem (j : Fin n) : S.orderEmbOfFin hS (p.succAbove j) ∈ T := by
    rw [← herase, Finset.mem_erase]
    refine ⟨?_, Finset.orderEmbOfFin_mem S hS _⟩
    intro heq
    rw [← orderEmbOfFin_position r hS ha] at heq
    exact Fin.succAbove_ne p j ((S.orderEmbOfFin hS).injective heq)
  have h := Finset.orderEmbOfFin_unique hT hmem
    ((S.orderEmbOfFin hS).strictMono.comp (Fin.strictMono_succAbove p))
  exact congrFun h i

theorem position_eq_incidenceIndex (r : LinearOrder E) {S : Finset E} {N : ℕ}
    (hS : S.card = N) {a : E} (ha : a ∈ S) :
    (((S.orderIsoOfFin hS).symm ⟨a, ha⟩ : Fin N) : ℕ) = Homology.incidenceIndex r S a := by
  subst hS
  exact PiecewiseLinear.orderIsoOfFin_symm_eq_incidenceIndex r S ha

theorem simplexBoundaryCoefficient_eq_neg_one_pow_position (r : LinearOrder E)
    {S T : Finset E} {N : ℕ} (hS : S.card = N) {a : E} (ha : a ∈ S)
    (herase : S.erase a = T) :
    Homology.simplexBoundaryCoefficient r S T =
      (-1) ^ (((S.orderIsoOfFin hS).symm ⟨a, ha⟩ : Fin N) : ℕ) := by
  rw [← herase, Homology.simplexBoundaryCoefficient_erase r ha, position_eq_incidenceIndex r hS ha,
    Homology.incidenceSign]

private theorem simplexParam_stdPerm_position [AddCommGroup E] [Module ℝ E] (r : LinearOrder E)
    {S T : Finset E} (hS : S.card = 4) (hT : T.card = 3) {a : E} (ha : a ∈ S)
    (herase : S.erase a = T) (y : ThreeSpace) :
    simplexParam r hS (stdPerm ((S.orderIsoOfFin hS).symm ⟨a, ha⟩) y) =
      T.orderEmbOfFin hT 0 + y 0 • (T.orderEmbOfFin hT 1 - T.orderEmbOfFin hT 0) +
        y 1 • (T.orderEmbOfFin hT 2 - T.orderEmbOfFin hT 0) +
          y 2 • (a - T.orderEmbOfFin hT 0) := by
  rw [simplexParam, tetraParam_stdPerm]
  simp only [orderEmbOfFin_succAbove_position r hS hT ha herase, orderEmbOfFin_position r hS ha]

end Position

theorem exists_bipyramid [NormedAddCommGroup E] [NormedSpace ℝ E] (r : LinearOrder E)
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] {T S S' : Finset E}
    (hT : T ∈ K.faces) (hTc : T.card = 3) (hS : S ∈ PiecewiseLinear.faceCofaces K T 4)
    (hS' : S' ∈ PiecewiseLinear.faceCofaces K T 4) (hne : S ≠ S') :
    ∃ (W : Set ThreeSpace) (Φ : ThreeSpace → E) (A A' : ThreeSpace ≃ᵃ[ℝ] ThreeSpace)
      (y y' : ThreeSpace), IsOpen W ∧ IsPreconnected W ∧ ContinuousOn Φ W ∧ InjOn Φ W ∧
      MapsTo Φ W K.space ∧ y ∈ W ∧ y' ∈ W ∧ A y ∈ openStdSimplex3 ∧
      A' y' ∈ openStdSimplex3 ∧
      Φ =ᶠ[𝓝 y] simplexParam r ((PiecewiseLinear.mem_faceCofaces K).mp hS).2.1 ∘ A ∧
      Φ =ᶠ[𝓝 y'] simplexParam r ((PiecewiseLinear.mem_faceCofaces K).mp hS').2.1 ∘ A' ∧
      detSign A * Homology.simplexBoundaryCoefficient r S T +
        detSign A' * Homology.simplexBoundaryCoefficient r S' T = 0 := by
  obtain ⟨hSK, hS4, hTS⟩ := (PiecewiseLinear.mem_faceCofaces K).mp hS
  obtain ⟨hS'K, hS'4, hTS'⟩ := (PiecewiseLinear.mem_faceCofaces K).mp hS'
  obtain ⟨a, haT, haS⟩ := Finset.exists_eq_insert_iff.mpr ⟨hTS, by omega⟩
  obtain ⟨b, hbT, hbS'⟩ := Finset.exists_eq_insert_iff.mpr ⟨hTS', by omega⟩
  have ha : a ∈ S := haS ▸ Finset.mem_insert_self a T
  have hb : b ∈ S' := hbS' ▸ Finset.mem_insert_self b T
  have hab : a ≠ b := fun h => hne (haS.symm.trans (h ▸ hbS'))
  have haErase : S.erase a = T := haS ▸ Finset.erase_insert haT
  have hbErase : S'.erase b = T := hbS' ▸ Finset.erase_insert hbT
  have hup := simplexParam_stdPerm_position r hS4 hTc ha haErase
  have hdown := simplexParam_stdPerm_position r hS'4 hTc hb hbErase
  have hcS := simplexBoundaryCoefficient_eq_neg_one_pow_position r hS4 ha haErase
  have hcS' := simplexBoundaryCoefficient_eq_neg_one_pow_position r hS'4 hb hbErase
  set t := T.orderEmbOfFin hTc with ht
  set p := (S.orderIsoOfFin hS4).symm ⟨a, ha⟩ with hp
  set p' := (S'.orderIsoOfFin hS'4).symm ⟨b, hb⟩ with hp'
  set Φ : ThreeSpace → E := fun y => t 0 + y 0 • (t 1 - t 0) + y 1 • (t 2 - t 0) +
    max (y 2) 0 • (a - t 0) + max (-y 2) 0 • (b - t 0) with hΦ
  have hΦup (y : ThreeSpace) (hy : 0 ≤ y 2) : Φ y = simplexParam r hS4 (stdPerm p y) := by
    rw [hup]
    simp only [hΦ, max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), zero_smul, add_zero]
  have hΦdown (y : ThreeSpace) (hy : y 2 ≤ 0) :
      Φ y = simplexParam r hS'4 ((stdRefl.trans (stdPerm p')) y) := by
    rw [AffineEquiv.trans_apply, hdown, stdRefl_apply]
    simp only [hΦ, max_eq_right hy, max_eq_left (neg_nonneg.mpr hy), zero_smul, add_zero]
    simp
  have hcont : Continuous Φ := by
    simp only [hΦ]
    fun_prop
  let x := T.centroid ℝ id
  have hx : x ∈ Analysis.Convex.openSimplex T := PiecewiseLinear.centroid_mem_openSimplex_of_mem_faces K T hT
  obtain ⟨ℓ, hℓT, hℓa, hℓb⟩ := PiecewiseLinear.exists_linearMap_separating_cofaces K hx haT hbT hab
    (by convert hSK; ext z; simp [← haS]) (by convert hS'K; ext z; simp [← hbS'])
  have hℓt (i : Fin 3) : ℓ (t i) = ℓ x := by
    have hy : t i ∈ affineSpan ℝ (T : Set E) :=
      mem_affineSpan ℝ (Finset.orderEmbOfFin_mem T hTc i)
    have hxspan : x ∈ affineSpan ℝ (T : Set E) :=
      convexHull_subset_affineSpan (T : Set E) (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull T hx)
    have h0 : ℓ (t i - x) = 0 := by
      apply hℓT
      simpa only [direction_affineSpan, vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction hy hxspan
    rw [map_sub] at h0
    linarith
  have hℓΦ (y : ThreeSpace) :
      ℓ (Φ y) = ℓ x + max (y 2) 0 + max (-y 2) 0 * ℓ (b - x) := by
    rw [map_sub] at hℓa ⊢
    simp only [hΦ, map_add, map_smul, map_sub, hℓt, smul_eq_mul]
    linear_combination max (y 2) 0 * hℓa
  have hinj : Function.Injective Φ := by
    intro y z hyz
    have h2 : y 2 = z 2 := by
      have h := congrArg ℓ hyz
      rw [hℓΦ, hℓΦ] at h
      rcases le_total 0 (y 2) with hy | hy <;> rcases le_total 0 (z 2) with hz | hz
      · rw [max_eq_left hy, max_eq_left hz, max_eq_right (neg_nonpos.mpr hy),
          max_eq_right (neg_nonpos.mpr hz)] at h
        linarith
      · rw [max_eq_left hy, max_eq_right hz, max_eq_right (neg_nonpos.mpr hy),
          max_eq_left (neg_nonneg.mpr hz)] at h
        have hzb := mul_nonneg_of_nonpos_of_nonpos hz hℓb.le
        have hy0 : y 2 = 0 := by linarith
        have hz0 : z 2 * ℓ (b - x) = 0 := by linarith
        rcases mul_eq_zero.mp hz0 with h' | h'
        · rw [hy0, h']
        · linarith
      · rw [max_eq_right hy, max_eq_left hz, max_eq_left (neg_nonneg.mpr hy),
          max_eq_right (neg_nonpos.mpr hz)] at h
        have hyb := mul_nonneg_of_nonpos_of_nonpos hy hℓb.le
        have hz0 : z 2 = 0 := by linarith
        have hy0 : y 2 * ℓ (b - x) = 0 := by linarith
        rcases mul_eq_zero.mp hy0 with h' | h'
        · rw [hz0, h']
        · linarith
      · rw [max_eq_right hy, max_eq_right hz, max_eq_left (neg_nonneg.mpr hy),
          max_eq_left (neg_nonneg.mpr hz)] at h
        have h' : (z 2 - y 2) * ℓ (b - x) = 0 := by linarith
        rcases mul_eq_zero.mp h' with h'' | h''
        · linarith
        · linarith
    rcases le_total 0 (y 2) with hy | hy
    · rw [hΦup y hy, hΦup z (h2 ▸ hy)] at hyz
      exact (stdPerm p).injective (simplexParam_injective r hSK hS4 hyz)
    · rw [hΦdown y hy, hΦdown z (h2 ▸ hy)] at hyz
      exact (stdRefl.trans (stdPerm p')).injective (simplexParam_injective r hS'K hS'4 hyz)
  let W : Set ThreeSpace :=
    (EuclideanSpace.proj (0 : Fin 3) : ThreeSpace →L[ℝ] ℝ) ⁻¹' Ioo 0 (1 / 3) ∩
      ((EuclideanSpace.proj (1 : Fin 3) : ThreeSpace →L[ℝ] ℝ) ⁻¹' Ioo 0 (1 / 3) ∩
        (EuclideanSpace.proj (2 : Fin 3) : ThreeSpace →L[ℝ] ℝ) ⁻¹' Ioo (-(1 / 3)) (1 / 3))
  have hWmem (y : ThreeSpace) : y ∈ W ↔
      (0 < y 0 ∧ y 0 < 1 / 3) ∧ (0 < y 1 ∧ y 1 < 1 / 3) ∧ (-(1 / 3) < y 2 ∧ y 2 < 1 / 3) := by
    simp [W]
  have hWopen : IsOpen W :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj _).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj _).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj _).continuous))
  have hWconvex : Convex ℝ W :=
    ((convex_Ioo _ _).linear_preimage
      (EuclideanSpace.proj _ : ThreeSpace →L[ℝ] ℝ).toLinearMap).inter
      (((convex_Ioo _ _).linear_preimage
        (EuclideanSpace.proj _ : ThreeSpace →L[ℝ] ℝ).toLinearMap).inter
        ((convex_Ioo _ _).linear_preimage
          (EuclideanSpace.proj _ : ThreeSpace →L[ℝ] ℝ).toLinearMap))
  have hmaps : MapsTo Φ W K.space := by
    intro y hy
    obtain ⟨⟨hy0, hy0'⟩, ⟨hy1, hy1'⟩, ⟨hy2, hy2'⟩⟩ := (hWmem y).mp hy
    have htS (i : Fin 3) : t i ∈ T := Finset.orderEmbOfFin_mem T hTc i
    rcases le_total 0 (y 2) with h | h
    · have heq : Φ y = tetraParam ![t 0, t 1, t 2, a] y := by
        rw [tetraParam_apply]
        simp [hΦ, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      rw [heq]
      refine K.convexHull_subset_space hSK
        (tetraParam_mem_convexHull (fun i => ?_) hy0.le hy1.le h (by linarith))
      fin_cases i
      · exact hTS (htS 0)
      · exact hTS (htS 1)
      · exact hTS (htS 2)
      · exact ha
    · have heq : Φ y = tetraParam ![t 0, t 1, t 2, b] (stdRefl y) := by
        rw [tetraParam_apply, stdRefl_apply]
        simp [hΦ, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      rw [heq]
      refine K.convexHull_subset_space hS'K
        (tetraParam_mem_convexHull (fun i => ?_) ?_ ?_ ?_ ?_)
      · fin_cases i
        · exact hTS' (htS 0)
        · exact hTS' (htS 1)
        · exact hTS' (htS 2)
        · exact hb
      all_goals simp [stdRefl_apply]
      all_goals linarith
  have hUp : IsOpen {z : ThreeSpace | 0 < z 2} := isOpen_lt continuous_const (by fun_prop)
  have hUdown : IsOpen {z : ThreeSpace | z 2 < 0} := isOpen_lt (by fun_prop) continuous_const
  refine ⟨W, Φ, stdPerm p, stdRefl.trans (stdPerm p'), barycentre3,
    WithLp.toLp 2 ![1 / 4, 1 / 4, -(1 / 4)], hWopen, hWconvex.isPreconnected,
    hcont.continuousOn, hinj.injOn, hmaps, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hWmem]
    norm_num [barycentre3]
  · rw [hWmem]
    norm_num
  · rw [stdPerm_barycentre3]
    exact barycentre3_mem_openStdSimplex3
  · rw [stdRefl_trans_stdPerm_apply]
    exact barycentre3_mem_openStdSimplex3
  · refine Filter.eventuallyEq_of_mem (hUp.mem_nhds ?_) fun z hz => hΦup z (le_of_lt hz)
    norm_num [barycentre3]
  · refine Filter.eventuallyEq_of_mem (hUdown.mem_nhds ?_) fun z hz => hΦdown z (le_of_lt hz)
    norm_num
  · rw [hcS, hcS']
    have h1 := detSign_stdPerm_mul p
    have h2 := detSign_stdRefl_trans_mul p'
    linarith

end DifferentialGeometry.Topology.ThreeManifold.TorusCut
end Donor02_SimplexParametrisation

section Donor03_TriangulationOrientable

open Set Filter Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M]

noncomputable def spaceLift {K : Geometry.SimplicialComplex ℝ E} (h : K.space ≃ₜ M)
    (g : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → E) (y₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hy₀ : g y₀ ∈ K.space) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → M := by
  classical
  exact fun y => if hy : g y ∈ K.space then h ⟨g y, hy⟩ else h ⟨g y₀, hy₀⟩

theorem spaceLift_of_mem {K : Geometry.SimplicialComplex ℝ E} (h : K.space ≃ₜ M)
    {g : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → E} {y₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hy₀ : g y₀ ∈ K.space) {y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hy : g y ∈ K.space) : spaceLift h g y₀ hy₀ y = h ⟨g y, hy⟩ :=
  dite_eq_left hy

theorem continuousOn_spaceLift {K : Geometry.SimplicialComplex ℝ E} (h : K.space ≃ₜ M)
    {g : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → E} {y₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hy₀ : g y₀ ∈ K.space) {U : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hg : ContinuousOn g U) (hm : MapsTo g U K.space) :
    ContinuousOn (spaceLift h g y₀ hy₀) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : U.domRestrict (spaceLift h g y₀ hy₀) = h ∘ fun y : U => ⟨g y, hm y.2⟩ := by
    funext y
    exact spaceLift_of_mem h hy₀ (hm y.2)
  rw [heq]
  exact h.continuous.comp ((continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _)

theorem injOn_spaceLift {K : Geometry.SimplicialComplex ℝ E} (h : K.space ≃ₜ M)
    {g : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → E} {y₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hy₀ : g y₀ ∈ K.space) {U : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hg : InjOn g U) (hm : MapsTo g U K.space) :
    InjOn (spaceLift h g y₀ hy₀) U := by
  intro y hy z hz hyz
  rw [spaceLift_of_mem h hy₀ (hm hy), spaceLift_of_mem h hy₀ (hm hz)] at hyz
  exact hg hy hz (congrArg Subtype.val (h.injective hyz))

end Lift

def parSign (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem parSign_add (a b : ZMod 2) : parSign (a + b) = parSign a * parSign b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem parSign_mul_self (a : ZMod 2) : parSign a * parSign a = 1 := by
  fin_cases a <;> rfl

theorem parSign_eq_one_or_neg_one (a : ZMod 2) : parSign a = 1 ∨ parSign a = -1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem detSign_eq_parSign (A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ᵃ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    ThreeManifold.TorusCut.detSign A =
      parSign (if 0 < LinearMap.det (A.linear : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) then 0 else 1) := by
  unfold ThreeManifold.TorusCut.detSign
  split_ifs <;> rfl

section Sign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]

noncomputable def simplexParity (o : TangentOrientationSection M)
    {K : Geometry.SimplicialComplex ℝ E} (h : K.space ≃ₜ M) (r : LinearOrder E) {S : Finset E}
    (hSK : S ∈ K.faces) (hS : S.card = 4) (y : ThreeManifold.TorusCut.openStdSimplex3) : ZMod 2 :=
  orientedParity o ThreeManifold.TorusCut.isOpen_openStdSimplex3
    (continuousOn_spaceLift h (ThreeManifold.TorusCut.simplexParam_mapsTo_space r hSK hS ThreeManifold.TorusCut.barycentre3_mem_openStdSimplex3)
      (ThreeManifold.TorusCut.continuous_simplexParam r hS).continuousOn (ThreeManifold.TorusCut.simplexParam_mapsTo_space r hSK hS))
    (injOn_spaceLift h (ThreeManifold.TorusCut.simplexParam_mapsTo_space r hSK hS ThreeManifold.TorusCut.barycentre3_mem_openStdSimplex3)
      (ThreeManifold.TorusCut.simplexParam_injective r hSK hS).injOn (ThreeManifold.TorusCut.simplexParam_mapsTo_space r hSK hS)) y

noncomputable def simplexSign (o : TangentOrientationSection M)
    {K : Geometry.SimplicialComplex ℝ E} (h : K.space ≃ₜ M) (r : LinearOrder E)
    (S : Finset E) : ℤ := by
  classical
  exact if hS : S ∈ K.faces ∧ S.card = 4 then
    parSign (simplexParity o h r hS.1 hS.2 ⟨ThreeManifold.TorusCut.barycentre3, ThreeManifold.TorusCut.barycentre3_mem_openStdSimplex3⟩)
  else 0

theorem simplexSign_eq_at (o : TangentOrientationSection M)
    {K : Geometry.SimplicialComplex ℝ E} (h : K.space ≃ₜ M) (r : LinearOrder E)
    {S : Finset E} (hSK : S ∈ K.faces) (hS : S.card = 4) {y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hy : y ∈ ThreeManifold.TorusCut.openStdSimplex3) :
    simplexSign o h r S = parSign (simplexParity o h r hSK hS ⟨y, hy⟩) := by
  rw [simplexSign, dite_eq_left ⟨hSK, hS⟩]
  exact congrArg parSign
    (orientedParity_eq_of_isPreconnected (o := o) ThreeManifold.TorusCut.isOpen_openStdSimplex3 _ _
      ThreeManifold.TorusCut.isPreconnected_openStdSimplex3 subset_rfl ThreeManifold.TorusCut.barycentre3_mem_openStdSimplex3 hy)

end Sign

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ThreeManifold.TorusCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def _root_.DifferentialGeometry.Topology.PiecewiseLinear.CoherentOrientation.ofPairCancel (r : LinearOrder E)
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] {n : ℕ}
    (hK : PiecewiseLinear.IsCombinatorialManifold (n + 1) K) (σ : Finset E → ℤ)
    (htop : ∀ s ∈ K.faces, s.card = n + 2 → σ s = 1 ∨ σ s = -1)
    (hpair : ∀ t s s', t ∈ K.faces → t.card = n + 1 → s ∈ PiecewiseLinear.faceCofaces K t (n + 2) →
      s' ∈ PiecewiseLinear.faceCofaces K t (n + 2) → s ≠ s' →
        σ s * Homology.simplexBoundaryCoefficient r s t + σ s' * Homology.simplexBoundaryCoefficient r s' t = 0) :
    PiecewiseLinear.CoherentOrientation (n + 1) K where
  vertexOrder := r
  sign := σ
  sign_top := htop
  coherent := by
    intro f hf hfcard _
    obtain ⟨s, t, hst, hcofaces⟩ :=
      Finset.card_eq_two.mp (hK.card_faceCofaces_eq_two K hf hfcard)
    have hsco : s ∈ PiecewiseLinear.faceCofaces K f (n + 2) := by
      rw [hcofaces]
      exact Finset.mem_insert_self s {t}
    have htco : t ∈ PiecewiseLinear.faceCofaces K f (n + 2) := by
      rw [hcofaces]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self t)
    rw [PiecewiseLinear.orientedBoundary_eq_sum_faceCofaces, hcofaces]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, hst,
      not_false_eq_true]
    exact hpair f s t hf hfcard hsco htco hst

theorem isOrientable_of_pairCancel (r : LinearOrder E) {K : Geometry.SimplicialComplex ℝ E}
    [Finite K.faces] {n : ℕ} (hK : PiecewiseLinear.IsCombinatorialManifold (n + 1) K) (σ : Finset E → ℤ)
    (htop : ∀ s ∈ K.faces, s.card = n + 2 → σ s = 1 ∨ σ s = -1)
    (hpair : ∀ t s s', t ∈ K.faces → t.card = n + 1 → s ∈ PiecewiseLinear.faceCofaces K t (n + 2) →
      s' ∈ PiecewiseLinear.faceCofaces K t (n + 2) → s ≠ s' →
        σ s * Homology.simplexBoundaryCoefficient r s t + σ s' * Homology.simplexBoundaryCoefficient r s' t = 0) :
    PiecewiseLinear.IsOrientable (n + 1) K :=
  ⟨PiecewiseLinear.CoherentOrientation.ofPairCancel r hK σ htop hpair⟩

end DifferentialGeometry.Topology.ThreeManifold.TorusCut

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]

private theorem parSign_pair_cancel {a a' b b' : ZMod 2} {c c' d d' σ σ' : ℤ}
    (hpar : a + b = a' + b') (hσ : σ = parSign a) (hσ' : σ' = parSign a')
    (hd : d = parSign b) (hd' : d' = parSign b') (hcoeff : d * c + d' * c' = 0) :
    σ * c + σ' * c' = 0 := by
  have ha : parSign a = parSign (a + b) * parSign b := by
    rw [parSign_add, mul_assoc, parSign_mul_self, mul_one]
  have ha' : parSign a' = parSign (a' + b') * parSign b' := by
    rw [parSign_add, mul_assoc, parSign_mul_self, mul_one]
  rw [hσ, hσ', ha, ha', hpar, mul_assoc, mul_assoc, ← mul_add, ← hd, ← hd', hcoeff,
    mul_zero]

private theorem simplexParity_eq_of_eventuallyEq_affine (o : TangentOrientationSection M)
    {K : Geometry.SimplicialComplex ℝ E} (h : K.space ≃ₜ M) (r : LinearOrder E)
    {S : Finset E} (hSK : S ∈ K.faces) (hS4 : S.card = 4)
    {W : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} {Φ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → E} {y₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hWo : IsOpen W) (hΦc : ContinuousOn Φ W) (hΦi : InjOn Φ W)
    (hΦm : MapsTo Φ W K.space) (hy₀ : y₀ ∈ W)
    (B : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ᵃ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) {z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hz : z ∈ W)
    (hBz : B z ∈ ThreeManifold.TorusCut.openStdSimplex3) (hevz : Φ =ᶠ[𝓝 z] ThreeManifold.TorusCut.simplexParam r hS4 ∘ B) :
    orientedParity o hWo (continuousOn_spaceLift h (hΦm hy₀) hΦc hΦm)
        (injOn_spaceLift h (hΦm hy₀) hΦi hΦm) ⟨z, hz⟩ =
      simplexParity o h r hSK hS4 ⟨B z, hBz⟩ +
        if 0 < LinearMap.det (B.linear : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) then 0 else 1 := by
  have hyb := ThreeManifold.TorusCut.simplexParam_mapsTo_space r hSK hS4 ThreeManifold.TorusCut.barycentre3_mem_openStdSimplex3
  have hFc := continuousOn_spaceLift h hyb (ThreeManifold.TorusCut.continuous_simplexParam r hS4).continuousOn
    (ThreeManifold.TorusCut.simplexParam_mapsTo_space r hSK hS4)
  have hFi := injOn_spaceLift h hyb (ThreeManifold.TorusCut.simplexParam_injective r hSK hS4).injOn
    (ThreeManifold.TorusCut.simplexParam_mapsTo_space r hSK hS4)
  have hBc : Continuous B := B.continuous_of_finiteDimensional
  have hVo : IsOpen (B ⁻¹' ThreeManifold.TorusCut.openStdSimplex3) := ThreeManifold.TorusCut.isOpen_openStdSimplex3.preimage hBc
  have hm : MapsTo B (B ⁻¹' ThreeManifold.TorusCut.openStdSimplex3) ThreeManifold.TorusCut.openStdSimplex3 := fun _ hw => hw
  have hHc := hFc.comp hBc.continuousOn hm
  have hHi := hFi.comp B.injective.injOn hm
  have hcongr : spaceLift h Φ y₀ (hΦm hy₀) =ᶠ[𝓝 z]
      spaceLift h (ThreeManifold.TorusCut.simplexParam r hS4) ThreeManifold.TorusCut.barycentre3 hyb ∘ B := by
    filter_upwards [hevz, hWo.mem_nhds hz, hVo.mem_nhds hBz] with w hw hwW hwV
    exact (spaceLift_of_mem h (hΦm hy₀) (hΦm hwW)).trans
      ((congrArg h (Subtype.ext hw)).trans
        (spaceLift_of_mem h hyb (ThreeManifold.TorusCut.simplexParam_mapsTo_space r hSK hS4 hwV)).symm)
  have hGc := continuousOn_spaceLift h (hΦm hy₀) hΦc hΦm
  have hGi := injOn_spaceLift h (hΦm hy₀) hΦi hΦm
  change orientedParity o hWo hGc hGi ⟨z, hz⟩ =
    orientedParity o ThreeManifold.TorusCut.isOpen_openStdSimplex3 hFc hFi ⟨B z, hBz⟩ +
      if 0 < LinearMap.det (B.linear : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) then 0 else 1
  exact (orientedParity_congr hWo hGc hGi hVo hHc hHi hz hBz hcongr).trans
    (orientedParity_comp_affineEquiv ThreeManifold.TorusCut.isOpen_openStdSimplex3 hFc hFi B hVo hHc hHi hm
      ⟨z, hBz⟩)

theorem simplexSign_pair_cancel (o : TangentOrientationSection M)
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] (h : K.space ≃ₜ M)
    (r : LinearOrder E) {t s s' : Finset E} (ht : t ∈ K.faces) (htc : t.card = 3)
    (hs : s ∈ faceCofaces K t 4) (hs' : s' ∈ faceCofaces K t 4) (hne : s ≠ s') :
    simplexSign o h r s * Homology.simplexBoundaryCoefficient r s t +
      simplexSign o h r s' * Homology.simplexBoundaryCoefficient r s' t = 0 := by
  obtain ⟨W, Φ, A, A', y, y', hWo, hWc, hΦc, hΦi, hΦm, hy, hy', hAy, hAy', hev, hev', hsign⟩ :=
    ThreeManifold.TorusCut.exists_bipyramid r ht htc hs hs' hne
  obtain ⟨hsK, hs4, -⟩ := (mem_faceCofaces K).mp hs
  obtain ⟨hs'K, hs'4, -⟩ := (mem_faceCofaces K).mp hs'
  have hGc := continuousOn_spaceLift h (hΦm hy) hΦc hΦm
  have hGi := injOn_spaceLift h (hΦm hy) hΦi hΦm
  have hconst :
      simplexParity o h r hsK hs4 ⟨A y, hAy⟩ +
          (if 0 < LinearMap.det (A.linear : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) then 0 else 1) =
        simplexParity o h r hs'K hs'4 ⟨A' y', hAy'⟩ +
          (if 0 < LinearMap.det (A'.linear : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) then 0 else 1) :=
    (simplexParity_eq_of_eventuallyEq_affine o h r hsK hs4 hWo hΦc hΦi hΦm hy
      A hy hAy hev).symm.trans
      ((orientedParity_eq_of_isPreconnected (o := o) hWo hGc hGi hWc subset_rfl hy hy').trans
        (simplexParity_eq_of_eventuallyEq_affine o h r hs'K hs'4 hWo hΦc hΦi hΦm hy
          A' hy' hAy' hev'))
  exact parSign_pair_cancel hconst (simplexSign_eq_at o h r hsK hs4 hAy)
    (simplexSign_eq_at o h r hs'K hs'4 hAy') (detSign_eq_parSign A) (detSign_eq_parSign A')
    hsign

theorem isOrientable_of_homeomorph_tangentOrientation [FiniteDimensional ℝ E]
    (o : TangentOrientationSection M) {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold 3 K) (h : K.space ≃ₜ M) : IsOrientable 3 K := by
  classical
  let r : LinearOrder E := linearOrderOfSTO WellOrderingRel
  refine ThreeManifold.TorusCut.isOrientable_of_pairCancel (n := 2) r hK (simplexSign o h r) ?_ ?_
  · intro s hs hscard
    rw [simplexSign, dite_eq_left ⟨hs, hscard⟩]
    exact parSign_eq_one_or_neg_one _
  · intro t s s' ht htc hs hs' hne
    exact simplexSign_pair_cancel o h r ht htc hs hs' hne

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology

universe u

theorem isTriangulationOrientable_carrier (P : ConnectedClosedOrientedManifold.{u} 3) :
    IsTriangulationOrientable P.Carrier := by
  intro N K _ hK ⟨h⟩
  exact isOrientable_of_homeomorph_tangentOrientation
    (DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection.ofManifoldOrientation
      P.orientation) hK h

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ThreeManifold
namespace Smooth

open DifferentialGeometry.Topology DifferentialGeometry.Topology

universe u

variable {C : CompactCarrier.{u}} {G : TorusGluing C}

theorem incompressible_iff_isCompressingDisk (A : Smooth G)
    {P : ConnectedClosedOrientedManifold.{u} 3} (r : A.Reconstruction P) :
    A.Incompressible r ↔ ∀ i d, ¬ IsCompressingDisk (A.torusInPrime r i) d :=
  A.incompressible_iff_of_isTriangulationOrientable r (isTriangulationOrientable_carrier P)

end Smooth
end DifferentialGeometry.Topology.ThreeManifold
end Donor03_TriangulationOrientable

section Donor04_LoopCutBoundary

open Set Topology DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology.ThreeManifold.TorusCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isClosed_component_and_rest (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (x : E) :
    IsClosed (connectedComponentIn L.space x) ∧
      IsClosed (L.space \ connectedComponentIn L.space x) := by
  have hLc : IsClosed L.space := (isPolyhedron_space L).isClosed
  constructor
  · by_cases hx : x ∈ L.space
    · have hc : IsPreconnected (closure (connectedComponentIn L.space x)) :=
        isPreconnected_connectedComponentIn.closure
      have := hc.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset _ _) hLc)
      exact closure_subset_iff_isClosed.mp (by
        rw [← connectedComponentIn_eq (this (subset_closure (mem_connectedComponentIn hx)))] at this
        exact this |>.trans (by rw [connectedComponentIn_eq (mem_connectedComponentIn hx)]))
    · rw [connectedComponentIn_eq_empty hx]; exact isClosed_empty
  · let := locallyConnectedSpace_space L
    have hopen := isOpen_preimage_connectedComponentIn_sdiff (N := L.space) (S := ∅)
      isClosed_empty x
    simp only [sdiff_empty] at hopen
    have hcl : IsClosed (((↑) : L.space → E) '' (((↑) : L.space → E) ⁻¹'
        connectedComponentIn L.space x)ᶜ) :=
      hLc.isClosedEmbedding_subtypeVal.isClosedMap _ hopen.isClosed_compl
    convert hcl using 1
    ext y
    simp only [mem_sdiff, mem_image, mem_compl_iff, mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨hy, hyc⟩; exact ⟨hy, hyc⟩
    · rintro ⟨hy, hyc⟩; exact ⟨hy, hyc⟩

open Classical in
theorem exists_boundary_component_of_oneSided
    {K L R : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces] [Finite R.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hB : Disjoint L.space (boundaryComplex 3 K).space)
    (hRK : R.space ⊆ K.space)
    (hopen : ∀ x ∈ R.space \ L.space, R.space ∈ 𝓝[K.space] x)
    (hdense : ∀ p ∈ L.space ∩ R.space, p ∈ closure (R.space \ L.space))
    (hone : ∀ p ∈ L.space ∩ R.space, p ∈ closure (K.space \ R.space))
    {x : E} (hxL : x ∈ L.space) (hxR : x ∈ R.space) :
    connectedComponentIn L.space x ⊆ R.space ∧
    ∃ c : ConnectedComponents (boundaryComplex 3 R).space,
      (connectedComponentComplex (boundaryComplex 3 R) c).space = connectedComponentIn L.space x := by
  have hRc : IsClosed R.space := (isPolyhedron_space R).isClosed
  have hLc : IsClosed L.space := (isPolyhedron_space L).isClosed
  obtain ⟨-, hbd⟩ := isCombinatorialManifoldWithBoundary_of_oneSided hK hL hLK hB hRK
    hopen hdense hone
  set T := connectedComponentIn L.space x with hTdef
  obtain ⟨hTc, hrestc⟩ := isClosed_component_and_rest L x
  have hTL : T ⊆ L.space := connectedComponentIn_subset _ _
  have hTconn : IsConnected T := isConnected_connectedComponentIn_iff.mpr hxL
  have hLRopen : ∀ p ∈ L.space ∩ R.space, L.space ∩ R.space ∈ 𝓝[L.space] p := by
    intro p hp
    obtain ⟨C, D, -, -, hsub, -, -, -, -, N, hN, hNC⟩ :=
      exists_isPLBall_pair_of_oneSided hK hL hLK hB hRK hopen hdense hone hp
    have hN' : N ∈ 𝓝[L.space] p := nhdsWithin_mono p hLK hN
    refine Filter.mem_of_superset (Filter.inter_mem hN' self_mem_nhdsWithin) ?_
    rintro z ⟨hzN, hzL⟩
    exact ⟨hzL, hsub (hNC ⟨hzL, hzN⟩)⟩
  have hTR : T ⊆ R.space := by
    have h := subset_or_disjoint_of_closed_mem_nhdsWithin (K := L.space) (L := ∅) (R := L.space ∩ R.space)
      (hLc.inter hRc) (fun y hy => hLRopen y hy.1) hTconn.isPreconnected hTL
      (disjoint_empty _)
    rcases h with h | h
    · exact fun y hy => (h hy).2
    · exact (disjoint_left.mp h (mem_connectedComponentIn hxL) ⟨hxL, hxR⟩).elim
  refine ⟨hTR, ?_⟩
  refine exists_connectedComponentComplex_space_eq_of_closed_partition (boundaryComplex 3 R)
    hTc (T := ((L.space \ T) ∩ R.space) ∪ (R.space ∩ (boundaryComplex 3 K).space))
    ((hrestc.inter hRc).union (hRc.inter (isPolyhedron_space (boundaryComplex 3 K)).isClosed))
    hTconn ?_ ?_
  · refine disjoint_union_right.mpr ⟨?_, ?_⟩
    · exact disjoint_left.mpr fun y hy hy' => hy'.1.2 hy
    · exact disjoint_left.mpr fun y hy hy' => disjoint_left.mp hB (hTL hy) hy'.2
  · rw [hbd]
    ext y
    constructor
    · rintro (⟨hyL, hyR⟩ | h)
      · by_cases hyT : y ∈ T
        · exact Or.inl hyT
        · exact Or.inr (Or.inl ⟨⟨hyL, hyT⟩, hyR⟩)
      · exact Or.inr (Or.inr h)
    · rintro (hyT | ⟨⟨hyL, -⟩, hyR⟩ | h)
      · exact Or.inl ⟨hTL hyT, hTR hyT⟩
      · exact Or.inl ⟨hyL, hyR⟩
      · exact Or.inr h

end DifferentialGeometry.Topology.ThreeManifold.TorusCut
end Donor04_LoopCutBoundary

section Donor05_LoopCutTransport

open Set Topology DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology.ThreeManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_cut_manifold_of_side {X : Type*} [TopologicalSpace X]
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (h : K.space ≃ₜ X) (hK : IsCombinatorialManifold 3 K) (hL : IsCombinatorialManifold 2 L)
    {Y W : Set X} (hLY : L.space = ((↑) : K.space → E) '' (h ⁻¹' Y))
    (hWc : IsClosed W) (hfront : W \ Y ⊆ interior W)
    (hdense : Y ∩ W ⊆ closure (W \ Y)) (hone : Y ∩ W ⊆ closure Wᶜ) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hfin : R.faces.Finite),
      letI := hfin.to_subtype
      R.space = ((↑) : K.space → E) '' (h ⁻¹' W) ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      (boundaryComplex 3 R).space = ((↑) : K.space → E) '' (h ⁻¹' (Y ∩ W)) ∧
      (IsOrientable 3 K → IsOrientable 3 R) ∧
      ∀ x ∈ R.space ∩ L.space, ∃ c : ConnectedComponents (boundaryComplex 3 R).space,
        (connectedComponentComplex (boundaryComplex 3 R) c).space =
          connectedComponentIn L.space x := by
  set V : K.space → E := ((↑) : K.space → E) with hV
  have hVe : Topology.IsClosedEmbedding V := (isPolyhedron_space K).isClosed.isClosedEmbedding_subtypeVal
  have hKw := hK.isCombinatorialManifoldWithBoundary
  have hB0 : (boundaryComplex 3 K).space = ∅ := by
    change (⋃ t ∈ (boundaryComplex 3 K).faces, convexHull ℝ (t : Set E)) = ∅
    rw [hK.boundaryComplex_faces_eq_empty K]; simp
  have hLK : L.space ⊆ K.space := by
    rw [hLY]; rintro _ ⟨k, -, rfl⟩; exact k.2
  have hB : Disjoint L.space (boundaryComplex 3 K).space := by rw [hB0]; exact disjoint_empty _
  set W' : Set E := V '' (h ⁻¹' W) with hW'
  have hWK : W' ⊆ K.space := by rintro _ ⟨k, -, rfl⟩; exact k.2
  have hWc' : IsClosed W' := hVe.isClosedMap _ (hWc.preimage h.continuous)
  have hLset : ∀ k : K.space, V k ∈ L.space ↔ h k ∈ Y := fun k => by
    rw [hLY]; exact ⟨fun ⟨k', hk', e⟩ => (Subtype.ext e : k' = k) ▸ hk', fun hk => ⟨k, hk, rfl⟩⟩
  have hWset : ∀ k : K.space, V k ∈ W' ↔ h k ∈ W := fun k =>
    ⟨fun ⟨k', hk', e⟩ => (Subtype.ext e : k' = k) ▸ hk', fun hk => ⟨k, hk, rfl⟩⟩
  have hopen : ∀ x ∈ W' \ L.space, W' ∈ 𝓝[K.space] x := by
    rintro _ ⟨⟨k, hk, rfl⟩, hxL⟩
    have hkY : h k ∉ Y := fun hy => hxL ((hLset k).mpr hy)
    have hn : W ∈ 𝓝 (h k) := mem_interior_iff_mem_nhds.mp (hfront ⟨hk, hkY⟩)
    have hn' : h ⁻¹' W ∈ 𝓝 k := h.continuous.continuousAt hn
    have := Filter.image_mem_map (m := V) hn'
    rwa [hVe.isEmbedding.map_nhds_eq, Subtype.range_coe] at this
  have hcl : ∀ (S : Set X) (k : K.space), h k ∈ closure S → V k ∈ closure (V '' (h ⁻¹' S)) := by
    intro S k hk
    have : k ∈ closure (h ⁻¹' S) := by rw [← h.preimage_closure]; exact hk
    exact image_closure_subset_closure_image hVe.continuous ⟨k, this, rfl⟩
  have hdense' : ∀ p ∈ L.space ∩ W', p ∈ closure (W' \ L.space) := by
    rintro _ ⟨hpL, ⟨k, hk, rfl⟩⟩
    have := hcl (W \ Y) k (hdense ⟨(hLset k).mp hpL, hk⟩)
    refine closure_mono ?_ this
    rintro _ ⟨k', hk', rfl⟩
    exact ⟨⟨k', hk'.1, rfl⟩, fun hl => hk'.2 ((hLset k').mp hl)⟩
  have hone' : ∀ p ∈ L.space ∩ W', p ∈ closure (K.space \ W') := by
    rintro _ ⟨hpL, ⟨k, hk, rfl⟩⟩
    have := hcl Wᶜ k (hone ⟨(hLset k).mp hpL, hk⟩)
    refine closure_mono ?_ this
    rintro _ ⟨k', hk', rfl⟩
    exact ⟨k'.2, fun hw => hk' ((hWset k').mp hw)⟩
  obtain ⟨R, hfin, hRW, hman, hbd, horient⟩ :=
    exists_cutManifold hKw hL hLK hB hWK hWc' hopen hdense' hone'
  let _ : Finite R.faces := hfin.to_subtype
  refine ⟨R, hfin, hRW, hman, ?_, horient, ?_⟩
  · rw [hbd, hB0, inter_empty, union_empty]
    ext x
    constructor
    · rintro ⟨hxL, ⟨k, hk, rfl⟩⟩
      exact ⟨k, ⟨(hLset k).mp hxL, hk⟩, rfl⟩
    · rintro ⟨k, ⟨hy, hw⟩, rfl⟩
      exact ⟨(hLset k).mpr hy, k, hw, rfl⟩
  · intro x hx
    exact (TorusCut.exists_boundary_component_of_oneSided hKw hL hLK hB
      (hRW ▸ hWK) (hRW ▸ hopen) (hRW ▸ hdense') (hRW ▸ hone') hx.2 hx.1).2

theorem sideHyps_of_bicollar {X : Type*} [TopologicalSpace X] {ι : Type*}
    {T : Type*} [TopologicalSpace T] [TopologicalSpace ι]
    (σ : OpenPartialHomeomorph ((ι × T) × ℝ) X) (hσ : σ.source = {p | -1 < p.2 ∧ p.2 < 1})
    (W : Set X) (hside : ∀ p ∈ σ.source, σ p ∈ W ↔ 0 ≤ p.2) :
    range (fun x : ι × T => σ (x, 0)) ∩ W ⊆ closure (W \ range (fun x : ι × T => σ (x, 0))) ∧
    range (fun x : ι × T => σ (x, 0)) ∩ W ⊆ closure Wᶜ := by
  have hsrc : ∀ x : ι × T, ∀ s : ℝ, -1 < s → s < 1 → (x, s) ∈ σ.source := fun x s h1 h2 => by
    rw [hσ]; exact ⟨h1, h2⟩
  have hnot : ∀ x x' : ι × T, ∀ s : ℝ, -1 < s → s < 1 → s ≠ 0 → σ (x, s) ≠ σ (x', 0) := by
    intro x x' s h1 h2 h0 he
    have := σ.injOn (hsrc x s h1 h2) (hsrc x' 0 (by norm_num) (by norm_num)) he
    exact h0 (Prod.ext_iff.mp this).2
  have hcont : ∀ x : ι × T, Filter.Tendsto (fun s : ℝ => σ (x, s)) (𝓝 0) (𝓝 (σ (x, 0))) := by
    intro x
    have h1 := (σ.continuousAt (hsrc x 0 (by norm_num) (by norm_num)) |>.tendsto)
    exact h1.comp (Continuous.tendsto (by fun_prop : Continuous fun s : ℝ => (x, s)) 0)
  constructor
  · rintro _ ⟨⟨x, rfl⟩, -⟩
    refine mem_closure_of_tendsto ((hcont x).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact ⟨(hside _ (hsrc x s (by linarith [hs.1]) hs.2)).mpr hs.1.le,
      fun ⟨x', hx'⟩ => hnot x x' s (by linarith [hs.1]) hs.2 hs.1.ne' hx'.symm⟩
  · rintro _ ⟨⟨x, rfl⟩, -⟩
    refine mem_closure_of_tendsto ((hcont x).mono_left (nhdsWithin_le_nhds (s := Iio (0:ℝ)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with s hs
    exact fun hw => absurd ((hside _ (hsrc x s hs.1 (by linarith [hs.2]))).mp hw) (not_le.mpr hs.2)

end DifferentialGeometry.Topology.ThreeManifold
end Donor05_LoopCutTransport

section Donor06_LoopTheoremCut

noncomputable section
open Set Topology
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology

theorem cut_data_of_triangulation {M : Type*} [TopologicalSpace M]
    {ι : Type} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (σ : OpenPartialHomeomorph ((ι × Torus) × ℝ) M)
    (hσ : σ.source = {p | -1 < p.2 ∧ p.2 < 1})
    (W : Set M) (hWc : IsClosed W)
    (hside : ∀ p ∈ σ.source, σ p ∈ W ↔ 0 ≤ p.2)
    (hfront : W \ range (fun x : ι × Torus => σ (x, 0)) ⊆ interior W)
    {N₀ : ℕ} [hdec : DecidableEq (EuclideanSpace ℝ (Fin N₀))] (K₀ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N₀)))
    [Finite K₀.faces] (h₀ : K₀.space ≃ₜ M) (hK₀ : IsCombinatorialManifold 3 K₀)
    (hKo₀ : IsOrientable 3 K₀)
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N₀))) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L)
    (hLY : L.space = ((↑) : K₀.space → EuclideanSpace ℝ (Fin N₀)) ''
      (h₀ ⁻¹' range (fun x : ι × Torus => σ (x, 0)))) :
    ∃ (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N₀)))
      (_ : Finite R.faces) (h : R.space ≃ₜ ↥W),
      IsCombinatorialManifoldWithBoundary 3 R ∧ IsOrientable 3 R ∧
      ∀ j : ι, ∃ c : ConnectedComponents (boundaryComplex 3 R).space,
        ∀ k : R.space, (k : EuclideanSpace ℝ (Fin N₀)) ∈
            (connectedComponentComplex (boundaryComplex 3 R) c).space ↔
          ((h k : ↥W) : M) ∈ range (fun z : Torus => σ ((j, z), 0)) := by
  obtain rfl : hdec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have hVe : Topology.IsClosedEmbedding (Subtype.val : K₀.space → EuclideanSpace ℝ (Fin N₀)) :=
    (isPolyhedron_space K₀).isClosed.isClosedEmbedding_subtypeVal
  obtain ⟨hdense, hone⟩ := sideHyps_of_bicollar σ hσ W hside
  obtain ⟨R, hRfin, hRsp, hRb, hRbd, hRo, hRcomp⟩ :=
    exists_cut_manifold_of_side h₀ hK₀ hL hLY hWc hfront hdense hone
  let : Finite R.faces := hRfin.to_subtype
  have hsrc : ∀ (j : ι) (z : Torus), ((j, z), (0 : ℝ)) ∈ σ.source := fun j z => by
    rw [hσ]; exact ⟨by norm_num, by norm_num⟩
  have hsub : (W ⊆ range h₀) := fun w _ => ⟨h₀.symm w, h₀.apply_symm_apply w⟩
  let e : (h₀ ⁻¹' W) ≃ₜ W := h₀.isEmbedding.homeomorphOfSubsetRange hsub
  let f : (h₀ ⁻¹' W) ≃ₜ Subtype.val '' (h₀ ⁻¹' W) := hVe.isEmbedding.homeomorphImage _
  let hh : R.space ≃ₜ ↥W := (Homeomorph.setCongr hRsp).trans (f.symm.trans e)
  have hkey : ∀ k : R.space, ∃ k' : K₀.space, (k : EuclideanSpace ℝ (Fin N₀)) = (k' : EuclideanSpace ℝ (Fin N₀)) ∧
      ((hh k : ↥W) : M) = h₀ k' := by
    intro k
    let u := f.symm (Homeomorph.setCongr hRsp k)
    refine ⟨(u : K₀.space), ?_, ?_⟩
    · have := congrArg Subtype.val (f.apply_symm_apply (Homeomorph.setCongr hRsp k))
      exact this.symm
    · rfl
  let g : ι × Torus → EuclideanSpace ℝ (Fin N₀) := fun p => (h₀.symm (σ (p, 0)) : K₀.space)
  have hσc : Continuous fun p : ι × Torus => σ (p, 0) :=
    σ.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun p => hsrc p.1 p.2
  have hgc : Continuous g :=
    continuous_subtype_val.comp (h₀.symm.continuous.comp hσc)
  have hginj : Function.Injective g := by
    intro p q hpq
    have h1 : h₀.symm (σ (p, 0)) = h₀.symm (σ (q, 0)) := Subtype.ext hpq
    have h2 := h₀.symm.injective h1
    have := σ.injOn (hsrc p.1 p.2) (hsrc q.1 q.2) h2
    exact (Prod.ext_iff.mp this).1 |> fun e => Prod.ext (by simpa using congrArg Prod.fst e)
      (by simpa using congrArg Prod.snd e)
  have hLg : L.space = range g := by
    rw [hLY]
    ext y; constructor
    · rintro ⟨k, ⟨p, hp⟩, rfl⟩
      exact ⟨p, by simp only [g, hp, h₀.symm_apply_apply]⟩
    · rintro ⟨p, rfl⟩
      exact ⟨h₀.symm (σ (p, 0)), ⟨p, by simp⟩, rfl⟩
  refine ⟨R, hRfin, hh, hRb, hRo hKo₀, fun j => ?_⟩
  have hx : g (j, (1, 1)) ∈ R.space ∩ L.space := by
    refine ⟨?_, by rw [hLg]; exact mem_range_self _⟩
    rw [hRsp]
    refine ⟨h₀.symm (σ ((j, (1, 1)), 0)), ?_, rfl⟩
    change h₀ (h₀.symm _) ∈ W
    rw [h₀.apply_symm_apply]
    exact (hside _ (hsrc j (1, 1))).mpr le_rfl
  obtain ⟨c, hc⟩ := hRcomp _ hx
  refine ⟨c, fun k => ?_⟩
  rw [hc, hLg, connectedComponentIn_range_family g hgc hginj j (1, 1)]
  obtain ⟨k', hk', hhk⟩ := hkey k
  rw [hk', hhk]
  constructor
  · rintro ⟨z, hz⟩
    have : h₀.symm (σ ((j, z), 0)) = k' := Subtype.ext hz
    exact ⟨z, by rw [← this, h₀.apply_symm_apply]⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [← h₀.symm_apply_apply k', ← hz]⟩

end DifferentialGeometry.Topology.ThreeManifold
end
end Donor06_LoopTheoremCut

section Donor07_LoopTamingModel

noncomputable section
open Set Topology
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology.ThreeManifold.TorusCut
open DifferentialGeometry.Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem exists_bounded_polyhedral_bicollar :
    ∃ Φ : OpenPartialHomeomorph (Torus × ℝ) ℝ³,
      Φ.source = {p | -1 < p.2 ∧ p.2 < 1} ∧ IsPolyhedron (range fun t => Φ (t, 0)) ∧
        ∃ R : ℝ, ∀ p ∈ Φ.source, ‖Φ p‖ < R := by
  obtain ⟨Φ0, hΦ0, hQ⟩ := exists_polyhedral_bicollar_model
  obtain ⟨R0, hR0⟩ := hQ.isCompact.isBounded.subset_ball (0 : ℝ³)
  have h0 : ∀ t : Torus, (t, (0 : ℝ)) ∈ Φ0.source := fun t => by
    rw [hΦ0]; exact ⟨by norm_num, by norm_num⟩
  let n : Set (Torus × ℝ) := Φ0.source ∩ Φ0 ⁻¹' Metric.ball 0 R0
  have hn : IsOpen n := Φ0.continuousOn.isOpen_inter_preimage Φ0.open_source Metric.isOpen_ball
  have hsub : (univ : Set Torus) ×ˢ ({0} : Set ℝ) ⊆ n := by
    rintro ⟨t, s⟩ ⟨-, hs⟩
    have : s = 0 := hs
    subst this
    exact ⟨h0 t, hR0 ⟨t, rfl⟩⟩
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hn hsub
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.mp hv 0 (h0v rfl)
  set δ : ℝ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  have hδn : ∀ (t : Torus) (s : ℝ), |s| < 1 → (t, δ * s) ∈ n := by
    intro t s hs
    refine huv ⟨hu (mem_univ t), hεv ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hδ0]
    nlinarith
  let e : OpenPartialHomeomorph (Torus × ℝ) (Torus × ℝ) :=
    (Homeomorph.prodCongr (Homeomorph.refl Torus) (Homeomorph.mulLeft₀ δ hδ0.ne')).toOpenPartialHomeomorph
  let S : Set (Torus × ℝ) := {p | -1 < p.2 ∧ p.2 < 1}
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)
  let Φ : OpenPartialHomeomorph (Torus × ℝ) ℝ³ := (e.trans Φ0).restrOpen S hS
  have hΦ : ∀ p, Φ p = Φ0 (p.1, δ * p.2) := fun p => rfl
  have hsrc : Φ.source = S := by
    ext p
    change (p ∈ e.source ∧ e p ∈ Φ0.source) ∧ p ∈ S ↔ p ∈ S
    constructor
    · exact fun h => h.2
    · intro hp
      have hp' : |p.2| < 1 := abs_lt.mpr hp
      exact ⟨⟨trivial, (hδn p.1 p.2 hp').1⟩, hp⟩
  refine ⟨Φ, hsrc, ?_, R0, ?_⟩
  · convert hQ using 2
    ext t
    simp [hΦ]
  · intro p hp
    rw [hsrc] at hp
    have := (hδn p.1 p.2 (abs_lt.mpr hp)).2
    simpa [hΦ] using this

variable {ι : Type} [Finite ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]

theorem exists_polyhedral_bicollar_model_family :
    ∃ Φ : OpenPartialHomeomorph ((ι × Torus) × ℝ) ℝ³,
      Φ.source = {p | -1 < p.2 ∧ p.2 < 1} ∧
        IsPolyhedron (range fun x : ι × Torus => Φ (x, 0)) := by
  obtain ⟨Φ1, hΦ1, hQ, R0, hR0⟩ := exists_bounded_polyhedral_bicollar
  set R : ℝ := max R0 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  have hRb : ∀ p ∈ Φ1.source, ‖Φ1 p‖ < R := fun p hp => (hR0 p hp).trans_le (le_max_left _ _)
  let e : ι ≃ Fin (Nat.card ι) := Finite.equivFin ι
  let o : ι → ℝ³ := fun i => (4 * R * ((e i : ℕ) : ℝ)) • EuclideanSpace.single 0 (1 : ℝ)
  have ho : ∀ i j, i ≠ j → 2 * R < ‖o i - o j‖ := by
    intro i j hij
    have hne : (e i : ℕ) ≠ (e j : ℕ) := fun h => hij (e.injective (Fin.ext h))
    have : o i - o j = (4 * R * (((e i : ℕ) : ℝ) - ((e j : ℕ) : ℝ))) • EuclideanSpace.single 0 (1 : ℝ) := by
      simp only [o, ← sub_smul]; congr 1; ring
    rw [this, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by linarith : 0 < 4 * R)]
    have h1 : (1 : ℝ) ≤ |((e i : ℕ) : ℝ) - ((e j : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [abs_sub_comm]
        have : (((e i : ℕ) : ℝ)) + 1 ≤ ((e j : ℕ) : ℝ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (((e j : ℕ) : ℝ)) + 1 ≤ ((e i : ℕ) : ℝ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    nlinarith
  let S : Set ((ι × Torus) × ℝ) := {p | -1 < p.2 ∧ p.2 < 1}
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)
  let F : (ι × Torus) × ℝ → ℝ³ := fun p => o p.1.1 + Φ1 (p.1.2, p.2)
  have hFc : ContinuousOn F S := by
    have hm : Continuous fun p : (ι × Torus) × ℝ => (p.1.2, p.2) := by fun_prop
    have h1 : ContinuousOn (fun p : (ι × Torus) × ℝ => Φ1 (p.1.2, p.2)) S :=
      Φ1.continuousOn.comp hm.continuousOn (fun p hp => by rw [hΦ1]; exact hp)
    have h2 : Continuous fun p : (ι × Torus) × ℝ => o p.1.1 :=
      (continuous_of_discreteTopology (f := o)).comp (continuous_fst.comp continuous_fst)
    exact h2.continuousOn.add h1
  have hFi : InjOn F S := by
    rintro ⟨⟨i, t⟩, s⟩ hp ⟨⟨j, t'⟩, s'⟩ hq h
    have hp' : (t, s) ∈ Φ1.source := by rw [hΦ1]; exact hp
    have hq' : (t', s') ∈ Φ1.source := by rw [hΦ1]; exact hq
    change o i + Φ1 (t, s) = o j + Φ1 (t', s') at h
    by_cases hij : i = j
    · subst hij
      have := Φ1.injOn hp' hq' (add_left_cancel h)
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rfl
    · exfalso
      have h2 := ho i j hij
      have : o i - o j = Φ1 (t', s') - Φ1 (t, s) := by
        rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
      rw [this] at h2
      have := (norm_sub_le _ _).trans_lt (add_lt_add (hRb _ hq') (hRb _ hp'))
      linarith
  have hFo : ∀ V, V ⊆ S → IsOpen V → IsOpen (F '' V) := by
    intro V hVS hV
    have : F '' V = ⋃ j : ι, (fun y => o j + y) '' (Φ1 '' ((fun q : Torus × ℝ => ((j, q.1), q.2)) ⁻¹' V)) := by
      ext y
      simp only [mem_image, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨⟨⟨j, t⟩, s⟩, hp, rfl⟩
        exact ⟨j, _, ⟨(t, s), hp, rfl⟩, rfl⟩
      · rintro ⟨j, _, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨_, hq, rfl⟩
    rw [this]
    refine isOpen_iUnion fun j => ?_
    have hemb : Continuous fun q : Torus × ℝ => ((j, q.1), q.2) := by fun_prop
    have hsub : ((fun q : Torus × ℝ => ((j, q.1), q.2)) ⁻¹' V) ⊆ Φ1.source := by
      intro q hq; rw [hΦ1]; exact hVS hq
    exact (Homeomorph.addLeft (o j)).isOpenMap _
      (Φ1.isOpen_image_of_subset_source (hV.preimage hemb) hsub)
  have : Nonempty ((ι × Torus) × ℝ) := ⟨((Classical.arbitrary ι, (1, 1)), 0)⟩
  let Φ : OpenPartialHomeomorph ((ι × Torus) × ℝ) ℝ³ :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hFi.toPartialEquiv F S) hFc
      (by
        intro V hV
        have h1 : IsOpen (Subtype.val '' V : Set _) := hS.isOpenMap_subtype_val V hV
        have h2 := hFo _ (by rintro _ ⟨v, _, rfl⟩; exact v.2) h1
        have : (S.domRestrict F) '' V = F '' (Subtype.val '' V) := by
          rw [← image_comp]; rfl
        change IsOpen ((S.domRestrict F) '' V)
        rwa [this])
      hS
  refine ⟨Φ, rfl, ?_⟩
  have : (range fun x : ι × Torus => Φ (x, 0)) =
      ⋃ j : ι, (fun y => o j + y) '' (range fun t : Torus => Φ1 (t, 0)) := by
    ext y
    simp only [mem_range, mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨j, t⟩, rfl⟩
      exact ⟨j, _, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨j, _, ⟨t, rfl⟩, rfl⟩
      exact ⟨(j, t), rfl⟩
  rw [this]
  exact IsPolyhedron.iUnion fun j => by
    have := hQ.image_affineEquiv (AffineEquiv.constVAdd ℝ ℝ³ (o j))
    convert this using 1; rfl

end DifferentialGeometry.Topology.ThreeManifold.TorusCut
end
end Donor07_LoopTamingModel

section Donor08_LoopTamingMain

noncomputable section
open Set Topology
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology.ThreeManifold.TorusCut
open DifferentialGeometry.Topology
universe u

theorem plPieceAtlas_of_bicollar_family {ι : Type} [TopologicalSpace ι] [Nonempty ι]
    {X : Type u} [MetricSpace X] [CompactSpace X]
    (A : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X) (hA : letI := A; HasGroupoid X (plGroupoid 3))
    (Φ : OpenPartialHomeomorph ((ι × Torus) × ℝ) (EuclideanSpace ℝ (Fin 3)))
    (σ : OpenPartialHomeomorph ((ι × Torus) × ℝ) X)
    (hΦ : Φ.source = {p | -1 < p.2 ∧ p.2 < 1}) (hσ : σ.source = {p | -1 < p.2 ∧ p.2 < 1})
    (hQ : IsPolyhedron (range fun t => Φ (t, 0))) (τ : ι × Torus → X)
    (hτ : ∀ t, τ t = σ (t, 0)) :
    ∃ A : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X,
      letI := A
      HasGroupoid X (plGroupoid 3) ∧
        ∃ N : ℕ, Nonempty (PLPieceIn (EuclideanSpace ℝ (Fin N)) 3 X (range τ)) := by
  let ψ := Φ.symm.trans σ
  have h0 : ∀ t : ι × Torus, (t, (0 : ℝ)) ∈ σ.source := fun t => by
    rw [hσ]
    exact ⟨by norm_num, by norm_num⟩
  have h0Φ : ∀ t : ι × Torus, (t, (0 : ℝ)) ∈ Φ.source := fun t => by
    rw [hΦ]
    exact ⟨by norm_num, by norm_num⟩
  have hτV : ∀ t, τ t ∈ ψ.target := fun t => by
    rw [hτ]
    refine ⟨σ.map_source (h0 t), ?_⟩
    change σ.symm (σ (t, 0)) ∈ Φ.source
    rw [σ.left_inv (h0 t)]
    exact h0Φ t
  have hψsymm : ∀ t, ψ.symm (τ t) = Φ (t, 0) := fun t => by
    rw [hτ]
    change Φ (σ.symm (σ (t, 0))) = Φ (t, 0)
    rw [σ.left_inv (h0 t)]
  have : Nonempty ψ.symm.source := ⟨⟨τ (Classical.arbitrary _), hτV _⟩⟩
  let c : OpenPartialHomeomorph ψ.target (EuclideanSpace ℝ (Fin 3)) :=
    ψ.symm.isOpenEmbedding_restrict.toOpenPartialHomeomorph _
  have hcs : c.source = univ :=
    IsOpenEmbedding.toOpenPartialHomeomorph_source _ ψ.symm.isOpenEmbedding_restrict
  have hcm : ∀ x, x ∈ c.source := fun x => by
    rw [hcs]
    exact mem_univ x
  have hVc : (ψ.target)ᶜ.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    have hVk : IsCompact ψ.target := by
      rw [hne]
      exact isCompact_univ
    have : CompactSpace ψ.target := isCompact_iff_compactSpace.mp hVk
    have hcomp : IsCompact c.target := by
      rw [← c.image_source_eq_target, hcs]
      exact isCompact_univ.image_of_continuousOn (hcs ▸ c.continuousOn)
    have hne' : c.target.Nonempty := ⟨_, c.map_source (hcm ⟨τ (Classical.arbitrary _), hτV _⟩)⟩
    exact noncompact_univ _ ((IsClopen.eq_univ ⟨hcomp.isClosed, c.open_target⟩ hne') ▸ hcomp)
  have hφpos : ∀ x : ψ.target, x ∈ (univ : Set ψ.target) →
      0 < Metric.infDist (x : X) (ψ.target)ᶜ / 2 := fun x _ =>
    half_pos ((ψ.open_target.isClosed_compl.notMem_iff_infDist_pos hVc).mp fun h => h x.2)
  let := A
  have : HasGroupoid X (plGroupoid 3) := hA
  let := c.singletonChartedSpace hcs
  have : HasGroupoid ψ.target (plGroupoid 3) := c.singleton_hasGroupoid hcs (plGroupoid 3)
  obtain ⟨f, hf, himage, hclose⟩ := exists_isPLHomeomorphInto_image_eq_dist_lt_of_isOpen_three
    (M₁ := ψ.target) (M₂ := X) isOpen_univ (h := Subtype.val)
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
    (fun x => Metric.infDist (x : X) (ψ.target)ᶜ / 2)
    (((Metric.continuous_infDist_pt _).comp continuous_subtype_val).div_const 2).continuousOn
    hφpos
  have hfV : ∀ x : ψ.target, f x ∈ ψ.target := fun x => by
    have hx : f x ∈ f '' univ := mem_image_of_mem f (mem_univ x)
    rw [himage] at hx
    obtain ⟨y, -, hy⟩ := hx
    rw [← hy]
    exact y.2
  have hfc : Continuous f := continuousOn_univ.mp hf.continuousOn
  let g₀ : ψ.target → ψ.target := fun x => ⟨f x, hfV x⟩
  have hg₀c : Continuous g₀ := hfc.subtype_mk hfV
  have hg₀i : Function.Injective g₀ := fun x y hxy =>
    injOn_univ.mp hf.injOn (congrArg Subtype.val hxy)
  have hg₀s : Function.Surjective g₀ := fun y => by
    have hy : (y : X) ∈ f '' univ := by
      rw [himage]
      exact ⟨y, mem_univ _, rfl⟩
    obtain ⟨x, -, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  let g : ψ.target ≃ₜ ψ.target :=
    (Equiv.ofBijective g₀ ⟨hg₀i, hg₀s⟩).toHomeomorphOfContinuousOpen hg₀c
      (isOpenMap_of_continuous_injective (E := EuclideanSpace ℝ (Fin 3)) hg₀c hg₀i)
  obtain ⟨Gh, hGV, -⟩ := exists_homeomorph_extend_of_dist_lt g fun x => hclose x (mem_univ x)
  have hcτ : ∀ t, c.symm (Φ (t, 0)) = ⟨τ t, hτV t⟩ := fun t => by
    rw [← hψsymm t]
    exact c.left_inv (hcm ⟨τ t, hτV t⟩)
  refine plPieceAtlas_of_homeomorph_set Gh (Y' := range fun t => Gh (τ t)) ?_ ?_
  · ext x
    simp only [mem_preimage, mem_range]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, Gh.injective ht⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
  refine plPieceAtlas_of_isPLHomeomorphInto_set A hA
    (isPLHomeomorphInto_comp_symm_of_singleton c hcs hf) hQ ?_ _ ?_
  · rintro _ ⟨t, rfl⟩
    change Φ (t, 0) ∈ c.target
    rw [← hψsymm t]
    exact c.map_source (hcm ⟨τ t, hτV t⟩)
  · rw [← range_comp]
    congr 1
    funext t
    change Gh (τ t) = f (c.symm (Φ (t, 0)))
    rw [hcτ t]
    exact hGV ⟨τ t, hτV t⟩

theorem hasPLPieceAtlas_of_openPartialHomeomorph_family {ι : Type} [Finite ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (σ : OpenPartialHomeomorph ((ι × Torus) × ℝ) X) (hσ : σ.source = {p | -1 < p.2 ∧ p.2 < 1})
    (τ : ι × Torus → X) (hτ : ∀ x, τ x = σ (x, 0)) :
    ∃ A : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X,
      letI := A
      HasGroupoid X (plGroupoid 3) ∧
        ∃ N : ℕ, Nonempty (PLPieceIn (EuclideanSpace ℝ (Fin N)) 3 X (range τ)) := by
  obtain ⟨Φ, hΦ, hQ⟩ := exists_polyhedral_bicollar_model_family (ι := ι)
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) X
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  obtain ⟨B, hB⟩ := exists_chartedSpace_hasGroupoid_plGroupoid_three (X := X)
  let := TopologicalSpace.metrizableSpaceMetric X
  exact plPieceAtlas_of_bicollar_family B hB Φ σ hΦ hσ hQ τ hτ

theorem hasPLPresentation_of_openPartialHomeomorph_family {ι : Type} [Finite ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (σ : OpenPartialHomeomorph ((ι × Torus) × ℝ) X) (hσ : σ.source = {p | -1 < p.2 ∧ p.2 < 1})
    (τ : ι × Torus → X) (hτ : ∀ x, τ x = σ (x, 0)) (hO : IsTriangulationOrientable X) :
    ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
      (_ : Finite K.faces) (h : K.space ≃ₜ X), IsCombinatorialManifold 3 K ∧ IsOrientable 3 K ∧
        IsPolyhedron (((↑) : K.space → EuclideanSpace ℝ (Fin N)) '' (h ⁻¹' range τ)) := by
  have : Nonempty X := ⟨τ (Classical.arbitrary _)⟩
  exact plPresentation_of_plPieceAtlas_set_of_isTriangulationOrientable
    (hasPLPieceAtlas_of_openPartialHomeomorph_family σ hσ τ hτ) hO

end DifferentialGeometry.Topology.ThreeManifold.TorusCut
end
end Donor08_LoopTamingMain

section Donor09_SurfaceComplex

noncomputable section
open Set Topology
open DifferentialGeometry DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ThreeManifold.TorusCut

universe u

private def circleHomeoSphere :
    Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
    change z ∈ Metric.sphere (0 : ℂ) 1 ↔
      Complex.orthonormalBasisOneI.repr z ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
      Complex.orthonormalBasisOneI.repr.norm_map]

theorem isCombinatorialManifold_two_of_homeomorph_family_torus {ι : Type}
    [TopologicalSpace ι] [DiscreteTopology ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (g : (ι × Torus) ≃ₜ L.space) : PiecewiseLinear.IsCombinatorialManifold 2 L := by
  classical
  intro v hv
  have hvL : v ∈ L.space :=
    L.mem_space_iff.mpr ⟨_, hv, subset_convexHull ℝ _ (Finset.mem_singleton_self v)⟩
  obtain ⟨⟨j, t0⟩, ht0⟩ := g.surjective ⟨v, hvL⟩
  have hvZ : v ∈ connectedComponentIn L.space v := mem_connectedComponentIn hvL
  have hZ : connectedComponentIn L.space v = range (fun t : Torus => (g (j, t) : E)) := by
    apply Subset.antisymm
    · rw [connectedComponentIn_eq_image hvL]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨⟨i, t⟩, rfl⟩ := g.surjective x
      have hf : Continuous fun y : L.space => (g.symm y).1 := continuous_fst.comp g.symm.continuous
      have h1 := hf.image_connectedComponent_eq_singleton (a := (⟨v, hvL⟩ : L.space))
      have h2 : (g.symm (g (i, t))).1 ∈ (fun y : L.space => (g.symm y).1) ''
          connectedComponent (⟨v, hvL⟩ : L.space) := ⟨_, hx, rfl⟩
      rw [h1] at h2
      have h3 : (g.symm ⟨v, hvL⟩).1 = j := by rw [← ht0]; simp
      simp only [mem_singleton_iff, Homeomorph.symm_apply_apply, h3] at h2
      exact ⟨t, by rw [h2]⟩
    · have hc : Continuous fun t : Torus => g (j, t) :=
        g.continuous.comp (Continuous.prodMk continuous_const continuous_id)
      have hpre : IsPreconnected (range fun t : Torus => (g (j, t) : E)) :=
        isPreconnected_range (continuous_subtype_val.comp hc)
      refine hpre.subset_connectedComponentIn ⟨t0, by change ((g (j, t0) : L.space) : E) = v; rw [ht0]⟩ ?_
      rintro _ ⟨t, rfl⟩
      exact (g (j, t)).2
  set Z' := PiecewiseLinear.restrict L (connectedComponentIn L.space v) with hZ'
  have hspace : Z'.space = connectedComponentIn L.space v := PiecewiseLinear.restrict_connectedComponentIn_space L v
  have hfin : Finite Z'.faces := (PiecewiseLinear.restrict_faces_finite L _).to_subtype
  have hmem : ∀ t : Torus, (g (j, t) : E) ∈ Z'.space := fun t => by
    rw [hspace, hZ]; exact ⟨t, rfl⟩
  let f : Torus → Z'.space := fun t => ⟨g (j, t), hmem t⟩
  have hfc : Continuous f :=
    (continuous_subtype_val.comp (g.continuous.comp
      (Continuous.prodMk continuous_const continuous_id))).subtype_mk _
  have hfi : Function.Injective f := fun s t hst => by
    have h2 : ((g (j, s) : L.space) : E) = (g (j, t) : L.space) := by
      have := congrArg Subtype.val hst
      exact this
    have := g.injective (Subtype.ext h2)
    simpa using this
  have hfs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hy' := hy
    rw [hspace, hZ] at hy'
    obtain ⟨t, rfl⟩ := hy'
    exact ⟨t, rfl⟩
  let Ψ : Torus ≃ₜ Z'.space :=
    hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩)
  have hM : PiecewiseLinear.IsCombinatorialManifold 2 Z' :=
    PiecewiseLinear.isCombinatorialManifold_two_of_homeomorph_sphere_prod Z'
      (Ψ.symm.trans (circleHomeoSphere.prodCongr circleHomeoSphere))
  have hvc : ({v} : Finset E) ∈ Z'.faces := by
    rw [hZ', PiecewiseLinear.mem_restrict_faces_iff]
    refine ⟨hv, ?_⟩
    simpa using hvZ
  have := hM v hvc
  rw [hZ', PiecewiseLinear.geometricLink_restrict_connectedComponentIn L hvZ] at this
  exact this

end DifferentialGeometry.Topology.ThreeManifold.TorusCut
end
end Donor09_SurfaceComplex

section Donor10_LoopSurface

noncomputable section
open Set Topology
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology.ThreeManifold.TorusCut
open DifferentialGeometry.Topology
universe u

theorem hasPLPresentation_surface_of_openPartialHomeomorph_family {ι : Type} [Finite ι]
    [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι] {X : Type u} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (σ : OpenPartialHomeomorph ((ι × Torus) × ℝ) X) (hσ : σ.source = {p | -1 < p.2 ∧ p.2 < 1})
    (τ : ι × Torus → X) (hτ : ∀ x, τ x = σ (x, 0)) (hO : IsTriangulationOrientable X) :
    ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
      (_ : Finite K.faces) (h : K.space ≃ₜ X), IsCombinatorialManifold 3 K ∧ IsOrientable 3 K ∧
        ∃ (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) (_ : Finite L.faces),
          IsCombinatorialManifold 2 L ∧
            L.space = ((↑) : K.space → EuclideanSpace ℝ (Fin N)) '' (h ⁻¹' range τ) := by
  obtain ⟨N, K, hKf, h, hK, hKo, hpoly⟩ :=
    hasPLPresentation_of_openPartialHomeomorph_family σ hσ τ hτ hO
  obtain ⟨L, hLfin, hLspace⟩ := hpoly.exists_simplicialComplex
  have : Finite L.faces := hLfin.to_subtype
  have h0 : ∀ x : ι × Torus, (x, (0 : ℝ)) ∈ σ.source := fun x => by
    rw [hσ]; exact ⟨by norm_num, by norm_num⟩
  have hτc : Continuous τ := by
    have : Continuous (σ ∘ fun x : ι × Torus => (x, (0 : ℝ))) :=
      σ.continuousOn.comp_continuous (by fun_prop) h0
    convert this using 1
    funext x
    exact hτ x
  have hτi : Function.Injective τ := fun x y hxy => by
    rw [hτ, hτ] at hxy
    have := σ.injOn (h0 x) (h0 y) hxy
    exact (Prod.mk.inj this).1
  have hmem : ∀ x, ((h.symm (τ x) : K.space) : EuclideanSpace ℝ (Fin N)) ∈ L.space := fun x => by
    rw [hLspace]; exact ⟨h.symm (τ x), by simp, rfl⟩
  let f : ι × Torus → L.space := fun x => ⟨h.symm (τ x), hmem x⟩
  have hfc : Continuous f :=
    (continuous_subtype_val.comp (h.symm.continuous.comp hτc)).subtype_mk _
  have hfi : Function.Injective f := fun x y hxy =>
    hτi (h.symm.injective (Subtype.ext (by
      have h2 : ((h.symm (τ x) : K.space) : EuclideanSpace ℝ (Fin N)) = h.symm (τ y) := by
        have := congrArg Subtype.val hxy
        exact this
      exact h2)))
  have hfs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hy' := hy
    rw [hLspace] at hy'
    obtain ⟨k, hk, rfl⟩ := hy'
    obtain ⟨x, hx⟩ := hk
    exact ⟨x, Subtype.ext (by simp [f, hx])⟩
  let g : (ι × Torus) ≃ₜ L.space := hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩)
  exact ⟨N, K, hKf, h, hK, hKo, L, hLfin.to_subtype,
    isCombinatorialManifold_two_of_homeomorph_family_torus L g, hLspace⟩

end DifferentialGeometry.Topology.ThreeManifold.TorusCut
end
end Donor10_LoopSurface

section Host

noncomputable section
open Set Topology
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.Manifold.Background
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology
universe u

theorem exists_essential_embedded_null_of_bicollared_boundary
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [CompactSpace M] (o : TangentOrientationSection M)
    {ι : Type} [Finite ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (σ : OpenPartialHomeomorph ((ι × Torus) × ℝ) M)
    (hσ : σ.source = {p | -1 < p.2 ∧ p.2 < 1})
    (W : Set M) (hWc : IsClosed W)
    (hside : ∀ p ∈ σ.source, σ p ∈ W ↔ 0 ≤ p.2)
    (hfront : W \ range (fun x : ι × Torus => σ (x, 0)) ⊆ interior W)
    (j : ι) (φ : C(Torus, ↥W)) (hφ : ∀ z, (φ z : M) = σ ((j, z), 0))
    (y : Torus) (hn : ¬ Function.Injective (FundamentalGroup.map φ y)) :
    ∃ γ : freeLoop Torus, Topology.IsEmbedding γ ∧ ¬ γ.Nullhomotopic ∧
      loopDegreeClass γ 1 ∈ (FundamentalGroup.map φ (γ 0)).ker := by
  have hsrc : ∀ (j : ι) (z : Torus), ((j, z), (0 : ℝ)) ∈ σ.source := fun j z => by
    rw [hσ]; exact ⟨by norm_num, by norm_num⟩
  have hO : IsTriangulationOrientable M := by
    intro N K _ hK ⟨h⟩
    exact isOrientable_of_homeomorph_tangentOrientation o hK h
  obtain ⟨N₀, K₀, hf₀, h₀, hK₀, hKo₀, L, hLf, hL, hLY⟩ := TorusCut.hasPLPresentation_surface_of_openPartialHomeomorph_family σ hσ
      (fun x : ι × Torus => σ (x, 0)) (fun _ => rfl) hO
  obtain ⟨K, hf, h, hK, hKo, hc⟩ :=
    cut_data_of_triangulation (hdec := fun a b => Classical.propDecidable (a = b))
      σ hσ W hWc hside hfront K₀ h₀ hK₀ hKo₀ L hL hLY
  obtain ⟨c, hc'⟩ := hc j
  have hφinj : Function.Injective φ := by
    intro a b hab
    have h1 : σ ((j, a), 0) = σ ((j, b), 0) := by
      rw [← hφ, ← hφ, hab]
    have := σ.injOn (hsrc j a) (hsrc j b) h1
    simpa using this
  refine exists_essential_embedded_null_of_cut hφinj K h hK hKo c ?_ hn
  intro k
  rw [hc' k]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext (by rw [hφ]; exact hz)⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, (hφ z).symm.trans (congrArg Subtype.val hz)⟩

end DifferentialGeometry.Topology.ThreeManifold
end
end Host
