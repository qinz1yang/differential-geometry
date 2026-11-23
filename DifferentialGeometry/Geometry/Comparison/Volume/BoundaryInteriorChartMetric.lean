module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorAtlasMetric
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorMetric
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Analysis.Calculus.Smoothness.AnisotropicJoint

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M]

omit ambientFinite in
theorem boundaryInteriorChart_localDiffeomorph (p : M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let F := fun x : U => extChartAt I p (x : M)
    let S := {x : U | (x : M) ∈ (DifferentialGeometry.Manifold.interiorChart I ∞ p).source}
    IsOpen S ∧ IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F S := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let Φ := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph I ∞ (M := U)
  have hvalOld := DifferentialGeometry.isLocalDiffeomorph_subtype_val (I := I) U
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  dsimp only
  refine ⟨(DifferentialGeometry.Manifold.interiorChart I ∞ p).open_source.preimage
    continuous_subtype_val, ?_⟩
  rintro ⟨x, hx⟩
  have hinc : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (Subtype.val : U → M) x := by
    have hh := (Φ.symm.isLocalDiffeomorph x).comp I M (hvalOld (Φ.symm x))
    exact hh
  have hchart := (DifferentialGeometry.Manifold.interiorChart I ∞ p).isLocalDiffeomorphAt
    I 𝓘(ℝ, E) ∞ hx
  exact hinc.comp 𝓘(ℝ, E) E hchart

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundaryInteriorChart_metric_isometry
    (g : SmoothRiemannianMetric I M) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (O : Opens E)
    (hG : ∀ y ∈ (O : Set E) ∩ range I, ∀ w z : E,
      G.inner y w z = DifferentialGeometry.Geometry.Connection.metricFlatModelInChart
        g p y w z) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    let F := fun x : U => extChartAt I p (x : M)
    let S := {x : U | (x : M) ∈ (DifferentialGeometry.Manifold.interiorChart I ∞ p).source ∧
      F x ∈ O}
    IsOpen S ∧ IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F S ∧
      ∀ x ∈ S, ∀ w z : TangentSpace 𝓘(ℝ, E) x,
        k.inner x w z = G.inner (F x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x w)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x z) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let k := boundaryInteriorAtlasMetric g
  let F := fun x : U => extChartAt I p (x : M)
  let S₀ := {x : U | (x : M) ∈ (DifferentialGeometry.Manifold.interiorChart I ∞ p).source}
  let S := S₀ ∩ F ⁻¹' (O : Set E)
  dsimp only
  obtain ⟨hS₀, hF⟩ := boundaryInteriorChart_localDiffeomorph (I := I) p
  have hS : IsOpen S := hF.contMDiffOn.continuousOn.isOpen_inter_preimage hS₀ O.isOpen
  refine ⟨hS, (fun x => hF ⟨x.1, x.2.1⟩), ?_⟩
  intro x hx w z
  have htarget : F x ∈ interior (extChartAt I p).target :=
    (DifferentialGeometry.Manifold.interiorChart I ∞ p).map_source hx.1
  have hleft : (extChartAt I p).symm (F x) = (x : M) :=
    (DifferentialGeometry.Manifold.interiorChart I ∞ p).left_inv hx.1
  have hpoint := (hF ⟨x, hx.1⟩).contMDiffAt
  have hinverse : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I p).symm (F x) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      (mem_interior_iff_mem_nhds.mp htarget)
  have hcolumn (u : TangentSpace 𝓘(ℝ, E) x) :
      mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (F x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x u) =
        mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) x u := by
    have hcomp := mfderiv_comp x (hinverse.mdifferentiableAt (by simp))
      (hpoint.mdifferentiableAt (by simp))
    have hcompApplied := congrArg (fun A : E →L[ℝ] E => A u) hcomp
    have hnear : ∀ᶠ q in 𝓝 x, q ∈ S₀ := hS₀.mem_nhds hx.1
    have heq : (fun q : U => (extChartAt I p).symm (F q)) =ᶠ[𝓝 x]
        (Subtype.val : U → M) := by
      filter_upwards [hnear] with q hq
      exact (DifferentialGeometry.Manifold.interiorChart I ∞ p).left_inv hq
    have hder := heq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := I)
    have hderApplied := congrArg (fun A : E →L[ℝ] E => A u) hder
    exact hcompApplied.symm.trans hderApplied
  have hk := boundaryInteriorAtlasMetric_inner g x w z
  have hc := boundaryChart_metric_inner_of_interior g p htarget
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x z)
  rw [hcolumn w, hcolumn z, hleft] at hc
  have hm := hG (F x) ⟨hx.2, extChartAt_target_subset_range p (interior_subset htarget)⟩
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x z)
  exact hk.trans (hc.symm.trans hm.symm)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
