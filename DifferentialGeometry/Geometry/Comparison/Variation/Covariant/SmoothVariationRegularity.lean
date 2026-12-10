module

public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.TwoParameterFields
public import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic
public import DifferentialGeometry.Geometry.Comparison.Variation.Curve.ArcLength
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.IsSmoothVariation




section normedSpaceCompatibility

attribute [-instance] InnerProductSpace.toNormedSpace

open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Defs

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}


omit [InnerProductSpace Real E] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem mdifferentiableAt_and_differentiableAt_chartRep_lVelocity_covDerivAlong
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T s : Real)
    (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f) :
    MDifferentiableAt 𝓘(Real, Real) I (fun r : Real ↦ f 0 r) s ∧
      DifferentiableAt Real
        (chartRepAt (I := I) (fun r : Real ↦ f 0 r)
          (fun r : Real ↦ lVelocity (I := I) (fun u : Real ↦ f u r) 0) s) s ∧
      DifferentiableAt Real
        (chartRepAt (I := I) (fun r : Real ↦ f 0 r)
          (fun r : Real ↦ covDerivAlong (I := I)
            (S.metric (T - s ^ 2)) (fun w : Real ↦ f 0 w)
            (fun w : Real ↦ lVelocity (I := I) (fun u : Real ↦ f u w) 0) r) s) s := by
  have hcentral : MDifferentiableAt 𝓘(Real, Real) I
      (fun r : Real ↦ f 0 r) s := by
    have hincl : ContMDiff 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) (8 : Nat)
        (fun r : Real ↦ ((0 : Real), r)) :=
      contMDiff_const.prodMk contMDiff_id
    exact ((hf : ContMDiff _ _ _ _).comp hincl).mdifferentiableAt
      (by norm_num)
  have hYdiff : DifferentiableAt Real
      (chartRepAt (I := I) (fun r : Real ↦ f 0 r)
        (fun r : Real ↦ lVelocity (I := I) (fun u : Real ↦ f u r) 0) s) s := by
    simpa only [lVelocity, Variation.Covariant.TwoParameterFields.varFst] using
      FirstVariation.variationField_chartRep_differentiableAt (I := I) f hf s
  have hswap : IsSmoothVariation (I := I)
      (fun a b : Real ↦ f b a) := by
    exact (hf : ContMDiff _ _ _ _).comp
      (contMDiff_snd.prodMk contMDiff_fst)
  have hVfstAll : ContMDiff
      (𝓘(Real, Real).prod 𝓘(Real, Real)) (I.prod 𝓘(Real, E)) (7 : Nat)
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (Variation.Covariant.TwoParameterFields.varFst (I := I) f q.1 q.2) : TangentBundle I M)) := by
    have hbase := Curve.velocity_totalSpace_contMDiff
      (I := I) (M := M) (fun a b : Real ↦ f b a) hswap
    have hcomp := hbase.comp
      (contMDiff_snd.prodMk contMDiff_fst :
        ContMDiff (𝓘(Real, Real).prod 𝓘(Real, Real))
          (𝓘(Real, Real).prod 𝓘(Real, Real)) (7 : Nat)
          (fun q : Real × Real ↦ (q.2, q.1)))
    simpa only [Function.comp_def, Variation.Covariant.TwoParameterFields.varFst] using hcomp
  have hVfst : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) (I.prod 𝓘(Real, E)) 2
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f q.1 q.2) (Variation.Covariant.TwoParameterFields.varFst (I := I) f q.1 q.2) : TangentBundle I M))
      (0, s) := hVfstAll.contMDiffAt.of_le (by norm_num)
  have hDYdiff : DifferentiableAt Real
      (chartRepAt (I := I) (fun r : Real ↦ f 0 r)
        (fun r : Real ↦ covDerivAlong (I := I)
          (S.metric (T - s ^ 2)) (fun w : Real ↦ f 0 w)
          (fun w : Real ↦ lVelocity (I := I) (fun u : Real ↦ f u w) 0) r) s) s := by
    simpa only [lVelocity, Variation.Covariant.TwoParameterFields.varFst] using
      Variation.Covariant.cov_snd_diff_at (I := I) (S.metric (T - s ^ 2)) f
        (Variation.Covariant.TwoParameterFields.varFst (I := I) f) 0 s hVfst
  exact ⟨hcentral, hYdiff, hDYdiff⟩

end normedSpaceCompatibility




end DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.IsSmoothVariation
