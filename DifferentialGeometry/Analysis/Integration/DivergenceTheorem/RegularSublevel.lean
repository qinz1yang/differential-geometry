module

public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.SublevelDivergence
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.BoundaryContribution.WeightedStokes
public import DifferentialGeometry.Analysis.Integration.Measure.SublevelSurface
public import DifferentialGeometry.Analysis.Integration.Measure.SublevelVolume
public import DifferentialGeometry.Geometry.Boundary.SublevelNormal

@[expose] public section

namespace DifferentialGeometry.Analysis.Integration.DivergenceTheorem

open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence Geometry.Operator MeasureTheory Bundle
open DifferentialGeometry.Geometry.Operator.DirectionalDerivative
open scoped _root_.Manifold ContDiff

noncomputable section

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance (f : M → ℝ) (a : ℝ) : MeasurableSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
  borel (DifferentialGeometry.Topology.Morse.SublevelSpace f a)
private local instance (f : M → ℝ) (a : ℝ) : BorelSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) := ⟨rfl⟩
private local instance (f : M → ℝ) (a : ℝ) : MeasurableSpace (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) :=
  borel (DifferentialGeometry.Topology.Morse.LevelSetSpace f a)
private local instance (f : M → ℝ) (a : ℝ) : BorelSpace (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) := ⟨rfl⟩

theorem integral_mul_divergence_sublevelMetric_add_tangentSectionAction_eq_levelSet_flux
    (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
    letI : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    letI : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) :=
      (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
    ∀ (X : Cₛ^∞⟮modelWithCornersEuclideanHalfSpace (m + 1); EuclideanSpace ℝ (Fin (m + 1)),
        (TangentSpace (modelWithCornersEuclideanHalfSpace (m + 1)) : DifferentialGeometry.Topology.Morse.SublevelSpace f a → Type)⟯)
      (u : DifferentialGeometry.Topology.Morse.SublevelSpace f a → ℝ),
      ContMDiff (modelWithCornersEuclideanHalfSpace (m + 1)) 𝓘(ℝ, ℝ) ∞ u → HasCompactSupport u →
      ∫ x, u x * divergenceGWithBoundary (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg) X x + tangentSectionAction X u x
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace (m + 1))
          (M := DifferentialGeometry.Topology.Morse.SublevelSpace f a) (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg)) =
      ∫ y : DifferentialGeometry.Topology.Morse.LevelSetSpace f a,
        u ⟨y.1, le_of_eq y.2⟩ * (Real.sqrt (normGradSqFun g f y.1))⁻¹ * mvfderiv I f y.1
          (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I
            (fun x : DifferentialGeometry.Topology.Morse.SublevelSpace f a => x.1) ⟨y.1, le_of_eq y.2⟩ (X ⟨y.1, le_of_eq y.2⟩))
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
          (M := DifferentialGeometry.Topology.Morse.LevelSetSpace f a) (DifferentialGeometry.Geometry.Boundary.levelSetMetric I g f a hf hreg)) := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
  let : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  let : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) :=
    (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
  intro X u hu huc
  have hs := WithBoundary.BoundaryContribution.integral_mul_divergence_g_with_boundary_add_tangentSectionAction_eq_surfaceMeasure_flux
    (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg) X hu huc
  have ht := Integration.Measure.integral_surfaceMeasure_sublevelMetric_eq I g f a hf hreg
    (fun x => u x.1 * (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg).inner x.1
      (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg) x) (X x.1))
  refine (hs.trans ht).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [DifferentialGeometry.Geometry.Boundary.sublevelMetric_outwardNormal_inner]
  exact (mul_assoc _ _ _).symm

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_sublevel_mul_divergence_add_tangentSectionAction_eq_levelSet_flux
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x)
    (X : Cₛ^∞⟮I; DifferentialGeometry.Topology.Morse.MorseModel (m + 1), (TangentSpace I : M → Type)⟯)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (huc : HasCompactSupport (fun x : DifferentialGeometry.Topology.Morse.SublevelSpace f a => u x.1)) :
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
    letI : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) :=
      (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
    (∫ x in {x | f x ≤ a}, u x * Local.Formula.divergenceG g X x + tangentSectionAction X u x
      ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ y : DifferentialGeometry.Topology.Morse.LevelSetSpace f a, u y.1 * (Real.sqrt (normGradSqFun g f y.1))⁻¹ * mvfderiv I f y.1 (X y.1)
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
          (M := DifferentialGeometry.Topology.Morse.LevelSetSpace f a) (DifferentialGeometry.Geometry.Boundary.levelSetMetric I g f a hf hreg)) := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
  let : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  let : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) :=
    (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
  let Xs := DifferentialGeometry.Topology.Morse.sublevelTangentSection I f a hf hreg X
  let us : DifferentialGeometry.Topology.Morse.SublevelSpace f a → ℝ := fun x => u x.1
  have hus : ContMDiff (modelWithCornersEuclideanHalfSpace (m + 1)) 𝓘(ℝ, ℝ) ∞ us :=
    hu.comp (DifferentialGeometry.Topology.Morse.contMDiff_manifoldSublevelEuclideanInclusion I f a hf hreg)
  have hs := integral_mul_divergence_sublevelMetric_add_tangentSectionAction_eq_levelSet_flux
    I g f a hf hreg Xs us hus huc
  have hleft : (fun x : DifferentialGeometry.Topology.Morse.SublevelSpace f a =>
      us x * divergenceGWithBoundary (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg) Xs x + tangentSectionAction Xs us x) =
      (fun x : DifferentialGeometry.Topology.Morse.SublevelSpace f a => u x.1 * Local.Formula.divergenceG g X x.1 + tangentSectionAction X u x.1) := by
    funext x
    rw [divergence_sublevelTangentSection I g f a hf hreg X,
      divergence_g_with_boundary_eq_divergence_g_of_isInteriorPoint g X BoundarylessManifold.isInteriorPoint]
    have ha := DifferentialGeometry.Topology.Morse.mvfderiv_sublevelTangentSection I f a hf hreg X u x
      (hu x.1 |>.mdifferentiableAt (by simp))
    exact congrArg (fun z => u x.1 * Local.Formula.divergenceG g X x.1 + z) ha
  rw [hleft] at hs
  have hv := Integration.Measure.integral_sublevelMetric_eq_setIntegral I g f a hf hreg
    (fun x => u x * Local.Formula.divergenceG g X x + tangentSectionAction X u x)
  refine (hv.symm.trans hs).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [DifferentialGeometry.Topology.Morse.mfderiv_sublevelTangentSection I f a hf hreg X]

theorem integral_lt_sublevel_laplacian_eq_levelSet_normGrad_of_isCompact
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (a : ℝ)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x)
    (hcompact : IsCompact {x : M | f x ≤ a}) :
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a f.contMDiff hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a f.contMDiff hreg
    letI : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) :=
      (isClosed_eq f.contMDiff.continuous continuous_const).sigmaCompactSpace
    (∫ x in {x | f x < a}, ΔG g f x
      ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ y : DifferentialGeometry.Topology.Morse.LevelSetSpace f a, Real.sqrt (normGradSqFun g f y.1)
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
          (M := DifferentialGeometry.Topology.Morse.LevelSetSpace f a) (DifferentialGeometry.Geometry.Boundary.levelSetMetric I g f a f.contMDiff hreg)) := by
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a f.contMDiff hreg
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a f.contMDiff hreg
  let : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) :=
    (isClosed_eq f.contMDiff.continuous continuous_const).sigmaCompactSpace
  have hμ : (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g).restrict
      {x | f x < a} =
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g).restrict {x | f x ≤ a} := by
    apply Measure.restrict_congr_set
    have hae := measure_eq_zero_iff_ae_notMem.mp
      (Integration.Measure.riemannianVolumeMeasure_levelSet_eq_zero I g f a f.contMDiff hreg)
    filter_upwards [hae] with x hx
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hx⟩
  rw [hμ]
  have hs : (∫ x in {x | f x ≤ a}, Local.Formula.divergenceG g (gradG g f) x
      ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ y : DifferentialGeometry.Topology.Morse.LevelSetSpace f a, (Real.sqrt (normGradSqFun g f y.1))⁻¹ *
        mvfderiv I f y.1 ((gradG g f) y.1)
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
          (M := DifferentialGeometry.Topology.Morse.LevelSetSpace f a) (DifferentialGeometry.Geometry.Boundary.levelSetMetric I g f a f.contMDiff hreg)) := by
    let : CompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) := isCompact_iff_compactSpace.mp hcompact
    have hs0 := integral_sublevel_mul_divergence_add_tangentSectionAction_eq_levelSet_flux
      I g f a f.contMDiff hreg (gradG g f) (fun _ => 1) contMDiff_const
      (HasCompactSupport.of_compactSpace _)
    simpa only [one_mul, Global.tangentSectionAction_const, add_zero] using hs0
  refine hs.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  have hgrad : mvfderiv I f y.1 (gradG g f y.1) = normGradSqFun g f y.1 := by
    change mvfderiv I f y.1 (gradientFun g f y.1) = _
    exact (inner_gradientFun g f y.1 (gradientFun g f y.1)).symm
  rw [hgrad]
  have hn := normGradSqFun_nonneg g f y.1
  calc
    _ = (Real.sqrt (normGradSqFun g f y.1))⁻¹ *
        (Real.sqrt (normGradSqFun g f y.1) * Real.sqrt (normGradSqFun g f y.1)) :=
      congrArg (fun z => (Real.sqrt (normGradSqFun g f y.1))⁻¹ * z)
        (Real.mul_self_sqrt hn).symm
    _ = _ := by
      by_cases hzero : Real.sqrt (normGradSqFun g f y.1) = 0
      · simp only [hzero, inv_zero, mul_zero]
      · rw [← mul_assoc, inv_mul_cancel₀ hzero, one_mul]

end

end DifferentialGeometry.Analysis.Integration.DivergenceTheorem
