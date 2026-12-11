module

public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.CovariantTrace
public import DifferentialGeometry.Geometry.Boundary.SublevelMetric
public import DifferentialGeometry.Topology.Morse.SublevelTangentSection

@[expose] public section

namespace DifferentialGeometry.Analysis.Integration.DivergenceTheorem

open Bundle Geometry.Operator Geometry.Curvature
open scoped _root_.Manifold ContDiff

noncomputable section

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M]

private def strictSublevelOpen (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    TopologicalSpace.Opens M := ⟨{x | f x < a}, isOpen_lt hf.continuous continuous_const⟩

private def sublevelInteriorOpen (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    TopologicalSpace.Opens (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
  ⟨{x | f x.1 < a}, isOpen_lt (hf.continuous.comp continuous_subtype_val) continuous_const⟩

private def strictSublevelDiffeomorph (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    sublevelInteriorOpen I f a hf ≃ₘ⟮modelWithCornersEuclideanHalfSpace (m + 1), I⟯
      strictSublevelOpen I f a hf := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  refine
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, le_of_lt (show f y.1 < a from y.2)⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff (strictSublevelOpen I f a hf) _).mp
    exact (DifferentialGeometry.Topology.Morse.contMDiff_manifoldSublevelEuclideanInclusion I f a hf hreg).comp contMDiff_subtype_val
  · apply (ContMDiff.subtypeVal_comp_iff (sublevelInteriorOpen I f a hf) _).mp
    have hs := DifferentialGeometry.Topology.Morse.contMDiff_sublevelCorestrict I f a hf hreg
      (Subtype.val : strictSublevelOpen I f a hf → M) contMDiff_subtype_val
      (fun x => le_of_lt (show f x.1 < a from x.2))
    exact (DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanDiffeomorph I f a hf hreg).contMDiff.comp hs

private theorem mfderiv_strictSublevelDiffeomorph (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    ∀ x : sublevelInteriorOpen I f a hf,
      mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I
        (strictSublevelDiffeomorph I f a hf hreg) x =
      mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I
        (Subtype.val : DifferentialGeometry.Topology.Morse.SublevelSpace f a → M) x.1 := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  intro x
  let Φ := strictSublevelDiffeomorph I f a hf hreg
  have hΦ := (Φ.contMDiff x).mdifferentiableAt (by simp)
  have hi := (DifferentialGeometry.Topology.Morse.contMDiff_manifoldSublevelEuclideanInclusion I f a hf hreg x.1).mdifferentiableAt (by simp)
  have hleft := mfderiv_comp x (hasMFDerivAt_subtype_val (strictSublevelOpen I f a hf) (Φ x)).mdifferentiableAt hΦ
  have hright := mfderiv_comp x hi (hasMFDerivAt_subtype_val (sublevelInteriorOpen I f a hf) x).mdifferentiableAt
  rw [mfderiv_subtype_val] at hleft hright
  change mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I
    (fun x : sublevelInteriorOpen I f a hf => x.1.1) x = _ at hleft hright
  have hc := hleft.symm.trans hright
  change (ContinuousLinearMap.id ℝ (DifferentialGeometry.Topology.Morse.MorseModel (m + 1))).comp
    (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I Φ x) =
    (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I
      (Subtype.val : DifferentialGeometry.Topology.Morse.SublevelSpace f a → M) x.1).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))) at hc
  ext v
  exact congrArg (fun L => L v) hc

private theorem sublevelMetric_restrictInterior_eq_pullback [T2Space M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg).restrictOpen (sublevelInteriorOpen I f a hf) =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g.restrictOpen (strictSublevelOpen I f a hf))
        (strictSublevelDiffeomorph I f a hf hreg) := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [SmoothRiemannianMetric.restrictOpen_inner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
    SmoothRiemannianMetric.restrictOpen_inner]
  change g.inner x.1.1
    (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I
      (Subtype.val : DifferentialGeometry.Topology.Morse.SublevelSpace f a → M) x.1 v)
    (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I
      (Subtype.val : DifferentialGeometry.Topology.Morse.SublevelSpace f a → M) x.1 w) = _
  rw [mfderiv_strictSublevelDiffeomorph]
  rfl

private theorem divergence_sublevelTangentSection_of_lt [T2Space M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x)
    (X : Cₛ^∞⟮I; DifferentialGeometry.Topology.Morse.MorseModel (m + 1), (TangentSpace I : M → Type)⟯) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    ∀ x : DifferentialGeometry.Topology.Morse.SublevelSpace f a, f x.1 < a →
      WithBoundary.Divergence.divergenceGWithBoundary (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg)
        (DifferentialGeometry.Topology.Morse.sublevelTangentSection I f a hf hreg X) x = WithBoundary.Divergence.divergenceGWithBoundary g X x.1 := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  intro x hx
  let U := strictSublevelOpen I f a hf
  let V := sublevelInteriorOpen I f a hf
  let Φ := strictSublevelDiffeomorph I f a hf hreg
  let Xs := DifferentialGeometry.Topology.Morse.sublevelTangentSection I f a hf hreg X
  let XV := restrictOpenTangentSection V Xs
  let XU := restrictOpenTangentSection U X
  let y : V := ⟨x, hx⟩
  have hX : pushFwdSectionCross Φ XV = XU := by
    apply DFunLike.ext
    intro z
    obtain ⟨w, rfl⟩ := Φ.surjective z
    change pushFwdSectionCross Φ XV (Φ w) = XU (Φ w)
    rw [pushFwdSectionCross_apply_at_image]
    change mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I Φ w
      (XV w) = XU (Φ w)
    rw [mfderiv_strictSublevelDiffeomorph]
    dsimp only [XV, XU]
    rw [restrictOpenTangentSection_apply, restrictOpenTangentSection_apply]
    change mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I
      (Subtype.val : DifferentialGeometry.Topology.Morse.SublevelSpace f a → M) w.1 (Xs w.1) = X w.1.1
    exact DifferentialGeometry.Topology.Morse.mfderiv_sublevelTangentSection I f a hf hreg X w.1
  have hleft :
      WithBoundary.Divergence.divergenceGWithBoundary ((DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg).restrictOpen V)
        (restrictOpenTangentSection V Xs) y =
      WithBoundary.Divergence.divergenceGWithBoundary (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg) Xs y.1 := by
    rw [WithBoundary.Divergence.divergence_g_with_boundary_eq_divergence_metricCov,
      WithBoundary.Divergence.divergence_g_with_boundary_eq_divergence_metricCov]
    exact divergence_metricCov_restrictOpen (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg) V Xs y
  have hright :
      WithBoundary.Divergence.divergenceGWithBoundary (g.restrictOpen U) (restrictOpenTangentSection U X)
        (Φ y) =
      WithBoundary.Divergence.divergenceGWithBoundary g X (Φ y).1 := by
    rw [WithBoundary.Divergence.divergence_g_with_boundary_eq_divergence_metricCov,
      WithBoundary.Divergence.divergence_g_with_boundary_eq_divergence_metricCov]
    exact divergence_metricCov_restrictOpen g U X (Φ y)
  have hmid :
      WithBoundary.Divergence.divergenceGWithBoundary
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g.restrictOpen U) Φ) XV y =
      WithBoundary.Divergence.divergenceGWithBoundary (g.restrictOpen U) (pushFwdSectionCross Φ XV) (Φ y) := by
    rw [WithBoundary.Divergence.divergence_g_with_boundary_eq_divergence_metricCov,
      WithBoundary.Divergence.divergence_g_with_boundary_eq_divergence_metricCov]
    exact divergence_metricCov_pullbackCross (g.restrictOpen U) Φ XV y
  rw [hX, ← sublevelMetric_restrictInterior_eq_pullback I g f a hf hreg] at hmid
  exact hleft.symm.trans (hmid.trans hright)

theorem divergence_sublevelTangentSection [T2Space M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x)
    (X : Cₛ^∞⟮I; DifferentialGeometry.Topology.Morse.MorseModel (m + 1), (TangentSpace I : M → Type)⟯) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    ∀ x : DifferentialGeometry.Topology.Morse.SublevelSpace f a,
      WithBoundary.Divergence.divergenceGWithBoundary (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg)
        (DifferentialGeometry.Topology.Morse.sublevelTangentSection I f a hf hreg X) x = WithBoundary.Divergence.divergenceGWithBoundary g X x.1 := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  intro x
  have hleft := (WithBoundary.Divergence.divergence_g_with_boundary_contMDiff (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg)
    (DifferentialGeometry.Topology.Morse.sublevelTangentSection I f a hf hreg X)).continuous.continuousAt (x := x)
  have hright := ((WithBoundary.Divergence.divergence_g_with_boundary_contMDiff g X).continuous.comp
    continuous_subtype_val).continuousAt (x := x)
  by_contra hne
  have hev := (hleft.sub hright).eventually_ne (sub_ne_zero.mpr hne)
  obtain ⟨y, hy, hyint⟩ := mem_closure_iff_nhds.mp
    ((modelWithCornersEuclideanHalfSpace (m + 1)).dense_interior (M := DifferentialGeometry.Topology.Morse.SublevelSpace f a) x) _ hev
  apply hy
  apply sub_eq_zero.mpr
  exact divergence_sublevelTangentSection_of_lt I g f a hf hreg X y
    ((DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isInteriorPoint_iff I f a hf hreg y).mp hyint)

end

end DifferentialGeometry.Analysis.Integration.DivergenceTheorem
