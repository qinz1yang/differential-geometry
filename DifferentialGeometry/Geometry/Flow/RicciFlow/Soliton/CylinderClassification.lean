module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.RankOneModelCover
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ModelCoverCylinderClassification

public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry

open Curvature Curvature.DimensionThree

variable {E : Type} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
  {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem normalizedGradientRicciSoliton_isometry_trichotomy_of_rank_one
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 3)
    {x₀ : M} (hrank : metricCurvatureOperatorRankAt g x₀ hdim = 1) :
    (∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
        (𝓡 2).prod 𝓘(Real, Real), I⟯ M,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e = roundThreeCylinderShrinkerMetric ∧
      ∀ x, f (e x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ e : (RealProjectivePlane × Real) ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), I⟯ M,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e =
        (scaleMetric 2 (by norm_num)
          (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))).prod
            (euclideanMetric (E := Real)) ∧
      ∀ x, f (e x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, I⟯ M,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g
        (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
      ∀ x, f (e (cylinderDiagonalQuotientDiffeomorph x)) =
        cylinderDiagonalQuotientPotential x) := by
  obtain ⟨cover, hcover⟩ := exists_roundThreeCylinder_solitonModelCovering_of_rank_one h hdim hrank
  rcases solitonModelCovering_roundThreeCylinder_target_isometry_trichotomy hcover with
    ⟨_, e, _, hmetric, hpotential⟩ | ⟨_, e, _, hmetric, hpotential⟩ |
      ⟨_, e, _, hmetric, hpotential⟩
  · exact Or.inl ⟨e, hmetric, hpotential⟩
  · exact Or.inr (Or.inl ⟨e, hmetric, hpotential⟩)
  · exact Or.inr (Or.inr ⟨e, hmetric, hpotential⟩)

theorem normalizedGradientRicciSoliton_isometry_dichotomy_of_rank_one_of_exists_nonvanishing_top_form
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 3)
    {x₀ : M} (hrank : metricCurvatureOperatorRankAt g x₀ hdim = 1)
    (hΩ : ∃ Ω : DifferentialForm I M 3, ∀ x, Ω x ≠ 0) :
    (∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
        (𝓡 2).prod 𝓘(Real, Real), I⟯ M,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e = roundThreeCylinderShrinkerMetric ∧
      ∀ x, f (e x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, I⟯ M,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g
        (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
      ∀ x, f (e (cylinderDiagonalQuotientDiffeomorph x)) =
        cylinderDiagonalQuotientPotential x) := by
  obtain ⟨cover, hcover⟩ := exists_roundThreeCylinder_solitonModelCovering_of_rank_one h hdim hrank
  rcases solitonModelCovering_roundThreeCylinder_target_isometry_dichotomy_of_exists_nonvanishing_top_form
      hcover hΩ with
    ⟨_, e, _, hmetric, hpotential⟩ | ⟨_, e, _, hmetric, hpotential⟩
  · exact Or.inl ⟨e, hmetric, hpotential⟩
  · exact Or.inr ⟨e, hmetric, hpotential⟩

theorem normalizedGradientRicciSoliton_exists_roundThreeCylinder_solitonModelCovering_orientation
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 3)
    {x₀ : M} (hrank : Curvature.DimensionThree.metricCurvatureOperatorRankAt g x₀ hdim = 1) :
    ∃ cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → M,
      solitonModelCovering roundThreeCylinderShrinkerMetric
        roundThreeCylinderShrinkerPotential g f cover ∧
      ((∃ Ω : DifferentialForm I M 3, ∀ x, Ω x ≠ 0) ↔
        coveringDeckGroup cover ≠ DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup) := by
  obtain ⟨cover, hcover⟩ := exists_roundThreeCylinder_solitonModelCovering_of_rank_one (I := I) (g := g) (f := f) h hdim hrank
  exact ⟨cover, hcover, solitonModelCovering_roundThreeCylinder_exists_nonvanishing_top_form_iff (I := I) hcover⟩

theorem gradientRicciSoliton_isometry_dichotomy_of_rank_one_of_exists_nonvanishing_top_form
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {sigma : Real}
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    (hsigma : 0 < sigma)
    (hdim : Module.finrank Real E = 3)
    {x₀ : M} (hrank : metricCurvatureOperatorRankAt g x₀ hdim = 1)
    (hΩ : ∃ Ω : DifferentialForm I M 3, ∀ x, Ω x ≠ 0) :
    ∃! C : Real,
      (∀ x : M, metricScalarAt (I := I) g x +
        Operator.normGradSqFun (I := I) g f x - sigma * f x = C) ∧
      let gnorm := scaleMetric (I := I) sigma hsigma g
      let fnorm := f + ContMDiffMap.const (I := I)
        (I' := modelWithCornersSelf Real Real) (M := M) (n := ∞) (C / sigma)
      normalizedGradientRicciSoliton (I := I) gnorm fnorm ∧
    ((∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
        (𝓡 2).prod 𝓘(Real, Real), I⟯ M,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross gnorm e = roundThreeCylinderShrinkerMetric ∧
      ∀ x, fnorm (e x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, I⟯ M,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross gnorm
        (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
      ∀ x, fnorm (e (cylinderDiagonalQuotientDiffeomorph x)) =
        cylinderDiagonalQuotientPotential x)) := by
  obtain ⟨C, ⟨hC, hnormalized⟩, hunique⟩ :=
    gradientRicciSoliton_existsUnique_normalized (I := I) (g := g) (f := f)
      hcomplete hsol hsigma
  let gnorm : SmoothRiemannianMetric I M := scaleMetric (I := I) sigma hsigma g
  let fnorm : C^∞⟮I, M; Real⟯ := f + ContMDiffMap.const (I := I)
    (I' := modelWithCornersSelf Real Real) (M := M) (n := ∞) (C / sigma)
  have hn : normalizedGradientRicciSoliton (I := I) gnorm fnorm := hnormalized
  have hrank' : metricCurvatureOperatorRankAt gnorm x₀ hdim = 1 :=
    (metricCurvatureOperatorRankAt_scaleMetric (I := I) sigma hsigma g x₀ hdim).trans hrank
  have hclassification :=
    normalizedGradientRicciSoliton_isometry_dichotomy_of_rank_one_of_exists_nonvanishing_top_form
      (I := I) (g := gnorm) (f := fnorm) (x₀ := x₀) hn hdim hrank' hΩ
  exact ⟨C, ⟨hC, hn, hclassification⟩, fun D hD => hunique D ⟨hD.1, hD.2.1⟩⟩

end DifferentialGeometry.Geometry
