module

public import DifferentialGeometry.Geometry.Curvature.PositiveSectionalRicci
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.CurvatureLine
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.CurvatureScalar
public import DifferentialGeometry.Geometry.Thurston.FoldDescent
public import DifferentialGeometry.Geometry.Thurston.ModelAtlas.Descent
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
public import DifferentialGeometry.Geometry.Thurston.NonnegativeClassificationProof
public import DifferentialGeometry.Topology.Covering.UniversalCover
public import DifferentialGeometry.Geometry.Metric.Quotient
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.SurfaceIsometryInvariantRoundMetric
public import DifferentialGeometry.Geometry.Thurston.NonnegativeGeometrizes
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.DimensionThree.PositiveRicci.Classification
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorPositiveSectional
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRankNaturality
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorVanishing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.FlowLimit
public import DifferentialGeometry.Geometry.Metric.ProductIsometry

public section

set_option autoImplicit false


open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
open DifferentialGeometry.Geometry.Metric.Product
open DifferentialGeometry.Geometry.Thurston.SphereLine
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CI" => SpatialNeckCylinderModel
local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2
local notation "MM3" => DifferentialGeometry.Topology.Morse.MorseModel 3

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem exists_sphericalStructure_of_hasPositiveSectionalCurvature
    (g : SmoothRiemannianMetric (𝓡 3) M) (hpos : hasPositiveSectionalCurvature g) :
    ∃ G : GeometricStructure (𝓡 3) M, G.model = .spherical := by
  have hric : positiveRicciMetric g :=
    HasPositiveSectionalCurvature.positive_ricci_metric hpos (by simp)
  have hM : DifferentialGeometry.Topology.ThreeManifold.isClosedThreeManifold (I := 𝓡 3)
      (M := M) := ⟨inferInstance, inferInstance, inferInstance, by simp⟩
  obtain ⟨g₁, c, hc, hg₁⟩ :=
    Perelman.DimensionThree.PositiveRicci.hamilton_admits_constant_positive_sectional_curvature
      hM ⟨g, hric⟩
  let g₂ := scaleMetric c hc g₁
  have hcs : HasConstantSectionalCurvature g₂ 1 := by
    rw [hasConstantSectionalCurvature_iff]
    intro x X Y
    rw [DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale, hg₁ x X Y]
    simp only [g₂, scaleMetric, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hg := DifferentialGeometry.RiemannianMetricComplete.of_compact g₂
  exact ⟨⟨.spherical, g₂, hg, hasThurstonAtlas_spherical_of_hasConstantSectionalCurvature g₂ hg hcs,
    fun h => by cases h⟩, rfl⟩

theorem exists_sphericalProductStructure_of_parallelLine
    (g : SmoothRiemannianMetric morseModelThree M)
    (S : ContMDiffVectorSubbundle (I := morseModelThree) (F := MM3)
      (V := TangentSpace morseModelThree) (n := (∞ : WithTop ℕ∞)))
    (hS : S.rank = 1) (hpar : Connection.IsParallelSubmoduleFamily g S.fiber)
    (hscal : ∀ x, 0 < metricScalarAt g x) :
    ∃ G : GeometricStructure (𝓡 3) M, G.model = .sphericalProduct := by
  let J := morseModelThree
  let idJ : M ≃ₘ⟮𝓡 3, J⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv (𝓡 3) M
    morseEquivThree
  have : IsManifold morseModelThree 1 M := inferInstance
  have hg : DifferentialGeometry.RiemannianMetricComplete g :=
    DifferentialGeometry.RiemannianMetricComplete.of_compact g
  let : LocallyPathConnectedSpace E3 := J.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E3 M
  let : DifferentialGeometry.Topology.Covering.SemilocallySimplyConnectedSpace M :=
    DifferentialGeometry.Topology.Covering.manifold_semilocallySimplyConnectedSpace (I := J)
  let : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  have : IsManifold J 1 (UniversalCover M) := inferInstance
  obtain ⟨N, topN, csN, mfdN, t2N, σN, h, hconn, hsc, hcompl, F, -, hiso⟩ :=
    exists_global_product_diffeomorph_of_parallel_line (I := J) (M := M) (m := 2) g hg S hS
      hpar
  let : TopologicalSpace N := topN
  let : ChartedSpace MM2 N := csN
  let : IsManifold 𝓘(ℝ, MM2) ∞ N := mfdN
  let : T2Space N := t2N
  let : SigmaCompactSpace N := σN
  let : ConnectedSpace N := hconn
  let : SimplyConnectedSpace N := hsc
  have : IsManifold 𝓘(ℝ, MM2) 1 N := inferInstance
  have : IsManifold (𝓘(ℝ, MM2).prod 𝓘(ℝ, ℝ)) 1 (N × ℝ) := inferInstance
  have : IsManifold (𝓡 2) ∞ SpatialNeckSphere := inferInstance
  have : IsManifold CI ∞ SpatialNeckCylinder := inferInstance
  have : T2Space SpatialNeckSphere := inferInstance
  have : T2Space SpatialNeckCylinder := inferInstance
  have hprod : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (liftedMetric (I := J) g) F =
      h.prod (DifferentialGeometry.euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z u v
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.prod_inner]
    have hflat : (DifferentialGeometry.euclideanMetric (E := ℝ)).inner z.2 u.2 v.2 = u.2 * v.2 := by
      change inner ℝ u.2 v.2 = _
      exact mul_comm v.2 u.2
    rw [hflat]
    exact hiso z.1 z.2 u.1 v.1 u.2 v.2
  have hdim2 : Module.finrank ℝ MM2 = 2 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  let : CompleteSpace MM3 := FiniteDimensional.completeSpace ℝ _
  let : CompleteSpace MM2 := FiniteDimensional.completeSpace ℝ _
  have hfactor : ∀ y : N, metricScalarAt h y = metricScalarAt g (UniversalCover.proj (F (y, 0))) := by
    intro y
    have hprod' : metricScalarAt (h.prod (DifferentialGeometry.euclideanMetric (E := ℝ))) (y, (0 : ℝ)) =
        metricScalarAt h y := by
      rw [metricScalarAt_productMetric,
        metricScalarAt_eq_zero_of_finrank_le_one (DifferentialGeometry.euclideanMetric (E := ℝ)) (by simp), add_zero]
    have hpull := DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricScalar_cross
      (I := (𝓘(ℝ, MM2)).prod 𝓘(ℝ, ℝ)) (J := J) (g := liftedMetric g) (Phi := F) (x := (y, 0))
    have hs := congrArg
      (fun q : SmoothRiemannianMetric ((𝓘(ℝ, MM2)).prod 𝓘(ℝ, ℝ)) (N × ℝ) =>
        metricScalarAt q (y, 0)) hprod
    rw [hprod'] at hs
    exact hs.symm.trans (hpull.trans (metricScalarAt_lifted g (F (y, 0))))
  have hposN : ∀ y, 0 < metricScalarAt h y := fun y => (hfactor y).symm ▸ hscal _
  have hcont : Continuous (metricScalarAt g) := (metricScalar_smooth g).continuous
  obtain ⟨x₁, -, hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set M).Nonempty) hcont.continuousOn
  have hRic : Comparison.BonnetMyers.RicciBoundedBelow h
      (((Module.finrank ℝ MM2 : ℝ) - 1) * (metricScalarAt g x₁ / 2)) := by
    intro y v
    rw [hdim2]
    norm_num
    rw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two h hdim2]
    have hlower : metricScalarAt g x₁ ≤ metricScalarAt h y := by
      rw [hfactor y]
      exact hmin (Set.mem_univ _)
    have hinner : 0 ≤ h.inner y v v := by
      by_cases hv : v = 0
      · subst v
        simp
      · exact (h.pos y v hv).le
    exact mul_le_mul_of_nonneg_right (by linarith only [hlower]) hinner
  let : NeZero (Module.finrank ℝ MM2) := ⟨by rw [hdim2]; norm_num⟩
  let : CompactSpace N := Comparison.BonnetMyers.bonnet_myers_compactSpace_of_complete_metric h
    hcompl (by rw [hdim2]) (by linarith only [hscal x₁]) hRic
  obtain ⟨h₁, hsec₁, hinv₁⟩ := DifferentialGeometry.Geometry.exists_isometryInvariant_roundMetric h hposN
  obtain ⟨Φ, hΦ⟩ := exists_isometry_round_sphere_of_constant_positive_sectional_curvature
    (I := 𝓘(ℝ, MM2)) (M := N) (n := 2) (by norm_num) hdim2 h₁ 1 one_pos hsec₁
  let Φ' : N ≃ₘ⟮𝓘(ℝ, MM2), 𝓡 2⟯ SpatialNeckSphere := Φ
  have hΦ' : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (roundMetric (E := E3) (n := 2)) Φ' = h₁ := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    simpa only [one_mul] using hΦ x v w
  have hround : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h₁ Φ'.symm = roundMetric (E := E3) (n := 2) :=
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hΦ'
  let P : SmoothRiemannianMetric (𝓘(ℝ, MM2).prod 𝓘(ℝ, ℝ)) (N × ℝ) :=
    h₁.prod (DifferentialGeometry.euclideanMetric (E := ℝ))
  let gU : SmoothRiemannianMetric J (UniversalCover M) := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross P F.symm
  have hgUF : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross gU F = P := by
    exact (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_symm_eq_iff.mp rfl :
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross gU F.symm.symm = P)
  let A : SpatialNeckCylinder ≃ₘ⟮CI, 𝓘(ℝ, MM2).prod 𝓘(ℝ, ℝ)⟯ (N × ℝ) :=
    Φ'.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  let Ψ : SpatialNeckCylinder ≃ₘ⟮CI, J⟯ UniversalCover M := A.trans F
  have hΨ : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross gU Ψ = sphericalProductModelMetric := by
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, hgUF, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_prodCongr,
      hround, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl, sphericalProductModelMetric_eq_prod]
  have hatlas : HasThurstonAtlas gU .sphericalProduct :=
    ModelAtlas.of_surjective_localDiffeomorph sphericalProductModelMetric gU
      Ψ.isLocalDiffeomorph Ψ.surjective fun x v w => by
        have hx := congrArg
          (fun q : SmoothRiemannianMetric CI SpatialNeckCylinder => q.inner x v w) hΨ
        simpa only [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner] using hx
  have hdeck : ∀ a : FundamentalGroup M (default : M),
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric gU (deckDiffeo (I := J) a) = gU := by
    intro a
    let D : UniversalCover M ≃ₘ⟮J, J⟯ UniversalCover M := deckDiffeo (I := J) a
    have hD : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (liftedMetric (I := J) g) D =
        liftedMetric (I := J) g := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
      exact deck_inner g a x v w
    let Θ : (N × ℝ) ≃ₘ⟮𝓘(ℝ, MM2).prod 𝓘(ℝ, ℝ),
        𝓘(ℝ, MM2).prod 𝓘(ℝ, ℝ)⟯ (N × ℝ) := F.trans (D.trans F.symm)
    have hFsym : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h.prod (DifferentialGeometry.euclideanMetric (E := ℝ))) F.symm =
        liftedMetric (I := J) g :=
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hprod
    have hΘ : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h.prod (DifferentialGeometry.euclideanMetric (E := ℝ))) Θ =
        h.prod (DifferentialGeometry.euclideanMetric (E := ℝ)) := by
      rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, ← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, hFsym,
        hD, hprod]
    obtain ⟨φ, ψ, hΘeq, hφ, hψ⟩ :=
      DifferentialGeometry.Geometry.Metric.exists_prod_isometries_of_scalar_ne_zero h hdim2 (fun y => (hposN y).ne') Θ hΘ
    have hPΘ : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross P Θ = P := by
      rw [hΘeq, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_prodCongr,
        DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
        DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric, hinv₁ φ hφ, hψ]
    have hrel : D.trans F.symm = F.symm.trans Θ := by
      apply Diffeomorph.ext
      intro z
      change F.symm (D z) = F.symm (D (F (F.symm z)))
      rw [F.apply_symm_apply]
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
    change DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross P F.symm) D = gU
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, hrel, ← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, hPΘ]
  have hcompat := metricFiberCompatible_proj_of_deck_invariant (I := J) gU hdeck
  let : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let G₀ : GeometricStructure J M :=
    GeometricStructure.ofFold gU hatlas (by decide) UniversalCover.proj (proj_localDiffeo (I := J))
    DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected hcompat
      (foldMetric_complete_of_compact _ _ _ _ _)
  exact ⟨G₀.pullback idJ, rfl⟩

theorem exists_geometricStructure_of_sectional_nonneg (g : SmoothRiemannianMetric (𝓡 3) M)
    (hsec : ∀ x (v w : TangentSpace (𝓡 3) x), 0 ≤ metricRm04StandardAt g x v w w v) :
    ∃ G : GeometricStructure (𝓡 3) M,
      G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  obtain ⟨T, ⟨P⟩⟩ := flow_to_seed (I := 𝓡 3) (M := M) g
  have hT := P.time_pos
  have hinit : ∀ x, metricAlgebraicCurvatureTensorAt (P.S.metric 0) x ∈
      algebraicCurvatureOperatorNonnegativeCone := by
    intro x
    have h0 : P.S.metric 0 = g := P.start
    rw [h0]
    exact (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
      g x hdim).mpr (hsec x)
  have hpres := metric_curvature_operator_nonnegative_preserved
    (smoothOfSolution P.S P.isSolution) (fun _ => hdim) (T := T / 2) (by linarith only [hT])
    (fun r hr => ⟨by linarith only [hr.1, hT], by linarith only [hr.2, hT]⟩) (fun r hr => ⟨by linarith only [hr.1, hT], by linarith only [hr.2, hT]⟩) hinit
  have hR : ∀ r ∈ Set.Icc (T / 4) (T / 2), ∀ x,
      (⟨metricRm04At (P.S.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (P.S.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := 𝓡 3) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := 𝓡 3) (M := M) :=
    fun r hr x => hpres r ⟨by linarith only [hr.1, hT], hr.2⟩ x
  have hst : T / 4 < T / 2 := by linarith only [hT]
  have hreg : Set.Icc (T / 4) (T / 2) ⊆
      (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T P.time_pos).regular :=
    fun r hr => ⟨by linarith only [hr.1, hT], by linarith only [hr.2, hT]⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  let gt := P.S.metric (T / 2)
  have hcone : ∀ x, metricAlgebraicCurvatureTensorAt gt x ∈
      algebraicCurvatureOperatorNonnegativeCone := fun x => hR (T / 2) ⟨hst.le, le_rfl⟩ x
  have heq := curvatureOperatorImageAt_finrank_eq_at_later_time P.S P.isSolution hdim hst hreg hR
  rcases curvatureOperatorImageAt_finrank_trichotomy_at_later_time P.S P.isSolution hdim hst hreg
    hR x₀ with h0 | h1 | h3
  · obtain ⟨G, hG⟩ := exists_euclideanStructure_of_metricRm04At_eq_zero gt fun x => by
      apply DimensionThree.metricRm04At_eq_zero_of_curvatureOperatorEndomorphismAt_eq_zero gt x hdim
      have hx := (heq x x₀).trans h0
      exact ContinuousLinearMap.coe_injective
        (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hx))
    exact ⟨G, Or.inr (Or.inr hG)⟩
  · let idJ : M ≃ₘ⟮𝓡 3, morseModelThree⟯ M :=
      ContinuousLinearEquiv.toTransContinuousLinearEquiv (𝓡 3) M morseEquivThree
    let : CompleteSpace MM3 := FiniteDimensional.completeSpace ℝ _
    have hdimJ : Module.finrank ℝ MM3 = 3 := by
      simp [DifferentialGeometry.Topology.Morse.MorseModel]
    let : NeZero (Module.finrank ℝ MM3) := ⟨by rw [hdimJ]; norm_num⟩
    let S' := P.S.pullback idJ.symm
    have hS' : IsSolutionOn S' _ := IsSolutionOn.pullback P.S P.isSolution idJ.symm
    have hR' : ∀ r ∈ Set.Icc (T / 4) (T / 2), ∀ x,
        (⟨metricRm04At (S'.metric r) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S'.metric r) x⟩ :
            algebraicCurvatureTensorSubmodule (I := morseModelThree) (M := M) x) ∈
              algebraicCurvatureOperatorNonnegativeCone (I := morseModelThree) (M := M) := by
      intro r hr x
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
        _ x hdimJ).mpr
      intro v w
      change 0 ≤ metricRm04StandardAt
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (P.S.metric r) idJ.symm) x v w w v
      rw [metricRm04Standard_pullbackCross]
      exact (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
        _ _ hdim).mp (hR r hr _) _ _
    have h1' : Module.finrank ℝ (curvatureOperatorImageAt (S'.metric (T / 2)) x₀
        ⟨metricRm04At (S'.metric (T / 2)) x₀,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S'.metric (T / 2)) x₀⟩) =
        1 := by
      have hnat := DimensionThree.metricCurvatureOperatorRankAt_localPull
        (P.S.metric (T / 2)) idJ.symm idJ.symm.isLocalDiffeomorph x₀ hdimJ hdim
      have e1 := metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank
        (S'.metric (T / 2)) x₀ hdimJ
      have e2 := metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank
        (P.S.metric (T / 2)) x₀ hdim
      have e3 : S'.metric (T / 2) = localPullMetric (P.S.metric (T / 2))
          idJ.symm idJ.symm.isLocalDiffeomorph :=
        DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric _ _
      rw [← e1, e3]
      exact hnat.trans (e2.trans h1)
    obtain ⟨L, hLrank, -, hLpar⟩ :=
      exists_parallel_curvatureOperatorImageLine_at_later_time S' hS' hdimJ hst hreg hR' h1'
    obtain ⟨G, hG⟩ := exists_sphericalProductStructure_of_parallelLine (S'.metric (T / 2))
      L hLrank hLpar
      (metricScalarAt_pos_of_curvatureOperatorImage_rank_eq_one_at_later_time S' hS' hdimJ hst
        hreg hR' h1')
    exact ⟨G, Or.inr (Or.inl hG)⟩
  · obtain ⟨G, hG⟩ := exists_sphericalStructure_of_hasPositiveSectionalCurvature gt
      fun x v w hvw => by
        have hrank : DimensionThree.metricCurvatureOperatorRankAt gt x hdim = 3 :=
          (metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank gt x hdim).trans
            ((heq x x₀).trans h3)
        exact metricRm04StdAt_pos_of_metricCurvatureOperatorRankAt_eq_three_of_nonnegative gt x
          hdim hrank (hcone x) v w (by
            have hv : vec2 v w = ![v, w] := by
              funext i
              fin_cases i <;> rfl
            rwa [hv])
    exact ⟨G, Or.inl hG⟩

theorem exists_geometricStructure_of_boundaryless {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E3 H} {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [BoundarylessManifold I X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] (g : SmoothRiemannianMetric I X)
    (hsec : Comparison.SectionalBoundedBelow g 0) :
    ∃ G : GeometricStructure I X,
      G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  let : TopologicalSpace (InteriorCopy X) := ‹TopologicalSpace X›
  let : ChartedSpace E3 (InteriorCopy X) := Manifold.interiorChartedSpace I ∞ (M := X)
  let : IsManifold (𝓡 3) ∞ (InteriorCopy X) := Manifold.interiorIsManifold I ∞ (M := X)
  let : T2Space (InteriorCopy X) := ‹T2Space X›
  let : CompactSpace (InteriorCopy X) := ‹CompactSpace X›
  let : ConnectedSpace (InteriorCopy X) := ‹ConnectedSpace X›
  let Φ : X ≃ₘ⟮I, 𝓡 3⟯ InteriorCopy X := Manifold.interiorAtlasDiffeomorph I ∞ (M := X)
  obtain ⟨G', hG'⟩ := exists_geometricStructure_of_sectional_nonneg
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) fun x v w => by
      rw [metricRm04Standard_pullbackCross]
      simpa using hsec (Φ.symm x) (mfderiv (𝓡 3) I Φ.symm x v) (mfderiv (𝓡 3) I Φ.symm x w)
  refine ⟨⟨G'.model, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross G'.metric Φ,
    Metric.riemannianMetricComplete_pullbackMetricCross G'.complete Φ, G'.atlas.pullback Φ,
    fun h => ?_⟩, hG'⟩
  rcases hG' with h' | h' | h' <;> rw [h'] at h <;> cases h

open DifferentialGeometry.Topology.ThreeManifold in
theorem closed_nonnegative_sectional_classification
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (hboundary : W.model.boundary W.Carrier = ∅)
    (hsec : DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow g 0) :
    ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
      G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  have := ModelWithCorners.Boundaryless.of_boundary_eq_empty hboundary
  exact DifferentialGeometry.Geometry.exists_geometricStructure_of_boundaryless g hsec

theorem closedNonnegativeClassification : DifferentialGeometry.Geometry.Thurston.ClosedNonnegativeClassification.{u} :=
  fun W _ g hboundary hsec => DifferentialGeometry.Geometry.closed_nonnegative_sectional_classification W g hboundary hsec

end DifferentialGeometry.Geometry
