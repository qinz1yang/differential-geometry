module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.UniversalCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplittingFactor
public import DifferentialGeometry.Topology.Manifold.ChartedSpaceTransportDiffeomorph
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorVanishing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.CurvatureTrichotomy
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SurfaceProductSplitting
public import DifferentialGeometry.Geometry.Metric.Pullback.Product
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransport
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.ScalarPositiveSectional
public import DifferentialGeometry.Topology.Morse.EuclideanModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ProductFactor
public import DifferentialGeometry.Topology.Manifold.ULift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.AncientProduct
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceShrinkerReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.AncientCurvatureRank
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientNullPlane

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : PointedFlowData.{w, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance productExtensionTopology : TopologicalSpace F.M := F.topology
local instance productExtensionCharted : ChartedSpace H F.M := F.charted
local instance productExtensionSmooth : IsManifold I ∞ F.M := F.smooth
local instance productExtensionC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance productExtensionT2 : T2Space F.M := F.t2
local instance productExtensionSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance productExtensionInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance productExtensionLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance productExtensionSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

set_option backward.isDefEq.respectTransparency false in
theorem ancient_fixed_universal_cover_product_of_surface_product
    (F : PointedFlowData.{max u v, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (F.atTime t))
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    (N : Type v) [TopologicalSpace N]
    [ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) N]
    [IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (h : ℝ → SmoothRiemannianMetric
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N)
    (Phi : (N × ℝ) ≃ₘ⟮
      (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod 𝓘(ℝ, ℝ), I⟯
        UniversalCover F.M)
    (hscalar : ∀ t < 0, ∀ y : N, 0 < metricScalarAt (h t) y)
    (hproduct : ∀ t < 0, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)) Phi =
        (h t).prod (euclideanMetric (E := ℝ))) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : PointedFlowData.{max u v, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Psi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ t : ℝ, t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Psi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (y, s) (w, c)) =
            (G.S.metric t).inner y v w + a * c := by
  let _ : ConnectedSpace F.M := hconnected
  let _ : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) (ULift.{u} N) :=
    DifferentialGeometry.Topology.uliftChartedSpace
      (DifferentialGeometry.Topology.Morse.MorseModel 2) N
  let _ : IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞
      (ULift.{u} N) :=
    DifferentialGeometry.Topology.isManifold_ulift
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N
  let PsiU : (ULift.{u} N) ≃ₘ⟮
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2),
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)⟯ N :=
    (DifferentialGeometry.Topology.uliftDiffeomorph
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N).symm
  let e := (Topology.Morse.morseModelEuclideanModelEquiv 2).toHomeomorph
  let L := Topology.Morse.morseModelEuclideanModelEquiv 2
  have hcompat : ∀ y : DifferentialGeometry.Topology.Morse.MorseModel 2,
      (𝓡 2) (e y) = L (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) y) :=
    fun _ => rfl
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ULift.{u} N) :=
    DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := ULift.{u} N) e
  let _ : IsManifold (𝓡 2) ∞ (ULift.{u} N) :=
    DifferentialGeometry.Manifold.isManifold_transHomeomorph (M := ULift.{u} N)
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) (𝓡 2) e L hcompat
  let PsiM : (ULift.{u} N) ≃ₘ⟮(𝓡 2),
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)⟯ (ULift.{u} N) :=
    DifferentialGeometry.Manifold.diffeomorphChartedSpaceTransHomeomorph
      (M := ULift.{u} N) 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)
      (𝓡 2) e L hcompat
  let PsiN : (ULift.{u} N) ≃ₘ⟮(𝓡 2),
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)⟯ N := PsiM.trans PsiU
  let Psi : ((ULift.{u} N) × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M :=
    (PsiN.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).trans Phi
  let U : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
      (M := (ULift.{u} N) × ℝ) := F.S.universalCover.pullback Psi
  have hU : IsSolutionOn U DifferentialGeometry.Geometry.Neck.ancientTimeInterval :=
    IsSolutionOn.pullback F.S.universalCover (F.isSolution.universalCover F.S) Psi
  let g : ℝ → SmoothRiemannianMetric (𝓡 2) (ULift.{u} N) :=
    fun t => (U.metric t).sliceFst (0 : ℝ)
  have hUprod (t : ℝ) (ht : t < 0) :
      U.metric t = (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h t) PsiN).prod
        (euclideanMetric (E := ℝ)) := by
    change DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (UniversalCover.liftedMetric (I := I) (F.S.metric t))
      ((PsiN.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).trans Phi) = _
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, hproduct t ht,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_prodCongr, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl]
  have hslice (t : ℝ) (ht : t < 0) :
      g t = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h t) PsiN := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    change ((U.metric t).sliceFst (0 : ℝ)).inner y v w = _
    rw [SmoothRiemannianMetric.sliceFst_inner, hUprod t ht,
      SmoothRiemannianMetric.prod_inner]
    change _ + inner ℝ (0 : ℝ) 0 = _
    rw [inner_zero_left, add_zero]
  have hUprod' (t : ℝ) (ht : t < 0) :
      U.metric t = (g t).prod (euclideanMetric (E := ℝ)) := by
    rw [hslice t ht]
    exact hUprod t ht
  have hUprod0 : U.metric 0 = (g 0).prod (euclideanMetric (E := ℝ)) :=
    hU.smoothMetric.eq_sliceFst_prod_at_terminal_of_lt
      (by intro t ht; exact ht) (euclideanMetric (E := ℝ)) (0 : ℝ) hUprod'
  have hUall : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier,
      U.metric t = (g t).prod (euclideanMetric (E := ℝ)) := by
    intro t ht
    have ht0 : t ≤ 0 := ht
    rcases lt_or_eq_of_le ht0 with hlt | rfl
    · exact hUprod' t hlt
    · exact hUprod0
  have hg : IsSolutionOn ({ metric := g } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 2) (M := ULift.{u} N)) DifferentialGeometry.Geometry.Neck.ancientTimeInterval :=
    isSolutionOn_sliceFst_of_prod_euclidean U hU hUall
  let xcover : UniversalCover F.M := ⟨F.basepoint, ⟦Path.refl F.basepoint⟧⟩
  let G : PointedFlowData.{max u v, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval := {
    M := ULift.{u} N
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := PsiN.symm (Phi.symm xcover).1
    S := { metric := g }
    isSolution := hg }
  have hpositive : ∀ t < 0, ∀ y : G.M, 0 < G.S.scalar t y := by
    intro t ht y
    change 0 < metricScalarAt (g t) y
    rw [hslice t ht, DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricScalar_cross]
    exact hscalar t ht (PsiN y)
  have hinner : ∀ t < 0, ∀ (y : G.M) (s : ℝ)
      (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Psi (y, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (y, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (y, s) (w, c)) =
        (G.S.metric t).inner y v w + a * c := by
    intro t ht y s v w a c
    have heq := congrArg
      (fun m => m.inner (y, s) (v, a) (w, c)) (hUprod' t ht)
    change (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)) Psi).inner
        (y, s) (v, a) (w, c) = ((g t).prod (euclideanMetric (E := ℝ))).inner
          (y, s) (v, a) (w, c) at heq
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.prod_inner] at heq
    have he : (euclideanMetric (E := ℝ)).inner s a c = a * c := by
      change inner ℝ a c = a * c
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [he] at heq
    exact heq
  have hpositive0 := splitSurface_scalar_pos_at_zero_of_negative_product F hdim G Psi
    hcomplete hcurvature hbounded hpositive hinner
  exact ancient_fixed_universal_cover_product_of_negative_time_metric_product
    F G Psi hconnected hcomplete hpositive hpositive0 hinner

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance rankProductTopology : TopologicalSpace F.M := F.topology
local instance rankProductCharted : ChartedSpace H F.M := F.charted
local instance rankProductSmooth : IsManifold I ∞ F.M := F.smooth
local instance rankProductC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance rankProductT2 : T2Space F.M := F.t2
local instance rankProductSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance rankProductInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance rankProductLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance rankProductSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

set_option backward.isDefEq.respectTransparency false in
theorem ancient_fixed_universal_cover_product_of_rank_one
    (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (F.atTime t))
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    {s : ℝ} (hs : s < 0) (x₀ : F.M)
    (hrank : Module.finrank ℝ (curvatureOperatorImageAt (F.S.metric s) x₀
      ⟨metricRm04At (F.S.metric s) x₀,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (F.S.metric s) x₀⟩) = 1) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Psi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ t : ℝ, t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Psi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (y, s) (w, c)) =
            (G.S.metric t).inner y v w + a * c := by
  let _ : ConnectedSpace F.M := hconnected
  let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let _ : SecondCountableTopology F.M := ChartedSpace.secondCountable_of_sigmaCompact H F.M
  let _ : PathConnectedSpace F.M := PathConnectedSpace.of_locallyPathConnectedSpace
  let x₀' : UniversalCover F.M := ⟨x₀, ⟦PathConnectedSpace.somePath default x₀⟧⟩
  let U := F.S.universalCover
  have hU : IsSolutionOn U _ := F.isSolution.universalCover F.S
  have hUc (t : ℝ) (ht : t < 0) : RiemannianMetricComplete (U.metric t) :=
    F.S.universalCover_complete t ⟨hcomplete t ht.le⟩
  have hUb (a b : ℝ) (hab : a < b) (hb : b < 0) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : UniversalCover F.M,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (U.metric t) x 4
          (metricRm04At (U.metric t) x) ≤ C := by
    obtain ⟨C, hC, hc⟩ := hbounded a b hab hb.le
    refine ⟨C, hC, ?_⟩
    intro t ht x
    change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S
      (UniversalCover.liftedMetric (F.S.metric t)) x 4
      (metricRm04At (UniversalCover.liftedMetric (F.S.metric t)) x) ≤ C
    rw [UniversalCover.normSq0S_metricRm04At_liftedMetric]
    exact hc t ht (UniversalCover.proj x)
  have hrU : Module.finrank ℝ (curvatureOperatorImageAt (U.metric s) x₀'
      ⟨metricRm04At (U.metric s) x₀',
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (U.metric s) x₀'⟩) = 1 :=
    (UniversalCover.curvatureOperatorImageAt_finrank_liftedMetric
      (F.S.metric s) x₀' hdim).trans hrank
  obtain ⟨N, _htop, _hcs, _hman, _ht2, _hσ, h, Phi, _, _, _, _, hprod, hscalar⟩ :=
    exists_positive_surface_product_of_rank_one_of_complete_ancient
      U hU hdim
      (by simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular] using Set.Subset.refl (Set.Iio (0 : ℝ)))
      hUc hUb hs x₀' hrU
  exact ancient_fixed_universal_cover_product_of_surface_product
    F hdim hconnected hcomplete hcurvature hbounded N h Phi hscalar hprod

theorem ancient_fixed_universal_cover_product_of_negative_time_null_plane
    (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (F.atTime t))
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    (hnotFlat : PointedFlowNotFlat (I := I) F)
    (t₀ : ℝ) (ht₀ : t₀ < 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.metric t₀).inner x₀ v₀ v₀ *
        (F.S.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ (t : ℝ), t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Phi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
            (G.S.metric t).inner y v w + a * c := by
  have hrank := (nullPlane_scalar_pos_and_rank_one_at_negative_time
    F hdim hconnected hcomplete hcurvature hbounded hnotFlat t₀ ht₀ x₀ v₀ w₀
    hplane hnull).2 x₀
  exact ancient_fixed_universal_cover_product_of_rank_one
    F hdim hconnected hcomplete hcurvature hbounded ht₀ x₀ hrank

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance nullProductTopology : TopologicalSpace F.M := F.topology
local instance nullProductCharted : ChartedSpace H F.M := F.charted
local instance nullProductSmooth : IsManifold I ∞ F.M := F.smooth
local instance nullProductC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance nullProductT2 : T2Space F.M := F.t2
private local instance nullProductSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance nullProductInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance nullProductLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance nullProductSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

theorem ancient_fixed_universal_cover_product_of_curvatureOperatorImage_rank_eq_one
    (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (F.atTime t))
    (hrank : ∀ t ≤ (0 : ℝ), ∀ x : F.M,
      Module.finrank ℝ (curvatureOperatorImageAt (F.S.metric t) x
        (metricAlgebraicCurvatureTensorAt (F.S.metric t) x)) = 1) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ (t : ℝ), t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Phi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
            (G.S.metric t).inner y v w + a * c := by
  let _ : ConnectedSpace F.M := hconnected
  let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let _ : SecondCountableTopology F.M := ChartedSpace.secondCountable_of_sigmaCompact H F.M
  let U := F.S.universalCover
  have hU : IsSolutionOn U _ := F.isSolution.universalCover F.S
  have hcomp (t : ℝ) (ht : t ≤ 0) : RiemannianMetricComplete (U.metric t) :=
    F.S.universalCover_complete t ⟨hcomplete t ht⟩
  have hr (t : ℝ) (ht : t ≤ 0) (x : UniversalCover F.M) :
      Module.finrank ℝ (curvatureOperatorImageAt (U.metric t) x
        (metricAlgebraicCurvatureTensorAt (U.metric t) x)) = 1 :=
    (UniversalCover.curvatureOperatorImageAt_finrank_liftedMetric
      (F.S.metric t) x hdim).trans (hrank t ht (UniversalCover.proj x))
  obtain ⟨N, htop, hcs, hmanifold, ht2, hσ, S, Phi, hconn, hsimply, hS, hc, hs, hp⟩ :=
    exists_positive_surface_global_product_on_closed_past_of_curvatureOperatorImage_rank_eq_one
      (show (0 : ℝ) ≤ 0 from le_rfl) U hU hdim hcomp hr
  let G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval :=
    { M := N
      topology := htop
      charted := hcs
      smooth := hmanifold
      t2 := ht2
      sigmaCompact := hσ
      t2TangentBundle := inferInstance
      basepoint := (Phi.symm (⟨F.basepoint, ⟦Path.refl F.basepoint⟧⟩ : UniversalCover F.M)).1
      S := S
      isSolution := hS }
  refine ⟨G, hconn, hsimply, fun t ht => (hc t ht).complete, hs, Phi, ?_⟩
  intro t ht y s v w a c
  have hmetric := congrArg (fun g => g.inner (y, s) (v, a) (w, c)) (hp t ht)
  have hpb := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
    (U.metric t) Phi (y, s) (v, a) (w, c)
  have hprod := SmoothRiemannianMetric.prod_inner (S.metric t)
    (euclideanMetric (E := ℝ)) (y, s) (v, a) (w, c)
  have heuc : (euclideanMetric (E := ℝ)).inner s a c = a * c := by
    change inner ℝ a c = a * c
    rw [RCLike.inner_apply]
    simp only [conj_trivial]
    ring
  exact hpb.symm.trans (hmetric.trans (hprod.trans
    (congrArg (fun z : ℝ => (S.metric t).inner y v w + z) heuc)))

theorem ancient_fixed_universal_cover_product_of_terminal_null_plane
    (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (F.atTime t))
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    (hnotFlat : PointedFlowNotFlat (I := I) F)
    (x₀ : F.M) (v w : TangentSpace I x₀)
    (hplane : 0 < (F.S.metric 0).inner x₀ v v * (F.S.metric 0).inner x₀ w w -
      ((F.S.metric 0).inner x₀ v w) ^ 2)
    (hnull : metricRm04StandardAt (F.S.metric 0) x₀ v w w v = 0) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ (t : ℝ), t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Phi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
            (G.S.metric t).inner y v w + a * c := by
  let _ : ConnectedSpace F.M := hconnected
  have hnonflat : ∃ t ≤ (0 : ℝ), ∃ x : F.M, metricRm04At (F.S.metric t) x ≠ 0 := by
    obtain ⟨t, ht, x, hx⟩ := hnotFlat
    refine ⟨t, ht, x, ?_⟩
    intro hz
    apply hx
    exact (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_zero_iff _ x 4 _).mpr hz
  apply ancient_fixed_universal_cover_product_of_curvatureOperatorImage_rank_eq_one
    F hdim hconnected hcomplete
  intro t ht x
  exact curvatureOperatorImageAt_finrank_eq_one_of_complete_ancient_nonflat_null_plane
    F.S F.isSolution hdim (fun _ hr => hr) (fun _ hr => hr)
    (fun r hr => ⟨hcomplete r hr⟩) hbounded hnonflat le_rfl x₀ v w hplane hnull ht x

theorem ancient_fixed_universal_cover_product_of_null_plane
    (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (F.atTime t))
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    (hnotFlat : PointedFlowNotFlat (I := I) F)
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.metric t₀).inner x₀ v₀ v₀ *
        (F.S.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ (t : ℝ), t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Phi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
            (G.S.metric t).inner y v w + a * c := by
  rcases lt_or_eq_of_le ht₀ with hneg | rfl
  · exact ancient_fixed_universal_cover_product_of_negative_time_null_plane
      F hdim hconnected hcomplete hcurvature hbounded hnotFlat t₀ hneg x₀ v₀ w₀
      hplane hnull
  · have hzero := ancient_leastCurvatureOperatorEigenvalueAt_eq_zero_of_null_plane
      F hdim hcurvature 0 le_rfl x₀ v₀ w₀ hplane hnull
    obtain ⟨v, w, hgram, hnullneg⟩ :=
      exists_negative_time_null_plane_of_terminal_least_eigenvalue_eq_zero
        F.S F.isSolution hdim DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular
        (fun t ht => pointedFlow_metricAlgebraicCurvatureTensorAt_mem_nonnegativeCone
          F hcurvature t ht) x₀ hzero (s := -1) (by norm_num)
    exact ancient_fixed_universal_cover_product_of_negative_time_null_plane
      F hdim hconnected hcomplete hcurvature hbounded hnotFlat (-1) (by norm_num)
      x₀ v w hgram hnullneg

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
