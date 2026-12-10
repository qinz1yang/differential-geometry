module

public import DifferentialGeometry.Geometry.Curvature.PositiveSectional
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Metric
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CompleteTrichotomy
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.ScalarPositiveSectional
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross
public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Geometry.Metric.Pullback.Product
public import DifferentialGeometry.Geometry.Metric.CompletenessPullback
public import DifferentialGeometry.Geometry.Metric.Construction.CompactPerturbationCompleteness
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Basepoint
public import DifferentialGeometry.Topology.Manifold.ChartedSpaceTransportDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransport
public import DifferentialGeometry.Topology.Morse.EuclideanModel

@[expose] public section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open DifferentialGeometry.Geometry.Curvature.DimensionTwo
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
open DifferentialGeometry.Topology.Morse
open scoped _root_.Manifold ContDiff

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [LocallyPathConnectedSpace N] [SemilocallySimplyConnectedSpace N] [Inhabited N]

structure TerminalSurfaceProduct (g : SmoothRiemannianMetric I N) where
  S : Type u
  [topology : TopologicalSpace S]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [smooth : IsManifold (𝓡 2) ∞ S]
  [t2 : T2Space S]
  [sigmaCompact : SigmaCompactSpace S]
  [connected : ConnectedSpace S]
  h : SmoothRiemannianMetric (𝓡 2) S
  Phi : (S × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover N
  product : ∀ (y : S) (s : ℝ) (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
    (UniversalCover.liftedMetric (I := I) g).inner (Phi (y, s))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
      h.inner y v w + a * c
  complete : RiemannianMetricComplete (I := 𝓡 2) h
  positive : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := 𝓡 2) h

attribute [instance] DifferentialGeometry.Geometry.Curvature.DimensionThree.TerminalSurfaceProduct.topology DifferentialGeometry.Geometry.Curvature.DimensionThree.TerminalSurfaceProduct.charted
  DifferentialGeometry.Geometry.Curvature.DimensionThree.TerminalSurfaceProduct.smooth DifferentialGeometry.Geometry.Curvature.DimensionThree.TerminalSurfaceProduct.t2
  DifferentialGeometry.Geometry.Curvature.DimensionThree.TerminalSurfaceProduct.sigmaCompact DifferentialGeometry.Geometry.Curvature.DimensionThree.TerminalSurfaceProduct.connected

section Transport

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] in
theorem TerminalSurfaceProduct.pullbackMetricCross_Phi
    {g : SmoothRiemannianMetric I N} (P : TerminalSurfaceProduct (I := I) g) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (liftedMetric (I := I) g) P.Phi =
      P.h.prod (flatModelMetric ℝ) := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  obtain ⟨y, s⟩ := z
  have h1 := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (liftedMetric (I := I) g) P.Phi (y, s) v w
  have h2 := P.product y s v.1 w.1 v.2 w.2
  have h3 := SmoothRiemannianMetric.prod_inner P.h (flatModelMetric ℝ) (y, s)
    (v.1, v.2) (w.1, w.2)
  have h4 : (flatModelMetric ℝ).inner s v.2 w.2 = v.2 * w.2 := by
    change inner ℝ v.2 w.2 = v.2 * w.2
    rw [RCLike.inner_apply]
    simp
    ring
  calc (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (liftedMetric (I := I) g) P.Phi).inner (y, s) v w
      = (liftedMetric (I := I) g).inner (P.Phi (y, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (P.Phi : P.S × ℝ → UniversalCover N) (y, s) v)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (P.Phi : P.S × ℝ → UniversalCover N) (y, s) w) :=
        h1
    _ = (liftedMetric (I := I) g).inner (P.Phi (y, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (P.Phi : P.S × ℝ → UniversalCover N) (y, s)
            (v.1, v.2))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (P.Phi : P.S × ℝ → UniversalCover N) (y, s)
            (w.1, w.2)) := by
        rw [show v = (v.1, v.2) from (Prod.eta v).symm,
          show w = (w.1, w.2) from (Prod.eta w).symm]
    _ = P.h.inner y v.1 w.1 + v.2 * w.2 := h2
    _ = (P.h.prod (flatModelMetric ℝ)).inner (y, s) (v.1, v.2) (w.1, w.2) := by
        rw [h3, h4]
    _ = (P.h.prod (flatModelMetric ℝ)).inner (y, s) v w := by
        rw [show (v.1, v.2) = v from Prod.eta v, show (w.1, w.2) = w from Prod.eta w]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space N] [SigmaCompactSpace N]
  [ConnectedSpace N] [LocallyPathConnectedSpace N] [SemilocallySimplyConnectedSpace N] [Inhabited N] in
theorem nonempty_terminalSurfaceProduct_of_hasCurvatureSurfaceProductSplitting
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [Nonempty N]
    (g : SmoothRiemannianMetric I N)
    (hS : DifferentialGeometry.Geometry.Curvature.DimensionThree.HasCurvatureSurfaceProductSplitting
      (I := I) (M := N) g) :
    let _ : LocallyPathConnectedSpace H :=
      I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
    let _ : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace H N
    let _ : SemilocallySimplyConnectedSpace N :=
      manifold_semilocallySimplyConnectedSpace (I := I)
    let _ : Inhabited N := ⟨Classical.choice (inferInstance : Nonempty N)⟩
    Nonempty (TerminalSurfaceProduct (I := I) g) := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace H N
  let _ : SemilocallySimplyConnectedSpace N :=
    manifold_semilocallySimplyConnectedSpace (I := I)
  let _ : Inhabited N := ⟨Classical.choice (inferInstance : Nonempty N)⟩
  obtain ⟨S, P, hSrank, hSfiber, hSline, hscalar⟩ := hS
  let _ : TopologicalSpace P.N := P.topologyN
  let _ : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) P.N := P.chartedN
  let _ : IsManifold (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)) ∞ P.N :=
    P.manifoldN
  let _ : T2Space P.N := P.t2N
  let _ : SigmaCompactSpace P.N := P.sigmaN
  let e : DifferentialGeometry.Topology.Morse.MorseModel 2 ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (DifferentialGeometry.Topology.Morse.morseModelEuclideanModelEquiv 2).toHomeomorph
  let L : DifferentialGeometry.Topology.Morse.MorseModel 2 ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    DifferentialGeometry.Topology.Morse.morseModelEuclideanModelEquiv 2
  have hcompat : ∀ y : MorseModel 2,
      (𝓡 2) (e y) = L (𝓘(ℝ, MorseModel 2) y) :=
    fun _ => rfl
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) P.N :=
    DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := P.N) e
  let _ : IsManifold (𝓡 2) ∞ P.N :=
    DifferentialGeometry.Manifold.isManifold_transHomeomorph (M := P.N)
      (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)) (𝓡 2) e L hcompat
  let Ψ : P.N ≃ₘ⟮𝓡 2, 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)⟯ P.N :=
    DifferentialGeometry.Manifold.diffeomorphChartedSpaceTransHomeomorph (M := P.N)
      (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)) (𝓡 2) e L hcompat
  let hmetric : SmoothRiemannianMetric (𝓡 2) P.N :=
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross P.metricN Ψ
  let Φ : (P.N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover N :=
    (Ψ.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).trans P.F
  have hscalar' : ∀ y : P.N,
      0 < DifferentialGeometry.Geometry.Curvature.metricScalarAt (I := 𝓡 2) hmetric y := by
    intro y
    change 0 < DifferentialGeometry.Geometry.Curvature.metricScalarAt (I := 𝓡 2)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross P.metricN Ψ) y
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric,
      DifferentialGeometry.Geometry.Curvature.metricScalarAt_localPull]
    have hΨy : (Ψ : P.N → P.N) y = y := rfl
    rw [hΨy]
    exact hscalar y
  have hproduct : ∀ (y : P.N) (s : ℝ) (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
      (DifferentialGeometry.Topology.Covering.UniversalCover.liftedMetric
          (I := I) g).inner (Φ (y, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (Φ : P.N × ℝ → UniversalCover N) (y, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (Φ : P.N × ℝ → UniversalCover N) (y, s)
            (w, c)) =
        hmetric.inner y v w + a * c := by
    have hΨp_metric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (P.metricN.prod (flatModelMetric ℝ))
          (Ψ.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)) =
        hmetric.prod (flatModelMetric ℝ) := by
      rw [show hmetric = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross P.metricN Ψ from rfl,
        DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_prodCongr,
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl]
    have hΦ_metric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (DifferentialGeometry.Topology.Covering.UniversalCover.liftedMetric
            (I := I) g) Φ =
        hmetric.prod (flatModelMetric ℝ) := by
      rw [show Φ = (Ψ.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).trans P.F from rfl,
        ← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans]
      rw [P.pullbackMetric_eq_prod g, hΨp_metric]
    intro y s v w a c
    have hflat : (flatModelMetric ℝ).inner s a c = a * c := by
      change inner ℝ a c = a * c
      rw [RCLike.inner_apply]
      simp
      ring
    have hpb : (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (DifferentialGeometry.Topology.Covering.UniversalCover.liftedMetric
            (I := I) g) Φ).inner (y, s) (v, a) (w, c) =
        (DifferentialGeometry.Topology.Covering.UniversalCover.liftedMetric
          (I := I) g).inner (Φ (y, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (Φ : P.N × ℝ → UniversalCover N) (y, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I (Φ : P.N × ℝ → UniversalCover N) (y, s)
            (w, c)) :=
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
        (DifferentialGeometry.Topology.Covering.UniversalCover.liftedMetric
          (I := I) g) Φ (y, s) (v, a) (w, c)
    have hprod : (hmetric.prod (flatModelMetric ℝ)).inner (y, s) (v, a) (w, c) =
        hmetric.inner y v w + a * c := by
      have hsplit := SmoothRiemannianMetric.prod_inner hmetric (flatModelMetric ℝ)
        (y, s) (v, a) (w, c)
      rw [hsplit, hflat]
    have hbridge := congrArg (fun q : SmoothRiemannianMetric
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P.N × ℝ) => q.inner (y, s) (v, a) (w, c)) hΦ_metric
    exact hpb.symm.trans (hbridge.trans hprod)
  exact ⟨{
    S := P.N
    topology := P.topologyN
    charted := inferInstance
    smooth := inferInstance
    t2 := P.t2N
    sigmaCompact := P.sigmaN
    connected := P.connectedN
    h := hmetric
    Phi := Φ
    product := hproduct
    complete := DifferentialGeometry.Geometry.Metric.riemannianMetricComplete_pullbackMetricCross
      P.completeN Ψ
    positive := hasPositiveSectionalCurvature_of_forall_metricScalarAt_pos_of_finrank_eq_two
      hmetric (by simp) hscalar' }⟩

variable {a b : N}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space N] [SigmaCompactSpace N] [Inhabited N] in
private def TerminalSurfaceProduct.changeBasepoint {g : SmoothRiemannianMetric I N}
    (P : let _ : Inhabited N := ⟨a⟩; TerminalSurfaceProduct g)
    (γ : Path.Homotopic.Quotient b a) :
    let _ : Inhabited N := ⟨b⟩; TerminalSurfaceProduct g := by
  let _ : Inhabited N := ⟨a⟩
  let Phi := P.Phi.trans (changeBasepointDiffeomorph I γ)
  have hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (let _ : Inhabited N := ⟨b⟩; liftedMetric g) Phi =
      P.h.prod (flatModelMetric ℝ) := by
    rw [show Phi = P.Phi.trans (changeBasepointDiffeomorph I γ) from rfl,
      ← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, pullbackMetric_changeBasepointDiffeomorph]
    exact P.pullbackMetricCross_Phi
  let S := P.S
  let _ : TopologicalSpace S := P.topology
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S := P.charted
  let _ : IsManifold (𝓡 2) ∞ S := P.smooth
  let _ : T2Space S := P.t2
  let _ : SigmaCompactSpace S := P.sigmaCompact
  let _ : ConnectedSpace S := P.connected
  let hN := P.h
  have hc := P.complete
  have hp := P.positive
  let _ : Inhabited N := ⟨b⟩
  refine {
    S := S
    h := hN
    Phi := Phi
    complete := hc
    positive := hp
    product := ?_ }
  intro y s v w u z
  have h := congrArg (fun q : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
    q.inner (y, s) (v, u) (w, z)) hmetric
  erw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.prod_inner] at h
  have hflat : (flatModelMetric ℝ).inner s u z = u * z := by
    change inner ℝ u z = u * z
    rw [RCLike.inner_apply]
    simp
    ring
  exact h.trans (congrArg ((hN.inner y v w) + ·) hflat)

omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace N] [Inhabited N] in
theorem nonempty_terminalSurfaceProduct_iff_basepoint
    (g : SmoothRiemannianMetric I N) (a b : N) :
    Nonempty (let _ : Inhabited N := ⟨a⟩; TerminalSurfaceProduct g) ↔
      Nonempty (let _ : Inhabited N := ⟨b⟩; TerminalSurfaceProduct g) := by
  let _ : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let γ := Path.Homotopic.Quotient.mk (Joined.somePath (PathConnectedSpace.joined b a))
  exact ⟨fun ⟨P⟩ => ⟨P.changeBasepoint γ⟩, fun ⟨P⟩ => ⟨P.changeBasepoint γ.symm⟩⟩

end Transport

end DifferentialGeometry.Geometry.Curvature.DimensionThree

end
