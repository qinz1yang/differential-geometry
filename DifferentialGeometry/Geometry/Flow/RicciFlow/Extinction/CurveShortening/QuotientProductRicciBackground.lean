module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ProductLine
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Topology.Manifold.AddCircle.LocalLift
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Metric.Family.RicciTowerTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields

public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem iterCov_metricRicci_one_eq_totalNabla0SFun [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M) :
    iterCov (I := I) g 2 (metricRicci (I := I) g) 1 x =
      DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
        (metricRicci (I := I) g) x := by
  have hcov : (DifferentialGeometry.Geometry.Connection.leviCivitaConnection
      (I := I) g).ContMDiffCovariantDerivativeLocally (∞ : WithTop ℕ∞) :=
    DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) g
  have h1 := Geometry.Metric.Convergence.iterCov_realizes (I := I) g
    (metricRicci (I := I) g) 0
  have h2 := DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.totalNabla0S_realizes (𝕜 := ℝ) 2
    (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
    (metricRicci (I := I) g)
    (DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.totalNabla0S_regularity 2 _ hcov (metricRicci (I := I) g))
  exact congrArg (fun T => T x) (DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.totalNabla0SRealizes_unique h1 h2)

theorem exists_ricciBackground_quotientProduct_of_isSolutionOn (A : DifferentialGeometry.Geometry.Flow.CurveShortening.QuotientProductAtlas I M)
    [I.Boundaryless] [T2Space M]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda)
    (hflow : letI := A.charts
      letI := A.smoothManifold
      IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ)) (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
        (show DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I.prod 𝓘(ℝ, ℝ)) (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) from
          DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductFamily A B.family lambda hlambda) D) :
    letI := A.charts
    letI := A.smoothManifold
    ∃ Bhat : RicciBackground (I := I.prod 𝓘(ℝ, ℝ)) (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) D a b,
      Bhat.family = DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductFamily A B.family lambda hlambda ∧
      Bhat.B₀ = B.B₀ ∧ Bhat.B₁ = B.B₁ ∧ Bhat.B₂ = B.B₂ := by
  let := A.charts
  let := A.smoothManifold
  have hricci : ∀ t ∈ Icc a b, ∀ p : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle,
      normSq0S (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda) p 2
        (iterCov (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda) 2
          (metricRicci (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda)) 0 p) ≤
        B.B₀ ^ 2 := by
    intro t ht p
    rw [(DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda 0 p).2]
    exact B.ricci_bound t ht p.1
  have hriemann : ∀ t ∈ Icc a b, ∀ p : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle,
      normSq0S (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda) p 4
        (iterCov (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda) 4
          (metricRm04 (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda)) 0 p) ≤
        B.B₁ ^ 2 := by
    intro t ht p
    rw [(DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda 0 p).1]
    exact B.riemann_bound t ht p.1
  have hnabla : ∀ t ∈ Icc a b, ∀ p : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle,
      normSq0S (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda) p 3
        (iterCov (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda) 2
          (metricRicci (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda)) 1 p) ≤
        B.B₂ ^ 2 := by
    intro t ht p
    have hb := iterCov_metricRicci_one_eq_totalNabla0SFun (I := I) (B.family.metric t) p.1
    rw [(DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda 1 p).2, hb]
    exact B.nablaRicci_bound t ht p.1
  refine ⟨{ family := DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductFamily A B.family lambda hlambda
            smooth := hflow.smoothMetric
            lt := B.lt
            regular := B.regular
            equation := hflow
            B₀ := B.B₀
            B₁ := B.B₁
            B₂ := B.B₂
            B₀_nonneg := B.B₀_nonneg
            B₁_nonneg := B.B₁_nonneg
            B₂_nonneg := B.B₂_nonneg
            ricci_bound := ?_
            riemann_bound := ?_
            nablaRicci_bound := ?_ }, rfl, rfl, rfl, rfl⟩
  · intro t ht p
    exact hricci t ht p
  · intro t ht p
    exact hriemann t ht p
  · intro t ht p
    exact hnabla t ht p

private theorem ricciTensor_scaleEuclideanReal_eq_zero (lambda : ℝ) (hlambda : 0 < lambda)
    (y : ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ) y) :
    ricciTensor (I := 𝓘(ℝ, ℝ)) (DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) (lambda ^ 2)
      (pow_pos hlambda 2) (DifferentialGeometry.euclideanMetric (E := ℝ))) y v w = 0 := by
  rw [← DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor
    (g := DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) (lambda ^ 2) (pow_pos hlambda 2)
      (DifferentialGeometry.euclideanMetric (E := ℝ))) (x := y) v w]
  exact DifferentialGeometry.Geometry.Curvature.metricRicciAt_scaleMetric_euclideanMetric (lambda ^ 2)
    (pow_pos hlambda 2) y (vec2 (I := 𝓘(ℝ, ℝ)) (x := y) v w)

omit [CompleteSpace E] in
private theorem ricciTensor_quotientProductMetric_eq_zero [T2Space M] [I.Boundaryless]
    [BoundarylessManifold I M] (A : DifferentialGeometry.Geometry.Flow.CurveShortening.QuotientProductAtlas I M) (g : SmoothRiemannianMetric I M)
    (hflat : ∀ (y : M) (v w : TangentSpace I y), ricciTensor g y v w = 0)
    (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ∀ (q : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle), ∀ X Y : TangentSpace (I.prod 𝓘(ℝ, ℝ)) q,
      ricciTensor (I := I.prod 𝓘(ℝ, ℝ)) (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A g lambda hlambda) q X Y = 0 := by
  let := A.charts
  let := A.smoothManifold
  intro q X Y
  obtain ⟨p, rfl⟩ := DifferentialGeometry.Geometry.Flow.CurveShortening.surjective_productCoverProjection (M := M) q
  obtain ⟨V, hV⟩ := (A.cover_derivative_bijective p).2 X
  obtain ⟨W, hW⟩ := (A.cover_derivative_bijective p).2 Y
  rw [← hV, ← hW, ← ricciTensor_localPull (g := DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A g lambda hlambda)
    (Phi := DifferentialGeometry.Geometry.Flow.CurveShortening.productCoverProjection (M := M))
    (hPhi := DifferentialGeometry.Geometry.Flow.CurveShortening.isLocalDiffeomorph_productCoverProjection A) p V W]
  have hcover : DifferentialGeometry.Geometry.Flow.CurveShortening.coverProductMetric g lambda hlambda =
      g.prod (DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) (lambda ^ 2)
        (pow_pos hlambda 2) (DifferentialGeometry.euclideanMetric (E := ℝ))) := rfl
  rw [DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric_localPull, hcover, ricciTensor_productMetric, hflat p.1 V.1 W.1,
    zero_add]
  exact ricciTensor_scaleEuclideanReal_eq_zero lambda hlambda p.2 V.2 W.2

theorem isSolutionOn_const_quotientProductFamily_of_ricciTensor_eq_zero [T2Space M]
    [I.Boundaryless] [BoundarylessManifold I M] (A : DifferentialGeometry.Geometry.Flow.CurveShortening.QuotientProductAtlas I M)
    (g : SmoothRiemannianMetric I M)
    (hflat : ∀ (y : M) (v w : TangentSpace I y), ricciTensor g y v w = 0)
    (lambda : ℝ) (hlambda : 0 < lambda) (D : Analysis.TimeInterval.RealTimeInterval) :
    letI := A.charts
    letI := A.smoothManifold
    IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ)) (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
      (show DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I.prod 𝓘(ℝ, ℝ)) (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) from
        DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductFamily A
          (show DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) from ⟨fun _ => g⟩) lambda hlambda) D := by
  let := A.charts
  let := A.smoothManifold
  exact DifferentialGeometry.RicciFlow.isSolutionOn_const_of_ricciTensor_eq_zero
    (I := I.prod 𝓘(ℝ, ℝ)) (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
    (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A g lambda hlambda)
    (fun q X Y => ricciTensor_quotientProductMetric_eq_zero A g hflat lambda hlambda q X Y) D

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
