module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.HamiltonIvey
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.ClassificationNonnegative

public section

set_option autoImplicit false
open Bundle Filter
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace
namespace DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
variable {E : Type} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners Real E H'} [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]

theorem normalizedGradientRicciSoliton_isometry_classification_of_closed_blowup_limit
    [I.Boundaryless] [CompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval}
    {T : Real} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (time scale : Nat → Real)
    (hscalePos : ∀ i, 0 < scale i)
    (htimeMem : ∀ i, time i ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).carrier)
    (basepoint : Nat → M)
    {L : PointedFlowData.{0, 0, 0} (I := I) D}
    (hconverges : ∀ (a b : Real) (hab : a ≤ b)
      (hcar : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular),
      ∃ N : Nat,
      ∃ hcarrier : ∀ i,
        Set.Icc a b ⊆
          (parabolicInterval (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)
            (time (i + N)) (scale (i + N)) (htimeMem (i + N))).carrier,
      ∃ hregular : ∀ i,
        Set.Ioo a b ⊆
          (parabolicInterval (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)
            (time (i + N)) (scale (i + N)) (htimeMem (i + N))).regular,
      Nonempty (SmoothCGHConverges (I := I)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.parabolicPointedFlowSeq (D := Analysis.TimeInterval.RealTimeInterval.closed a b hab) S hS
          (fun i => time (i + N)) (fun i => scale (i + N))
          (fun i => hscalePos (i + N)) (fun i => htimeMem (i + N))
          hcarrier hregular (fun i => basepoint (i + N)))
        (L.timeRestrict (Analysis.TimeInterval.RealTimeInterval.closed a b hab) hcar hreg) id))
    (hscale : Tendsto scale atTop atTop)
    (htime : Tendsto time atTop (𝓝 T))
    (hdim : Module.finrank Real E = 3)
    (hzero : 0 ∈ D.carrier)
    (h : SmoothRiemannianMetric J N) (Fpot : C^∞⟮J, N; Real⟯)
    (hsol : normalizedGradientRicciSoliton h Fpot) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    letI : SigmaCompactSpace L.M := L.sigmaCompact
    letI : T2Space L.M := L.t2
    ∀ (Phi : N ≃ₘ⟮J, I⟯ L.M),
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (L.S.metric 0) Phi = h →
    let gaussian := ∃ e : N ≃ₘ⟮J, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3),
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) e = h ∧
      Fpot = gaussianPotential.comp e.toContMDiffMap
    let sphere := ∃ G : Subgroup (Equiv.Perm (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ (_ : Finite G)
        (_ : IsCancelSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : ContinuousConstSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : ContMDiffConstSMul (𝓡 3) ∞ G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ hmetric : ∀ gamma : G, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeSphereShrinkerMetric
          (MulAction.smulDiffeomorph (n := ∞) (𝓡 3) gamma) = roundThreeSphereShrinkerMetric,
      ∃ e : MulAction.orbitRel.Quotient G
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, J⟯ N,
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h e =
          solitonModelQuotientMetric roundThreeSphereShrinkerMetric hmetric ∧
        (∀ x : N, Fpot x = (3 / 2 : ℝ))
    let cylinder := ∃ cover : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) → N,
      solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential
        h Fpot cover ∧
      ((coveringDeckGroup cover = ⊥ ∧
      ∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
          (𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        (∀ x, e x = cover x) ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h e = roundThreeCylinderShrinkerMetric ∧
        ∀ x, Fpot (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup ∧
      ∃ e : (RealProjectivePlane × Real) ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        (∀ x, e (realProjectivePlaneQuotientMap x.1, x.2) = cover x) ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h e =
          (scaleMetric 2 (by norm_num)
            (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))).prod
              (euclideanMetric (E := Real)) ∧
        ∀ x, Fpot (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup ∧
      ∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, J⟯ N,
        (∀ x, e (cylinderDiagonalQuotientDiffeomorph
          (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x)) = cover x) ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h
          (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
        ∀ x, Fpot (e (cylinderDiagonalQuotientDiffeomorph x)) =
          cylinderDiagonalQuotientPotential x))
    (gaussian ∧ ¬ sphere ∧ ¬ cylinder) ∨
      (sphere ∧ ¬ gaussian ∧ ¬ cylinder) ∨
      (cylinder ∧ ¬ gaussian ∧ ¬ sphere) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace Real E
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : T2Space L.M := L.t2
  let _ : T2Space (TangentBundle I M) := inferInstance
  refine fun Phi hPhi => ?_
  have hcone : ∀ x : L.M, metricAlgebraicCurvatureTensorAt (L.S.metric 0) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := L.M) :=
    SmoothCGHConverges.curvatureOperator_nonnegative_of_closed_blowup_limit
      hT S hS time scale hscalePos htimeMem basepoint hconverges hscale htime hdim 0 hzero
  have hpull : ∀ x : N, metricAlgebraicCurvatureTensorAt h x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := J) (M := N) := by
    intro x
    rw [metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff]
    intro n c v w
    rw [← hPhi]
    simp_rw [metricRm04Standard_pullbackCross]
    exact (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (L.S.metric 0) (Phi x)).mp (hcone (Phi x)) n c
      (fun i => mfderiv J I Phi x (v i)) (fun i => mfderiv J I Phi x (w i))
  exact normalizedGradientRicciSoliton_isometry_classification_of_nonnegative hsol hdim hpull

omit [J.Boundaryless] [SigmaCompactSpace N] [ConnectedSpace N] in
private theorem curvatureOperatorNonnegative_of_pullbackCross
    [CompleteSpace E]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Phi : N ≃ₘ⟮J, I⟯ M)
    (hPhi : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi = h)
    (hcone : ∀ x : M, metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∀ x : N, metricAlgebraicCurvatureTensorAt h x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := J) (M := N) := by
  intro x
  rw [metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff]
  intro n c v w
  rw [← hPhi]
  simp_rw [metricRm04Standard_pullbackCross]
  exact (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
    g (Phi x)).mp (hcone (Phi x)) n c
    (fun i => mfderiv J I Phi x (v i)) (fun i => mfderiv J I Phi x (w i))

theorem normalizedGradientRicciSoliton_isometry_classification_of_closed_blowup_limit_of_nonflat
    [I.Boundaryless] [CompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval}
    {T : Real} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (time scale : Nat → Real)
    (hscalePos : ∀ i, 0 < scale i)
    (htimeMem : ∀ i, time i ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).carrier)
    (basepoint : Nat → M)
    {L : PointedFlowData.{0, 0, 0} (I := I) D}
    (hconverges : ∀ (a b : Real) (hab : a ≤ b)
      (hcar : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular),
      ∃ N : Nat,
      ∃ hcarrier : ∀ i,
        Set.Icc a b ⊆
          (parabolicInterval (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)
            (time (i + N)) (scale (i + N)) (htimeMem (i + N))).carrier,
      ∃ hregular : ∀ i,
        Set.Ioo a b ⊆
          (parabolicInterval (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)
            (time (i + N)) (scale (i + N)) (htimeMem (i + N))).regular,
      Nonempty (SmoothCGHConverges (I := I)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.parabolicPointedFlowSeq (D := Analysis.TimeInterval.RealTimeInterval.closed a b hab) S hS
          (fun i => time (i + N)) (fun i => scale (i + N))
          (fun i => hscalePos (i + N)) (fun i => htimeMem (i + N))
          hcarrier hregular (fun i => basepoint (i + N)))
        (L.timeRestrict (Analysis.TimeInterval.RealTimeInterval.closed a b hab) hcar hreg) id))
    (hscale : Tendsto scale atTop atTop)
    (htime : Tendsto time atTop (𝓝 T))
    (hdim : Module.finrank Real E = 3)
    (hzero : 0 ∈ D.carrier)
    (h : SmoothRiemannianMetric J N) (Fpot : C^∞⟮J, N; Real⟯)
    (hsol : normalizedGradientRicciSoliton h Fpot)
    (hnonflat : ∃ x : N, metricRm04At h x ≠ 0) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    letI : SigmaCompactSpace L.M := L.sigmaCompact
    letI : T2Space L.M := L.t2
    ∀ (Phi : N ≃ₘ⟮J, I⟯ L.M),
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (L.S.metric 0) Phi = h →
    let gaussian := ∃ e : N ≃ₘ⟮J, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3),
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) e = h ∧
      Fpot = gaussianPotential.comp e.toContMDiffMap
    let sphere := ∃ G : Subgroup (Equiv.Perm (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ (_ : Finite G)
        (_ : IsCancelSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : ContinuousConstSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : ContMDiffConstSMul (𝓡 3) ∞ G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ hmetric : ∀ gamma : G, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeSphereShrinkerMetric
          (MulAction.smulDiffeomorph (n := ∞) (𝓡 3) gamma) = roundThreeSphereShrinkerMetric,
      ∃ e : MulAction.orbitRel.Quotient G
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, J⟯ N,
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h e =
          solitonModelQuotientMetric roundThreeSphereShrinkerMetric hmetric ∧
        (∀ x : N, Fpot x = (3 / 2 : ℝ))
    let cylinder := ∃ cover : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) → N,
      solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential
        h Fpot cover ∧
      ((coveringDeckGroup cover = ⊥ ∧
      ∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
          (𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        (∀ x, e x = cover x) ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h e = roundThreeCylinderShrinkerMetric ∧
        ∀ x, Fpot (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup ∧
      ∃ e : (RealProjectivePlane × Real) ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        (∀ x, e (realProjectivePlaneQuotientMap x.1, x.2) = cover x) ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h e =
          (scaleMetric 2 (by norm_num)
            (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))).prod
              (euclideanMetric (E := Real)) ∧
        ∀ x, Fpot (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup ∧
      ∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, J⟯ N,
        (∀ x, e (cylinderDiagonalQuotientDiffeomorph
          (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x)) = cover x) ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h
          (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
        ∀ x, Fpot (e (cylinderDiagonalQuotientDiffeomorph x)) =
          cylinderDiagonalQuotientPotential x))
    ¬ gaussian ∧ ((sphere ∧ ¬ cylinder) ∨ (cylinder ∧ ¬ sphere)) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace Real E
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : T2Space L.M := L.t2
  let _ : T2Space (TangentBundle I M) := inferInstance
  refine fun Phi hPhi => ?_
  have hcone : ∀ x : L.M, metricAlgebraicCurvatureTensorAt (L.S.metric 0) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := L.M) :=
    SmoothCGHConverges.curvatureOperator_nonnegative_of_closed_blowup_limit
      hT S hS time scale hscalePos htimeMem basepoint hconverges hscale htime hdim 0 hzero
  have hpull : ∀ x : N, metricAlgebraicCurvatureTensorAt h x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := J) (M := N) :=
    curvatureOperatorNonnegative_of_pullbackCross (L.S.metric 0) h Phi hPhi hcone
  exact normalizedGradientRicciSoliton_isometry_classification_of_nonnegative_of_nonflat
    (I := J) (M := N) (g := h) (f := Fpot) hsol hdim hpull hnonflat

theorem normalizedGradientRicciSoliton_isometry_classification_of_closed_blowup_limit_of_orientable
    [I.Boundaryless] [CompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval}
    {T : Real} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (time scale : Nat → Real)
    (hscalePos : ∀ i, 0 < scale i)
    (htimeMem : ∀ i, time i ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).carrier)
    (basepoint : Nat → M)
    {L : PointedFlowData.{0, 0, 0} (I := I) D}
    (hconverges : ∀ (a b : Real) (hab : a ≤ b)
      (hcar : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular),
      ∃ N : Nat,
      ∃ hcarrier : ∀ i,
        Set.Icc a b ⊆
          (parabolicInterval (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)
            (time (i + N)) (scale (i + N)) (htimeMem (i + N))).carrier,
      ∃ hregular : ∀ i,
        Set.Ioo a b ⊆
          (parabolicInterval (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)
            (time (i + N)) (scale (i + N)) (htimeMem (i + N))).regular,
      Nonempty (SmoothCGHConverges (I := I)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.parabolicPointedFlowSeq (D := Analysis.TimeInterval.RealTimeInterval.closed a b hab) S hS
          (fun i => time (i + N)) (fun i => scale (i + N))
          (fun i => hscalePos (i + N)) (fun i => htimeMem (i + N))
          hcarrier hregular (fun i => basepoint (i + N)))
        (L.timeRestrict (Analysis.TimeInterval.RealTimeInterval.closed a b hab) hcar hreg) id))
    (hscale : Tendsto scale atTop atTop)
    (htime : Tendsto time atTop (𝓝 T))
    (hdim : Module.finrank Real E = 3)
    (hzero : 0 ∈ D.carrier)
    (h : SmoothRiemannianMetric J N) (Fpot : C^∞⟮J, N; Real⟯)
    (hsol : normalizedGradientRicciSoliton h Fpot)
    (hΩ : ∃ Ω : DifferentialForm J N 3, ∀ x, Ω x ≠ 0) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    letI : SigmaCompactSpace L.M := L.sigmaCompact
    letI : T2Space L.M := L.t2
    ∀ (Phi : N ≃ₘ⟮J, I⟯ L.M),
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (L.S.metric 0) Phi = h →
    let gaussian := ∃ e : N ≃ₘ⟮J, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3),
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) e = h ∧
      Fpot = gaussianPotential.comp e.toContMDiffMap
    let sphere := ∃ G : Subgroup (Equiv.Perm (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ (_ : Finite G)
        (_ : IsCancelSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : ContinuousConstSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : ContMDiffConstSMul (𝓡 3) ∞ G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ hmetric : ∀ gamma : G, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeSphereShrinkerMetric
          (MulAction.smulDiffeomorph (n := ∞) (𝓡 3) gamma) = roundThreeSphereShrinkerMetric,
      ∃ e : MulAction.orbitRel.Quotient G
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, J⟯ N,
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h e =
          solitonModelQuotientMetric roundThreeSphereShrinkerMetric hmetric ∧
        (∀ x : N, Fpot x = (3 / 2 : ℝ))
    let cylinder := ∃ cover : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) → N,
      solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential
        h Fpot cover ∧
      ((coveringDeckGroup cover = ⊥ ∧
      ∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
          (𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        (∀ x, e x = cover x) ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h e = roundThreeCylinderShrinkerMetric ∧
        ∀ x, Fpot (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup ∧
      ∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, J⟯ N,
        (∀ x, e (cylinderDiagonalQuotientDiffeomorph
          (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x)) = cover x) ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h
          (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
        ∀ x, Fpot (e (cylinderDiagonalQuotientDiffeomorph x)) =
          cylinderDiagonalQuotientPotential x))
    (gaussian ∧ ¬ sphere ∧ ¬ cylinder) ∨
      (sphere ∧ ¬ gaussian ∧ ¬ cylinder) ∨
      (cylinder ∧ ¬ gaussian ∧ ¬ sphere) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace Real E
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : T2Space L.M := L.t2
  let _ : T2Space (TangentBundle I M) := inferInstance
  refine fun Phi hPhi => ?_
  have hcone : ∀ x : L.M, metricAlgebraicCurvatureTensorAt (L.S.metric 0) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := L.M) :=
    SmoothCGHConverges.curvatureOperator_nonnegative_of_closed_blowup_limit
      hT S hS time scale hscalePos htimeMem basepoint hconverges hscale htime hdim 0 hzero
  have hpull : ∀ x : N, metricAlgebraicCurvatureTensorAt h x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := J) (M := N) :=
    curvatureOperatorNonnegative_of_pullbackCross (L.S.metric 0) h Phi hPhi hcone
  exact
    normalizedGradientRicciSoliton_isometry_classification_of_nonnegative_of_nonvanishing_top_form
      hsol hdim hpull hΩ

end DifferentialGeometry.RicciFlow.Perelman
