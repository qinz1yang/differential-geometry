module

public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.FormMeasurability
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic

@[expose] public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal
  RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev WeakEvolution.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

def IsWeakEvolutionSolution
    {q : SmoothRiemannianMetric (WeakEvolution.halfSpaceModel n) M}
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := WeakEvolution.halfSpaceModel n) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := WeakEvolution.halfSpaceModel n) (M := M) D G.metric)
    {T : ℝ} (hT : 0 ≤ T) (hreg : Icc (0 : ℝ) T ⊆ D.regular)
    (X : ℝ → Cₛ^∞⟮WeakEvolution.halfSpaceModel n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (WeakEvolution.halfSpaceModel n) : M → Type _)⟯)
    (a : ℝ → ℝ) (Bx Bv : ℝ)
    (hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx)
    (htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |Integration.Measure.Family.traceTimeDerivMetric (I := WeakEvolution.halfSpaceModel n) G.metric t x| ≤ Bv)
    (f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := WeakEvolution.halfSpaceModel n) (M := M) q))
    (u : timeL2 (H1ComplDirichlet q) T) : Prop :=
  ∃ Cg : ℝ, ∃ Cv : ℝ≥0∞,
    ∃ hCg : 1 ≤ Cg,
    ∃ hequiv : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      ∀ v : TangentSpace (WeakEvolution.halfSpaceModel n) x,
        Cg⁻¹ * q.inner x v v ≤ (G.metric t).inner x v v ∧
          (G.metric t).inner x v v ≤ Cg * q.inner x v v,
    ∃ hCv0 : Cv ≠ 0, ∃ hCvtop : Cv ≠ ⊤,
    ∃ hvol : ∀ t ∈ Icc (0 : ℝ) T,
      riemannianVolumeMeasure (I := WeakEvolution.halfSpaceModel n) (M := M) (G.metric t) ≤
        Cv • riemannianVolumeMeasure (I := WeakEvolution.halfSpaceModel n) (M := M) q,
    ∀ v : H1ComplDirichlet q,
      ∃ w : timeH1 ℝ T,
        w.initial = dirichletMassLp (G.metric 0) Cv hCvtop
          (hvol 0 ⟨le_rfl, hT⟩) f₀ (H1ComplDirichletToLp q v) ∧
        (fun t ↦ dirichletMassComplOnIcc G.metric hCg hequiv
            Cv hCv0 hCvtop hvol t (u t) v) =ᵐ[timeMeasure T] w.toFun ∧
        w.deriv =ᵐ[timeMeasure T]
          fun t ↦ dirichletMassVariationComplOnIco hG hreg Bv htrace
              hCg hequiv Cv hCv0 hCvtop hvol t (u t) v +
            dirichletWeakFormComplOnIco G.metric X a Bx hX
              hCg hequiv Cv hCv0 hCvtop hvol t (u t) v

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end
