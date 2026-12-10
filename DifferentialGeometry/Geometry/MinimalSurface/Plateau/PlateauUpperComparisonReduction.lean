module

public import DifferentialGeometry.Geometry.MinimalSurface.Width.Comparison
public import DifferentialGeometry.Analysis.Calculus.Derivative.UpperContact
public import DifferentialGeometry.Geometry.Metric.Comparison.CompactBilipschitz
public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.Measure.Area.FreeLoopLeastArea
public import DifferentialGeometry.Geometry.Measure.Area.SpanningArea
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.LoopSpace.Loops

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [hT2 : T2Space Q] [hCompact : CompactSpace Q]
  [hBoundary : I.Boundaryless] [hSigma : SigmaCompactSpace Q]

omit hSigma in
theorem SmoothDisk.exists_lipschitz_postcompose_diffeomorph
    (g : SmoothRiemannianMetric I Q) (u : SmoothDisk (I := I) (Q := Q))
    (Phi : Q ≃ₘ⟮I, I⟯ Q) :
    ∃ w : LipschitzDisk g,
      w.map = (⟨fun x => Phi x, Phi.continuous⟩ : C(Q, Q)).comp u.map := by
  obtain ⟨L, hL⟩ := DifferentialGeometry.exists_riemannianEDistOf_diffeomorph_le g Phi
  obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
  refine ⟨DifferentialGeometry.Geometry.Measure.LipschitzDisk.postcompose g g ⟨fun x => Phi x, Phi.continuous⟩ L hL ulip, ?_⟩
  simp only [DifferentialGeometry.Geometry.Measure.LipschitzDisk.postcompose]
  rw [hulip]

variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit hBoundary hT2 hCompact in
def SmoothDisk.const (q : Q) : SmoothDisk (I := I) (Q := Q) where
  map := ⟨fun _ => q, continuous_const⟩
  smooth z := ⟨{
    map := fun _ => q
    domain := Set.univ
    isOpen_domain := isOpen_univ
    mem_domain := Set.mem_univ z
    smooth := contMDiffOn_const
    agrees := fun w hw => by simp [DifferentialGeometry.Geometry.Measure.diskExtension, hw.2] }⟩

omit [FiniteDimensional ℝ E] hBoundary hT2 hCompact hSigma in
theorem exists_smoothDiskApproximation_of_trace
    (g : SmoothRiemannianMetric I Q) (gamma : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (u : SmoothDisk (I := I) (Q := Q))
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop theta) :
    ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
      (∀ j theta, (w j).map (diskBoundary theta) = gamma.toContinuousLoop theta) ∧
        Tendsto (fun j => diskArea g (w j).map) atTop (𝓝 (diskArea g u.map)) :=
  ⟨fun _ => u, fun _ theta => htrace theta, tendsto_const_nhds⟩

omit [FiniteDimensional ℝ E] hBoundary hT2 hCompact hSigma in
theorem exists_smoothDiskApproximation_of_constant
    (g : SmoothRiemannianMetric I Q) (q : Q) :
    ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
      (∀ j theta, (w j).map (diskBoundary theta) = constantLoops q theta) ∧
        Tendsto (fun j => diskArea g (w j).map) atTop
          (𝓝 (diskArea g (constantLipschitzDisk g q).map)) := by
  refine ⟨fun _ => SmoothDisk.const (I := I) (Q := Q) q, ?_, ?_⟩
  · intro j theta
    simp only [SmoothDisk.const]
    rfl
  · have hconst : diskArea g (fun _ : Disk => q) = 0 := diskArea_const g q
    have h1 : diskArea g (⇑(SmoothDisk.const (I := I) (Q := Q) q).map) = 0 := by
      rw [show (⇑(SmoothDisk.const (I := I) (Q := Q) q).map : Disk → Q) =
        (fun _ : Disk => q) from rfl]
      exact hconst
    have h2 : diskArea g (⇑(constantLipschitzDisk g q).map) = 0 := by
      have hfun : (⇑(constantLipschitzDisk g q).map : Disk → Q) = fun _ : Disk => q := by
        funext z
        rfl
      rw [hfun]
      exact hconst
    change Tendsto (fun _ : ℕ => diskArea g (⇑(SmoothDisk.const (I := I) (Q := Q) q).map))
      atTop (𝓝 (diskArea g (⇑(constantLipschitzDisk g q).map)))
    rw [h1, h2]
    exact tendsto_const_nhds

end DifferentialGeometry.Geometry.MinimalSurface.Plateau
