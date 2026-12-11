module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalShiDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BoundedCurvatureAtDistance
public import DifferentialGeometry.Geometry.Curvature.ScalarControlsRm
public import DifferentialGeometry.Geometry.Curvature.Bounds.NonnegativeCurvatureScalarNorm

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem terminalDerivativeBoundShell_iff_boundedAtDistance_and_terminalDerivativeBounds
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi ↔
      (∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          BoundedAtDistance X ∧ TerminalDerivativeBounds X) :=
  (boundedAtDistance_and_terminalDerivativeBounds_iff_terminalDerivativeBoundShell).symm

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.Geometry.Curvature

open scoped _root_.Manifold ContDiff BigOperators

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u uE uH

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem pointedFlowRmNormLeScalar_hundred_of_ricciNonnegative
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (hdim : Module.finrank ℝ E = 3)
    (F : PointedFlowData.{u, uE, uH} (I := I) D)
    (hric : ∀ t ∈ D.carrier, ∀ x : F.M, ∀ v : TangentSpace I x,
      0 ≤ F.S.ricciAt t x (vec2 v v))
    (hscal : ∀ t ∈ D.carrier, ∀ x : F.M, 0 ≤ F.S.scalar t x) :
    PointedFlowRmNormLeScalar (I := I) F 100 := by
  intro t ht x
  have h := sqrt_normSq_metricRm04_le_hundred_mul_scalar_of_ricci_nonnegative (I := I)
    (F.S.metric t) x hdim (fun v => hric t ht x v) (hscal t ht x)
  simpa only [PointedFlowData.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
    metricRm04_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] using h

theorem uniformRmNormSqBound_of_uniformScalarBound_and_ricciNonnegative
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {C : ℝ} (hscal : ∀ i : ℕ, PointedFlowScalarBounded (X.term i) C)
    (hric : ∀ i : ℕ, ∀ t ∈ (X.interval i).carrier, ∀ x : (X.term i).M,
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x, 0 ≤ (X.term i).S.ricciAt t x (vec2 v v)) :
    UniformRmNormSqBound X :=
  uniformRmNormSqBound_of_uniformScalarBound X (by norm_num : (0 : ℝ) ≤ 100) hscal fun i =>
    pointedFlowRmNormLeScalar_hundred_of_ricciNonnegative (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (by simp [ThreeSpace])
      (X.term i) (hric i) fun t ht x => (hscal i t ht x).1

theorem uniformRicciTensorBound_of_uniformScalarUpperBound_and_ricciNonnegative
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} {C epsStar : ℝ} (hC : 0 < C) (hepsStar : 0 < epsStar)
    (hscal : ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
          (X.term i).S.scalar s x ≤ C)
    (hric : ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
          ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x, 0 ≤ (X.term i).S.ricciAt s x (vec2 v v)) :
    UniformRicciTensorBound.{u} kappa sigma Phi := by
  refine ⟨C / 2, by linarith, epsStar, hepsStar, ?_⟩
  intro eps heps hle X i s hs x v
  have hv : 0 ≤ ((X.term i).S.metric s).inner x v v := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact (((X.term i).S.metric s).pos x v hv0).le
  have hscal' : metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric s) x ≤ C :=
    hscal eps heps hle X i s hs x
  have hric' : 0 ≤ metricRicciAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric s) x (vec2 v v) :=
    hric eps heps hle X i s hs x v
  have hup := metricRicciAt_le_scalar_mul_inner_of_ricci_nonnegative (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    ((X.term i).S.metric s) x (by simp [ThreeSpace])
    (fun w => hric eps heps hle X i s hs x w) v
  have hdim : ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * (C / 2) = C := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    rw [h3]
    ring
  refine ⟨hric', ?_⟩
  have hchain : metricRicciAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric s) x (vec2 v v)
      ≤ ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * (C / 2) *
          ((X.term i).S.metric s).inner x v v := by
    calc metricRicciAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric s) x (vec2 v v)
        ≤ metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric s) x *
            ((X.term i).S.metric s).inner x v v := hup
      _ ≤ C * ((X.term i).S.metric s).inner x v v :=
          mul_le_mul_of_nonneg_right hscal' hv
      _ = ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * (C / 2) *
            ((X.term i).S.metric s).inner x v v := by rw [hdim]
  exact hchain

theorem terminalDerivativeBoundShell_of_uniformScalarBounded_and_ricciNonnegative
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} {C epsStar : ℝ}
    (hC : 0 < C) (hepsStar : 0 < epsStar)
    (hscal : ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        ∀ i : ℕ, PointedFlowScalarBounded (X.term i) C)
    (hric : ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ t ∈ (X.interval i).carrier, ∀ x : (X.term i).M,
          ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x, 0 ≤ (X.term i).S.ricciAt t x (vec2 v v)) :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi :=
  terminalDerivativeBoundShell_of_uniformRmNormSqBoundShell_and_uniformRicciTensorBound
    ⟨epsStar, hepsStar, fun eps hp hle X =>
      uniformRmNormSqBound_of_uniformScalarBound_and_ricciNonnegative X
        (hscal eps hp hle X) (hric eps hp hle X)⟩
    (uniformRicciTensorBound_of_uniformScalarUpperBound_and_ricciNonnegative hC hepsStar
      (fun eps hp hle X i s hs x =>
        (hscal eps hp hle X i s ((normalizedSequence_modelDepth_window X hp i).1 hs) x).2)
      (fun eps hp hle X i s hs x v =>
        hric eps hp hle X i s ((normalizedSequence_modelDepth_window X hp i).1 hs) x v))

abbrev UniformScalarBoundAndRicciNonnegativeShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∃ C : ℝ, 0 < C ∧
    (∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{v} eps kappa sigma Phi,
        ∀ i : ℕ, PointedFlowScalarBounded (X.term i) C) ∧
    (∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ t ∈ (X.interval i).carrier, ∀ x : (X.term i).M,
          ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x, 0 ≤ (X.term i).S.ricciAt t x (vec2 v v))

theorem terminalDerivativeBoundShell_of_uniformScalarBoundAndRicciNonnegativeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformScalarBoundAndRicciNonnegativeShell.{u} kappa sigma Phi) :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, C, hC, hscal, hric⟩ := h
  exact terminalDerivativeBoundShell_of_uniformScalarBounded_and_ricciNonnegative
    hC hepsStar hscal hric

theorem uniformScalarBoundAndRicciNonnegativeShell_of_curvatureOperatorNonnegative
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} {C epsStar : ℝ} (hC : 0 < C) (hepsStar : 0 < epsStar)
    (hscal : ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        ∀ i : ℕ, PointedFlowScalarBounded (X.term i) C)
    (hcone : ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ t ∈ (X.interval i).carrier, ∀ x : (X.term i).M,
          metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.term i).M)
            ((X.term i).S.metric t) x ∈
              algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.term i).M)) :
    UniformScalarBoundAndRicciNonnegativeShell.{u} kappa sigma Phi :=
  ⟨epsStar, hepsStar, C, hC, hscal, fun eps hp hle X i t ht x v =>
    metricRicciAt_nonnegative_of_curvatureOperator_nonnegative (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      ((X.term i).S.metric t) x (hcone eps hp hle X i t ht x) v⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
