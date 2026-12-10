module

public import DifferentialGeometry.Geometry.Curvature.Bounds.NonnegativeCurvatureScalarNorm
public import DifferentialGeometry.Analysis.Pinching.Rescale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalDerivativeBoundReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NoControlledRadiusShell
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.UniformScalarBounds
public import DifferentialGeometry.Geometry.Curvature.ScalarControlsRm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalLocalPropagationOfHarnackCollapse
public import DifferentialGeometry.Geometry.Curvature.RicciBounds
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem metricAlgebraicCurvatureTensorAt_mem_cone_of_pointedFlowNonnegativeCurvatureOperator
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) (t : ℝ)
    (h : PointedFlowNonnegativeCurvatureOperator (I := I) F t) (x : F.M) :
    metricAlgebraicCurvatureTensorAt (I := I) (M := F.M) (F.S.metric t) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
  rw [mem_algebraicCurvatureOperatorNonnegativeCone]
  intro n c v w
  simpa only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt_coe,
    tensor04StandardAt_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using h x n c v w

theorem ricciAt_nonnegative_of_pointedFlowNonnegativeCurvatureOperator
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) (t : ℝ)
    (h : PointedFlowNonnegativeCurvatureOperator (I := I) F t) (x : F.M)
    (v : TangentSpace I x) :
    0 ≤ F.S.ricciAt t x (vec2 (I := I) v v) := by
  have hcone :=
    metricAlgebraicCurvatureTensorAt_mem_cone_of_pointedFlowNonnegativeCurvatureOperator F t h x
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using
    metricRicciAt_nonnegative_of_curvatureOperator_nonnegative (I := I) (M := F.M)
      (F.S.metric t) x hcone v

theorem pointedFlowScalarBounded_of_scalarUpperBound_and_pointedFlowNonnegativeCurvatureOperator
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (hdim : Module.finrank ℝ E = 3)
    (F : PointedFlowData.{u, uE, uH} (I := I) D) {C : ℝ}
    (hscal : ∀ t ∈ D.carrier, ∀ x : F.M, F.S.scalar t x ≤ C)
    (hcone : ∀ t ∈ D.carrier, PointedFlowNonnegativeCurvatureOperator (I := I) F t) :
    PointedFlowScalarBounded (I := I) F C := by
  intro t ht x
  have hcone' :=
    metricAlgebraicCurvatureTensorAt_mem_cone_of_pointedFlowNonnegativeCurvatureOperator F t
      (hcone t ht) x
  refine ⟨?_, hscal t ht x⟩
  have hscalar := metricScalarAt_nonnegative_of_ricci_nonnegative (I := I) (M := F.M)
    (F.S.metric t) x hdim
    (fun v => ricciAt_nonnegative_of_pointedFlowNonnegativeCurvatureOperator F t (hcone t ht) x v)
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] using hscalar

abbrev UniformNonnegativeCurvatureOperatorShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∀ i : ℕ,
      ∀ t ∈ (X.interval i).carrier,
        PointedFlowNonnegativeCurvatureOperator (X.term i) t

theorem uniformRicciTensorBound_of_uniformScalarUpperBound_and_uniformNonnegativeCurvatureOperator
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} {C epsStar : ℝ} (hC : 0 < C) (hepsStar : 0 < epsStar)
    (hscal : ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
          (X.term i).S.scalar s x ≤ C)
    (hcone : ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ i : ℕ,
        ∀ s ∈ Set.Icc (-(modelDepth eps)) 0,
          PointedFlowNonnegativeCurvatureOperator (X.term i) s) :
    UniformRicciTensorBound.{u} kappa sigma Phi :=
  uniformRicciTensorBound_of_uniformScalarUpperBound_and_curvatureOperatorNonnegative hC hepsStar
    hscal fun eps heps hle X i s hs x =>
      metricAlgebraicCurvatureTensorAt_mem_cone_of_pointedFlowNonnegativeCurvatureOperator
        (X.term i) s (hcone eps heps hle X i s hs) x

theorem
    uniformRicciTensorBound_of_uniformScalarBoundShell_and_uniformNonnegativeCurvatureOperatorShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hscal : UniformScalarBoundShell.{u} kappa sigma Phi)
    (hcone : UniformNonnegativeCurvatureOperatorShell.{u} kappa sigma Phi) :
    UniformRicciTensorBound.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, C, hC, hb⟩ := hscal
  obtain ⟨epsStar', hepsStar', hcone'⟩ := hcone
  refine ⟨C / 2, by linarith, min epsStar epsStar', lt_min hepsStar hepsStar', ?_⟩
  intro eps heps hle X i s hs x v
  have hwin := (normalizedSequence_modelDepth_window X heps i).1 hs
  have hscal' : (X.term i).S.scalar s x ≤ C :=
    (hb eps heps (hle.trans (min_le_left epsStar epsStar')) X i s hwin x).2
  have hv : 0 ≤ ((X.term i).S.metric s).inner x v v := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact (((X.term i).S.metric s).pos x v hv0).le
  have hricNonneg : ∀ w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      0 ≤ (X.term i).S.ricciAt s x (vec2 w w) := fun w =>
    ricciAt_nonnegative_of_pointedFlowNonnegativeCurvatureOperator (X.term i) s
      (hcone' eps heps (hle.trans (min_le_right epsStar epsStar')) X i s hwin) x w
  have hup := metricRicciAt_le_scalar_mul_inner_of_ricci_nonnegative (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    ((X.term i).S.metric s) x (by simp [ThreeSpace]) hricNonneg v
  have hdim : ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * (C / 2) = C := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    rw [h3]
    ring
  refine ⟨hricNonneg v, ?_⟩
  calc (X.term i).S.ricciAt s x (vec2 v v)
      ≤ (X.term i).S.scalar s x * ((X.term i).S.metric s).inner x v v := by
        simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] using hup
    _ ≤ C * ((X.term i).S.metric s).inner x v v :=
        mul_le_mul_of_nonneg_right hscal' hv
    _ = ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * (C / 2) *
          ((X.term i).S.metric s).inner x v v := by rw [hdim]

theorem
    terminalDerivativeBoundShell_of_uniformScalarBoundShell_and_uniformNonnegativeCurvatureOperatorShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hscal : UniformScalarBoundShell.{u} kappa sigma Phi)
    (hcone : UniformNonnegativeCurvatureOperatorShell.{u} kappa sigma Phi) :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi :=
  terminalDerivativeBoundShell_of_uniformRmNormSqBoundShell_and_uniformRicciTensorBound
    (by
      obtain ⟨epsStar, hepsStar, C, hC, hb⟩ := hscal
      obtain ⟨epsStar', hepsStar', hcone'⟩ := hcone
      refine ⟨min epsStar epsStar', lt_min hepsStar hepsStar', fun eps heps hle X => ?_⟩
      exact uniformRmNormSqBound_of_uniformScalarBound_and_curvatureOperatorNonnegative X
        (hb eps heps (hle.trans (min_le_left epsStar epsStar')) X)
        (fun i t ht =>
          hcone' eps heps (hle.trans (min_le_right epsStar epsStar')) X i t ht))
    (uniformRicciTensorBound_of_uniformScalarBoundShell_and_uniformNonnegativeCurvatureOperatorShell
      hscal hcone)

theorem
    bounded_curvature_at_distance_of_uniformScalarBoundShell_and_uniformNonnegativeCurvatureOperatorShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hscal : UniformScalarBoundShell.{u} kappa sigma Phi)
    (hcone : UniformNonnegativeCurvatureOperatorShell.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X ∧ TerminalDerivativeBounds X :=
  bounded_curvature_at_distance_of_terminalDerivativeBoundShell
    (terminalDerivativeBoundShell_of_uniformScalarBoundShell_and_uniformNonnegativeCurvatureOperatorShell
      hscal hcone)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u uE uH

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

abbrev TerminalWindowScalarUpperBoundShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∃ C : ℝ, 0 < C ∧
      ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
        (X.term i).S.scalar s x ≤ C

abbrev TerminalWindowRicciNonnegativeShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∀ i : ℕ,
      ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
        0 ≤ (X.term i).S.ricciAt s x (vec2 v v)

abbrev TerminalWindowCurvatureOperatorConeShell.{v} (kappa sigma : ℝ)
    (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ∀ i : ℕ,
      ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
        metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.term i).M)
          ((X.term i).S.metric s) x ∈
            algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.term i).M)

def TerminalRicciTensorBound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0,
    ∀ x : (X.term i).M, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      0 ≤ (X.term i).S.ricciAt s x (vec2 v v) ∧
        (X.term i).S.ricciAt s x (vec2 v v) ≤
          ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * K *
            ((X.term i).S.metric s).inner x v v

abbrev TerminalRicciTensorBoundShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, TerminalRicciTensorBound X

theorem terminalWindowScalarUpperBoundShell_of_uniformScalarUpperBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformScalarUpperBoundShell.{u} kappa sigma Phi) :
    TerminalWindowScalarUpperBoundShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, hb⟩ := h
  refine ⟨epsStar, hepsStar, fun eps heps hle X => ?_⟩
  obtain ⟨C, hC, hbd⟩ := hb eps heps hle X
  exact ⟨C, hC, fun i s hs x =>
    hbd i s ((normalizedSequence_modelDepth_window X heps i).1 hs) x⟩

theorem terminalWindowScalarUpperBoundShell_of_uniformScalarBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformScalarBoundShell.{u} kappa sigma Phi) :
    TerminalWindowScalarUpperBoundShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, C, hC, hscal⟩ := h
  refine ⟨epsStar, hepsStar, fun eps heps hle X => ⟨C, hC, fun i s hs x => ?_⟩⟩
  exact (hscal eps heps hle X i s ((normalizedSequence_modelDepth_window X heps i).1 hs) x).2

theorem terminalWindowScalarUpperBoundShell_of_uniformScalarBoundAndRicciNonnegativeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformScalarBoundAndRicciNonnegativeShell.{u} kappa sigma Phi) :
    TerminalWindowScalarUpperBoundShell.{u} kappa sigma Phi :=
  terminalWindowScalarUpperBoundShell_of_uniformScalarBoundShell
    (uniformScalarBoundShell_of_uniformScalarBoundAndRicciNonnegativeShell h)

theorem terminalWindowRicciNonnegativeShell_of_uniformScalarBoundAndRicciNonnegativeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformScalarBoundAndRicciNonnegativeShell.{u} kappa sigma Phi) :
    TerminalWindowRicciNonnegativeShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, C, hC, hscal, hric⟩ := h
  refine ⟨epsStar, hepsStar, fun eps heps hle X i s hs x v => ?_⟩
  exact hric eps heps hle X i s ((normalizedSequence_modelDepth_window X heps i).1 hs) x v

theorem terminalWindowRicciNonnegativeShell_of_curvatureOperatorConeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : TerminalWindowCurvatureOperatorConeShell.{u} kappa sigma Phi) :
    TerminalWindowRicciNonnegativeShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, hcone⟩ := h
  refine ⟨epsStar, hepsStar, fun eps heps hle X i s hs x v => ?_⟩
  exact metricRicciAt_nonnegative_of_curvatureOperator_nonnegative (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    ((X.term i).S.metric s) x (hcone eps heps hle X i s hs x) v

theorem terminalWindowShells_of_uniformScalarBoundAndRicciNonnegativeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformScalarBoundAndRicciNonnegativeShell.{u} kappa sigma Phi) :
    TerminalWindowScalarUpperBoundShell.{u} kappa sigma Phi ∧
      TerminalWindowRicciNonnegativeShell.{u} kappa sigma Phi :=
  ⟨terminalWindowScalarUpperBoundShell_of_uniformScalarBoundAndRicciNonnegativeShell h,
    terminalWindowRicciNonnegativeShell_of_uniformScalarBoundAndRicciNonnegativeShell h⟩

theorem terminalRicciTensorBound_of_scalarUpperBound_and_ricciNonnegative
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {C : ℝ} (hC : 0 < C)
    (hscal : ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
      (X.term i).S.scalar s x ≤ C)
    (hric : ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x, 0 ≤ (X.term i).S.ricciAt s x (vec2 v v)) :
    TerminalRicciTensorBound X := by
  have hdim : ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * (C / 2) = C := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    rw [h3]
    ring
  refine ⟨C / 2, by linarith, fun i s hs x v => ⟨hric i s hs x v, ?_⟩⟩
  have hv : 0 ≤ ((X.term i).S.metric s).inner x v v := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact (((X.term i).S.metric s).pos x v hv0).le
  have hup := metricRicciAt_le_scalar_mul_inner_of_ricci_nonnegative (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    ((X.term i).S.metric s) x (by simp [ThreeSpace])
    (fun w => hric i s hs x w) v
  calc (X.term i).S.ricciAt s x (vec2 v v)
      ≤ metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric s) x *
          ((X.term i).S.metric s).inner x v v := hup
    _ ≤ C * ((X.term i).S.metric s).inner x v v :=
        mul_le_mul_of_nonneg_right (hscal i s hs x) hv
    _ = ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * (C / 2) *
          ((X.term i).S.metric s).inner x v v := by rw [hdim]

theorem terminalRicciTensorBoundShell_of_scalarUpperBoundShell_and_ricciNonnegativeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hscl : TerminalWindowScalarUpperBoundShell.{u} kappa sigma Phi)
    (hric : TerminalWindowRicciNonnegativeShell.{u} kappa sigma Phi) :
    TerminalRicciTensorBoundShell.{u} kappa sigma Phi := by
  obtain ⟨e₁, he₁, hs⟩ := hscl
  obtain ⟨e₂, he₂, hr⟩ := hric
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X => ?_⟩
  obtain ⟨C, hC, hb⟩ := hs eps hp (le_trans hle (min_le_left e₁ e₂)) X
  exact terminalRicciTensorBound_of_scalarUpperBound_and_ricciNonnegative X hC
    (fun i s hs' x => hb i s hs' x)
    (fun i s hs' x v => hr eps hp (le_trans hle (min_le_right e₁ e₂)) X i s hs' x v)

theorem terminalDerivativeBoundShell_of_uniformRmNormSqBoundShell_and_terminalRicciTensorBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hrm : UniformRmNormSqBoundShell.{u} kappa sigma Phi)
    (hric : TerminalRicciTensorBoundShell.{u} kappa sigma Phi) :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi := by
  obtain ⟨e₁, he₁, hrm₁⟩ := hrm
  obtain ⟨e₂, he₂, hric₂⟩ := hric
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X => ?_⟩
  obtain ⟨K, hK, hb⟩ := hric₂ eps hp (le_trans hle (min_le_right e₁ e₂)) X
  exact terminalDerivativeBounds_of_uniformRmNormSqBound_and_ballNesting X hp
    (hrm₁ eps hp (le_trans hle (min_le_left e₁ e₂)) X)
    (terminalParabolicBallNesting_modelDepth_of_ricciTensorBound X hp hK hb)

theorem terminalDerivativeBoundShell_of_uniformScalarUpperBoundShell_and_ricciNonnegativeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hscl : UniformScalarUpperBoundShell.{u} kappa sigma Phi)
    (hric : TerminalWindowRicciNonnegativeShell.{u} kappa sigma Phi) :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi :=
  terminalDerivativeBoundShell_of_uniformRmNormSqBoundShell_and_terminalRicciTensorBoundShell
    (uniformRmNormSqBoundShell_of_uniformScalarUpperBoundShell hPhi hscl)
    (terminalRicciTensorBoundShell_of_scalarUpperBoundShell_and_ricciNonnegativeShell
      (terminalWindowScalarUpperBoundShell_of_uniformScalarUpperBoundShell hscl) hric)

theorem terminalDerivativeBoundShell_of_uniformScalarUpperBoundShell_and_coneShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hscl : UniformScalarUpperBoundShell.{u} kappa sigma Phi)
    (hcone : TerminalWindowCurvatureOperatorConeShell.{u} kappa sigma Phi) :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi :=
  terminalDerivativeBoundShell_of_uniformScalarUpperBoundShell_and_ricciNonnegativeShell
    hPhi hscl (terminalWindowRicciNonnegativeShell_of_curvatureOperatorConeShell hcone)

theorem terminalDerivativeBoundShell_of_uniformScalarBoundShell_and_ricciNonnegativeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hscl : UniformScalarBoundShell.{u} kappa sigma Phi)
    (hric : TerminalWindowRicciNonnegativeShell.{u} kappa sigma Phi) :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi :=
  terminalDerivativeBoundShell_of_uniformRmNormSqBoundShell_and_terminalRicciTensorBoundShell
    (uniformRmNormSqBoundShell_of_uniformScalarBoundShell hPhi hscl)
    (terminalRicciTensorBoundShell_of_scalarUpperBoundShell_and_ricciNonnegativeShell
      (terminalWindowScalarUpperBoundShell_of_uniformScalarBoundShell hscl) hric)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.DifferentialGeometry.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

namespace KLim

theorem _root_.DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.KLim.ricciAt_nonnegative {kappa : ℝ} (hK : KappaSolutions.KLim (I := I) kappa F) :
    ∀ t ∈ D.carrier, ∀ x : F.M, ∀ v : TangentSpace I x,
      0 ≤ F.S.ricciAt t x (vec2 v v) := by
  intro t ht x v
  have hR : metricAlgebraicCurvatureTensorAt (I := I) (M := F.M) (F.S.metric t) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c v' w'
    have h := hK.nonnegativeCurvatureOperator t ht x n c v' w'
    simpa only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using h
  exact metricRicciAt_nonnegative_of_curvatureOperator_nonnegative (I := I)
    (F.S.metric t) x hR v

end KLim

theorem pointedFlowSeq_ricciAt_nonnegative_of_kLim
    (X : PointedFlowSeq.{u, uE, uH} (I := I)) {kappa : ℝ}
    (hK : ∀ i, KappaSolutions.KLim (I := I) kappa (X.term i)) :
    ∀ i, ∀ t ∈ X.D.carrier, ∀ x : (X.term i).M, ∀ v : TangentSpace I x,
      0 ≤ (X.term i).S.ricciAt t x (vec2 v v) :=
  fun i => KappaSolutions.KLim.ricciAt_nonnegative (X.term i) (hK i)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private theorem terminalWindow_subset_carrier {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) :
    Set.Icc (-(modelDepth eps)) 0 ⊆ (X.interval i).carrier := by
  intro s hs
  rw [X.carrier_eq i]
  exact ⟨by linarith [X.depth_buffer i, X.depth_pos i, hs.1], hs.2⟩

private theorem terminalWindowRmNormSqLe_of_scalarUpperBound_and_pinching
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (X : NormalizedSequence.{u} eps kappa sigma Phi) {C : ℝ}
    (hscal : ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
      (X.term i).S.scalar s x ≤ C) {i : ℕ} (hQ : 1 ≤ X.scale i)
    {s : ℝ} (hs : s ∈ Set.Icc (-(modelDepth eps)) 0) (y : (X.term i).M) :
    (X.term i).rmNormSq s y ≤
      (2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1))) ^ 2 := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hquarter : 4 * (max C 1 / 4) = max C 1 := by ring
  have hP : 0 < max C 1 / 4 := by positivity
  have hub : (X.term i).S.scalar s y ≤ 4 * (max C 1 / 4) := by
    rw [hquarter]
    exact le_trans (hscal i s hs y) (le_max_left C 1)
  have hbridge : RmNormBoundOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S (2 * Real.sqrt 3) :=
    fun t' w' basis horth _ ha =>
      sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S t' w'
        basis horth ha
  have hrm := sqrt_rmNormSq_le_of_scalar_le (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (by positivity) hbridge
    (hPhi.rescale (X.scale_pos i)) (X.pinching i) hdim (terminalWindow_subset_carrier X i hs)
    y hP hub
  have hfour := DifferentialGeometry.Analysis.rescalePinchingFunction_le_phi_one_mul_max hPhi hQ (C := C)
    (u := 4 * (max C 1 / 4)) (by rw [hquarter])
  have hzero := DifferentialGeometry.Analysis.rescalePinchingFunction_le_phi_one_mul_max hPhi hQ (C := C) (u := 0)
    (show (0 : ℝ) ≤ max C 1 from le_trans zero_le_one (le_max_right C 1))
  have hle : 2 * (2 * Real.sqrt 3) *
      (max C 1 / 4 + DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi (4 * (max C 1 / 4)) +
        DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi 0) ≤
      2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1)) := by
    have hsqrt3 : (0 : ℝ) ≤ 2 * Real.sqrt 3 := by positivity
    have hK : (0 : ℝ) ≤ Phi 1 * max C 1 :=
      le_of_lt (mul_pos (hPhi.pos 1) (lt_of_lt_of_le zero_lt_one (le_max_right C 1)))
    nlinarith [hfour, hzero, hsqrt3, hK]
  have hsqrt : Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S s y) ≤
      2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1)) :=
    le_trans hrm hle
  have hnonneg : 0 ≤ Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S s y :=
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric s) y 4
      (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric s) y)
  have hsq : Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S s y ≤
      (2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1))) ^ 2 := by
    rw [← Real.sq_sqrt hnonneg]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  calc (X.term i).rmNormSq s y
      = CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric s) y :=
        rmNormSq_eq_curvDerivNormSq X i s y
    _ = Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S s y := rfl
    _ ≤ (2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1))) ^ 2 := hsq

private theorem exists_terminalWindowRmNormSqBound_prefix
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (N : ℕ) :
    ∃ K : ℝ, ∀ i : ℕ, i < N → ∀ s ∈ Set.Icc (-(modelDepth eps)) 0,
      ∀ x : (X.term i).M, (X.term i).rmNormSq s x ≤ K := by
  induction N with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨K', hK'⟩ := X.source_bound N
    refine ⟨max K K', fun i hi s hs x => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact le_trans (hK i hlt s hs x) (le_max_left K K')
    · subst heq
      exact le_trans (hK' s (terminalWindow_subset_carrier X _ hs) x) (le_max_right K K')

theorem terminalWindowRmNormSqBound_of_scalarUpperBound_and_pinching
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (X : NormalizedSequence.{u} eps kappa sigma Phi) {C : ℝ}
    (hscal : ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
      (X.term i).S.scalar s x ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0,
      ∀ x : (X.term i).M, (X.term i).rmNormSq s x ≤ K := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (X.scale_tendsto.eventually (Filter.eventually_ge_atTop (1 : ℝ)))
  obtain ⟨K₀, hK₀⟩ := exists_terminalWindowRmNormSqBound_prefix X N
  refine ⟨max K₀ ((2 * (2 * Real.sqrt 3) * (max C 1 / 4 + 2 * (Phi 1 * max C 1))) ^ 2),
    le_trans (sq_nonneg _) (le_max_right K₀ _), fun i s hs x => ?_⟩
  by_cases hi : i < N
  · exact le_trans (hK₀ i hi s hs x) (le_max_left K₀ _)
  · exact le_trans
      (terminalWindowRmNormSqLe_of_scalarUpperBound_and_pinching hPhi X hscal
        (hN i (le_of_not_gt hi)) hs x) (le_max_right K₀ _)

theorem terminalWindowRmNormSqBound_of_scalarUpperBound_and_curvatureOperatorCone
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {C : ℝ}
    (hscal : ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
      (X.term i).S.scalar s x ≤ C)
    (hcone : ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
      metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.term i).M)
          ((X.term i).S.metric s) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (X.term i).M)) :
    ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
      (X.term i).rmNormSq s x ≤ ((Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * C) ^ 2 := by
  intro i s hs x
  have hbound := DifferentialGeometry.Geometry.Curvature.sqrt_metricRm_normSq_le_finrank_sq_mul_scalar (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    ((X.term i).S.metric s) x (hcone i s hs x)
  have hsqrt : Real.sqrt ((X.term i).rmNormSq s x) ≤
      (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * (X.term i).S.scalar s x := by
    simpa only [PointedFlowData.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
      metricRm04_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] using hbound
  have hle : Real.sqrt ((X.term i).rmNormSq s x) ≤
      (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * C :=
    le_trans hsqrt (mul_le_mul_of_nonneg_left (hscal i s hs x) (by positivity))
  have hnn : 0 ≤ (X.term i).rmNormSq s x := by
    have h : (X.term i).rmNormSq s x =
        Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S s x := by
      calc (X.term i).rmNormSq s x
          = CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric s) x :=
            rmNormSq_eq_curvDerivNormSq X i s x
        _ = Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S s x := rfl
    rw [h]
    exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric s) x 4
      (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric s) x)
  calc (X.term i).rmNormSq s x = (Real.sqrt ((X.term i).rmNormSq s x)) ^ 2 :=
        (Real.sq_sqrt hnn).symm
    _ ≤ ((Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * C) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2

theorem terminalParabolicRmBallBound_of_terminalWindowRmNormSqBound
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
      (X.term i).rmNormSq s x ≤ K) (ρ : ℝ) :
    TerminalParabolicRmBallBound X (-(modelDepth eps)) ρ := by
  refine ⟨K + 1, by linarith, fun i t ht y _ => ?_⟩
  rw [← rmNormSq_eq_curvDerivNormSq X i t y]
  exact le_trans (h i t ht y) (by linarith)

theorem bounded_curvature_at_distance_of_terminalWindowScalarUpperBoundShell_and_curvatureOperatorConeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hscl : TerminalWindowScalarUpperBoundShell.{u} kappa sigma Phi)
    (hcone : TerminalWindowCurvatureOperatorConeShell.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X ∧ TerminalDerivativeBounds X := by
  obtain ⟨e₁, he₁, hs⟩ := hscl
  obtain ⟨e₂, he₂, hc⟩ := hcone
  refine bounded_curvature_at_distance_of_terminalParabolicCurvatureBound
    ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X => ?_⟩
  obtain ⟨C, hC, hCbound⟩ := hs eps hp (le_trans hle (min_le_left e₁ e₂)) X
  have hconeX := hc eps hp (le_trans hle (min_le_right e₁ e₂)) X
  have hscal : ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
      (X.term i).S.scalar s x ≤ C := fun i s hs' x => hCbound i s hs' x
  have hrm : ∀ ρ : ℝ, 0 < ρ → TerminalParabolicRmBallBound X (-(modelDepth eps)) ρ :=
    fun ρ _ => terminalParabolicRmBallBound_of_terminalWindowRmNormSqBound X (sq_nonneg _)
      (terminalWindowRmNormSqBound_of_scalarUpperBound_and_curvatureOperatorCone X hscal hconeX)
      ρ
  obtain ⟨K', hK', hric'⟩ := terminalRicciTensorBound_of_scalarUpperBound_and_ricciNonnegative
    X hC hscal fun i s hs' x v =>
      metricRicciAt_nonnegative_of_curvatureOperator_nonnegative (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        ((X.term i).S.metric s) x (hconeX i s hs' x) v
  exact terminalParabolicCurvatureBound_of_scale_windows X (-(modelDepth eps)) hrm
    (terminalParabolicBallNesting_modelDepth_of_ricciTensorBound X hp hK' hric')

theorem bounded_curvature_at_distance_of_terminalWindowScalarUpperBoundShell_and_ricciNonnegativeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hscl : TerminalWindowScalarUpperBoundShell.{u} kappa sigma Phi)
    (hric : TerminalWindowRicciNonnegativeShell.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X ∧ TerminalDerivativeBounds X := by
  obtain ⟨e₁, he₁, hs⟩ := hscl
  obtain ⟨e₂, he₂, hr⟩ := hric
  refine bounded_curvature_at_distance_of_terminalParabolicCurvatureBound
    ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X => ?_⟩
  obtain ⟨C, hC, hCbound⟩ := hs eps hp (le_trans hle (min_le_left e₁ e₂)) X
  have hricX := hr eps hp (le_trans hle (min_le_right e₁ e₂)) X
  have hscal : ∀ i : ℕ, ∀ s ∈ Set.Icc (-(modelDepth eps)) 0, ∀ x : (X.term i).M,
      (X.term i).S.scalar s x ≤ C := fun i s hs' x => hCbound i s hs' x
  obtain ⟨K, hK, hb⟩ :=
    terminalWindowRmNormSqBound_of_scalarUpperBound_and_pinching hPhi X hscal
  have hrm : ∀ ρ : ℝ, 0 < ρ → TerminalParabolicRmBallBound X (-(modelDepth eps)) ρ :=
    fun ρ _ => terminalParabolicRmBallBound_of_terminalWindowRmNormSqBound X hK hb ρ
  obtain ⟨K', hK', hric'⟩ := terminalRicciTensorBound_of_scalarUpperBound_and_ricciNonnegative
    X hC hscal fun i s hs' x v => hricX i s hs' x v
  exact terminalParabolicCurvatureBound_of_scale_windows X (-(modelDepth eps)) hrm
    (terminalParabolicBallNesting_modelDepth_of_ricciTensorBound X hp hK' hric')

theorem terminalWindowShells_of_uniformScalarUpperBoundShell_and_curvatureOperatorConeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hscl : UniformScalarUpperBoundShell.{u} kappa sigma Phi)
    (hcone : TerminalWindowCurvatureOperatorConeShell.{u} kappa sigma Phi) :
    TerminalWindowScalarUpperBoundShell.{u} kappa sigma Phi ∧
      TerminalWindowRicciNonnegativeShell.{u} kappa sigma Phi :=
  ⟨terminalWindowScalarUpperBoundShell_of_uniformScalarUpperBoundShell hscl,
    terminalWindowRicciNonnegativeShell_of_curvatureOperatorConeShell hcone⟩

theorem terminalWindowCurvatureOperatorConeShell_of_uniformNonnegativeCurvatureOperatorShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformNonnegativeCurvatureOperatorShell.{u} kappa sigma Phi) :
    TerminalWindowCurvatureOperatorConeShell.{u} kappa sigma Phi := by
  obtain ⟨e, he, hcone⟩ := h
  refine ⟨e, he, fun eps hp hle X i s hs x => ?_⟩
  exact metricAlgebraicCurvatureTensorAt_mem_cone_of_pointedFlowNonnegativeCurvatureOperator
    (X.term i) s (hcone eps hp hle X i s ((terminalWindow_subset_carrier X i hs))) x

theorem terminalWindowShells_of_uniformScalarBoundShell_and_uniformNonnegativeCurvatureOperatorShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hscl : UniformScalarBoundShell.{u} kappa sigma Phi)
    (hcone : UniformNonnegativeCurvatureOperatorShell.{u} kappa sigma Phi) :
    TerminalWindowScalarUpperBoundShell.{u} kappa sigma Phi ∧
      TerminalWindowCurvatureOperatorConeShell.{u} kappa sigma Phi :=
  ⟨terminalWindowScalarUpperBoundShell_of_uniformScalarBoundShell hscl,
    terminalWindowCurvatureOperatorConeShell_of_uniformNonnegativeCurvatureOperatorShell hcone⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
