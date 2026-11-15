module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalShiDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BoundedCurvatureAtDistance
public import DifferentialGeometry.Geometry.Curvature.ScalarControlsRm

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem terminalDerivativeBoundShell_iff_boundedAtDistance_and_terminalDerivativeBounds
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    TerminalDerivativeBoundShell.{u} kappa sigma Phi ↔
      (∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          BoundedAtDistance X ∧ TerminalDerivativeBounds X) :=
  (boundedAtDistance_and_terminalDerivativeBounds_iff_terminalDerivativeBoundShell).symm

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff BigOperators

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem normSq_metricRm04_le_scalar_sq_of_ricci_nonnegative
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (hRic : RicciNonnegAt (I := I) (metricRicciAt (I := I) (M := M) g x)) :
    normSq0S (I := I) g x 4 (metricRm04 (I := I) (M := M) g x) ≤
      100 ^ 2 * (metricScalarAt (I := I) (M := M) g x) ^ 2 := by
  have hdimx : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
  obtain ⟨B, hB⟩ := exists_orthonormalBasisAt (I := I) g x hdimx
  have hinv : MetricInverseInBasis (I := I) g x B delta3 :=
    orthonormal_invBasis3 (I := I) g B hB
  have hsymm : RicciSymAt (I := I) (metricRicciAt (I := I) (M := M) g x) :=
    ricciSym_of_basis (I := I) B _ (fun i j => metricRicciSymm (I := I) g B delta3 hinv i j)
  have hbound := normSqLeOfFirstTrace (I := I) (g := g)
    (Ric := metricRicciAt (I := I) (M := M) g x)
    (scalar := metricScalarAt (I := I) (M := M) g x)
    (Rm04 := metricRm04At (I := I) (M := M) g x) hdimx hsymm hRic
    (fun basis horth => metricRiemannFromRicci3DTraceDataAt (I := I) g x basis horth)
  simpa only [metricRm04_apply] using hbound

theorem sqrt_normSq_metricRm04_le_hundred_mul_scalar_of_ricci_nonnegative
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (hRic : RicciNonnegAt (I := I) (metricRicciAt (I := I) (M := M) g x))
    (hscal : 0 ≤ metricScalarAt (I := I) (M := M) g x) :
    Real.sqrt (normSq0S (I := I) g x 4 (metricRm04 (I := I) (M := M) g x)) ≤
      100 * metricScalarAt (I := I) (M := M) g x := by
  have h := normSq_metricRm04_le_scalar_sq_of_ricci_nonnegative (I := I) g x hdim hRic
  have hsq : 100 ^ 2 * (metricScalarAt (I := I) (M := M) g x) ^ 2 =
      (100 * metricScalarAt (I := I) (M := M) g x) ^ 2 := by ring
  calc Real.sqrt (normSq0S (I := I) g x 4 (metricRm04 (I := I) (M := M) g x))
      ≤ Real.sqrt (100 ^ 2 * (metricScalarAt (I := I) (M := M) g x) ^ 2) :=
        Real.sqrt_le_sqrt h
    _ = Real.sqrt ((100 * metricScalarAt (I := I) (M := M) g x) ^ 2) := by rw [hsq]
    _ = |100 * metricScalarAt (I := I) (M := M) g x| := Real.sqrt_sq_eq_abs _
    _ = 100 * metricScalarAt (I := I) (M := M) g x :=
        abs_of_nonneg (by linarith)

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u uE uH

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem pointedFlowRmNormLeScalar_hundred_of_ricciNonnegative
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (hdim : Module.finrank ℝ E = 3)
    (F : PointedFlowData.{u, uE, uH} (I := I) D)
    (hric : ∀ t ∈ D.carrier, ∀ x : F.M, ∀ v : TangentSpace I x,
      0 ≤ F.S.ricciAt t x (vec2 v v))
    (hscal : ∀ t ∈ D.carrier, ∀ x : F.M, 0 ≤ F.S.scalar t x) :
    PointedFlowRmNormLeScalar (I := I) F 100 := by
  intro t ht x
  have h := sqrt_normSq_metricRm04_le_hundred_mul_scalar_of_ricci_nonnegative (I := I)
    (F.S.base.metric t) x hdim (fun v => hric t ht x v) (hscal t ht x)
  simpa only [PointedFlowData.rmNormSq, SolutionOn.family, SolutionFamily.rm04,
    metricRm04_apply, SolutionOn.scalar, SolutionFamily.scalar] using h

theorem uniformRmNormSqBound_of_uniformScalarBound_and_ricciNonnegative
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {C : ℝ} (hscal : ∀ i : ℕ, PointedFlowScalarBounded (X.term i) C)
    (hric : ∀ i : ℕ, ∀ t ∈ (X.interval i).carrier, ∀ x : (X.term i).M,
      ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel x, 0 ≤ (X.term i).S.ricciAt t x (vec2 v v)) :
    UniformRmNormSqBound X :=
  uniformRmNormSqBound_of_uniformScalarBound X (by norm_num : (0 : ℝ) ≤ 100) hscal fun i =>
    pointedFlowRmNormLeScalar_hundred_of_ricciNonnegative (I := Topology.Manifold.ThreeSpaceModel) (by simp [ThreeSpace])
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
          ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel x, 0 ≤ (X.term i).S.ricciAt s x (vec2 v v)) :
    UniformRicciTensorBound.{u} kappa sigma Phi := by
  refine ⟨C / 2, by linarith, epsStar, hepsStar, ?_⟩
  intro eps heps hle X i s hs x v
  have hv : 0 ≤ ((X.term i).S.base.metric s).inner x v v := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact (((X.term i).S.base.metric s).pos x v hv0).le
  have hscal' : metricScalarAt (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric s) x ≤ C :=
    hscal eps heps hle X i s hs x
  have hric' : 0 ≤ metricRicciAt (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric s) x (vec2 v v) :=
    hric eps heps hle X i s hs x v
  have hup := metricRicciAt_le_scalar_mul_inner_of_ricci_nonnegative (I := Topology.Manifold.ThreeSpaceModel)
    ((X.term i).S.base.metric s) x (by simp [ThreeSpace])
    (fun w => hric eps heps hle X i s hs x w) v
  have hdim : ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * (C / 2) = C := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    rw [h3]
    ring
  refine ⟨hric', ?_⟩
  have hchain : metricRicciAt (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric s) x (vec2 v v)
      ≤ ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * (C / 2) *
          ((X.term i).S.base.metric s).inner x v v := by
    calc metricRicciAt (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric s) x (vec2 v v)
        ≤ metricScalarAt (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric s) x *
            ((X.term i).S.base.metric s).inner x v v := hup
      _ ≤ C * ((X.term i).S.base.metric s).inner x v v :=
          mul_le_mul_of_nonneg_right hscal' hv
      _ = ((Module.finrank ℝ ThreeSpace : ℝ) - 1) * (C / 2) *
            ((X.term i).S.base.metric s).inner x v v := by rw [hdim]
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
          ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel x, 0 ≤ (X.term i).S.ricciAt t x (vec2 v v)) :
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
          ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel x, 0 ≤ (X.term i).S.ricciAt t x (vec2 v v))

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
          metricAlgebraicCurvatureTensorAt (I := Topology.Manifold.ThreeSpaceModel) (M := (X.term i).M)
            ((X.term i).S.base.metric t) x ∈
              algebraicCurvatureOperatorNonnegativeCone (I := Topology.Manifold.ThreeSpaceModel) (M := (X.term i).M)) :
    UniformScalarBoundAndRicciNonnegativeShell.{u} kappa sigma Phi :=
  ⟨epsStar, hepsStar, C, hC, hscal, fun eps hp hle X i t ht x v =>
    metricRicciAt_nonnegative_of_curvatureOperator_nonnegative (I := Topology.Manifold.ThreeSpaceModel)
      ((X.term i).S.base.metric t) x (hcone eps hp hle X i t ht x) v⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
