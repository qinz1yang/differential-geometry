module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalLowerBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornStructureHonest
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornStructureReduction
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator
public import DifferentialGeometry.Geometry.Neck.Scalar
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

open DifferentialGeometry.Topology.Homotopy.LoopModel

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

def ConeLimitEscapeShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi,
      SubsequenceCurvatureEscape X → Nonempty (ConeFlowLimit X.toFlowSequence)

theorem coneLimitEscapeShell_iff_noSubsequenceCurvatureEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    ConeLimitEscapeShell.{u} kappa sigma Phi ↔
      NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi := by
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, fun eps hp hle X hsub =>
      coneFlowLimit_not_nonempty (X := X.toFlowSequence) (h eps hp hle X hsub)⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, fun eps hp hle X hsub => (h eps hp hle X hsub).elim⟩

theorem boundedAtDistanceShell_iff_coneLimitEscapeShell_of_smallScale
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r) :
    BoundedAtDistanceShell.{u} kappa sigma Phi ↔ ConeLimitEscapeShell.{u} kappa sigma Phi := by
  obtain ⟨e₁, r, he₁, hr, hs⟩ := hsmall
  constructor
  · rintro ⟨e₂, he₂, hb⟩
    refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X hsub => ?_⟩
    exact (boundedAtDistance_iff_subsequenceCurvatureEscape_coneFlowLimit X hr
      (hs eps hp (le_trans hle (min_le_left e₁ e₂)) X)).mp
      (hb eps hp (le_trans hle (min_le_right e₁ e₂)) X) hsub
  · rintro ⟨e₂, he₂, hc⟩
    refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps hp hle X => ?_⟩
    by_contra hf
    exact coneFlowLimit_not_nonempty (X := X.toFlowSequence)
      (hc eps hp (le_trans hle (min_le_right e₁ e₂)) X
        ((subsequenceCurvatureEscape_iff_not_boundedAtDistance_of_curvatureBoundedWithin X hr
          (hs eps hp (le_trans hle (min_le_left e₁ e₂)) X)).mpr hf))

theorem boundedAtDistanceShell_of_smallScale_of_coneLimitEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (h : ConeLimitEscapeShell.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi :=
  (boundedAtDistanceShell_iff_coneLimitEscapeShell_of_smallScale hsmall).mpr h

theorem boundedAtDistanceShell_of_smallScale_of_finiteHornRealization_of_coneLimit
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (hhorn : FiniteControlledRadiusFiniteHornRealization.{u} kappa sigma Phi)
    (hcone : FiniteHornConeLimitShell.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi := by
  obtain ⟨e₁, r, he₁, hr, hs⟩ := hsmall
  obtain ⟨e₂, he₂, h₂⟩ := hhorn
  obtain ⟨e₃, he₃, h₃⟩ := hcone
  refine ⟨min (min e₁ e₂) e₃, lt_min (lt_min he₁ he₂) he₃, fun eps hp hle X => ?_⟩
  have hle₁ : eps ≤ e₁ := le_trans hle (le_trans (min_le_left (min e₁ e₂) e₃) (min_le_left e₁ e₂))
  have hle₂ : eps ≤ e₂ := le_trans hle (le_trans (min_le_left (min e₁ e₂) e₃) (min_le_right e₁ e₂))
  have hle₃ : eps ≤ e₃ := le_trans hle (min_le_right (min e₁ e₂) e₃)
  by_contra hf
  obtain ⟨k, hk, hF⟩ := exists_reindex_nonempty_finiteControlledRadius_of_subsequenceCurvatureEscape
    (X := X) ((subsequenceCurvatureEscape_iff_not_boundedAtDistance_of_curvatureBoundedWithin X hr
      (hs eps hp hle₁ X)).mpr hf)
  obtain ⟨H⟩ := h₂ eps hp hle₂ (X.reindex k hk) hF
  exact coneFlowLimit_not_nonempty (X := (X.reindex k hk).toFlowSequence)
    (h₃ eps hp hle₃ (X.reindex k hk) ⟨H⟩)

theorem boundedAtDistanceShell_of_smallScale_of_escapeFiniteHornRealization_of_coneLimit
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (hhorn : EscapeFiniteHornRealization.{u} kappa sigma Phi)
    (hcone : FiniteHornConeLimitShell.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi :=
  boundedAtDistanceShell_of_smallScale_of_finiteHornRealization_of_coneLimit hsmall
    (escapeFiniteHornRealization_iff_finiteControlledRadiusFiniteHornRealization.mp hhorn) hcone

theorem curvatureEscapeRealization_of_smallScale_of_finiteHornRealization_of_coneLimit
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (hhorn : FiniteControlledRadiusFiniteHornRealization.{u} kappa sigma Phi)
    (hcone : FiniteHornConeLimitShell.{u} kappa sigma Phi) :
    CurvatureEscapeRealization.{u} kappa sigma Phi :=
  curvatureEscapeRealization_of_boundedAtDistance
    (boundedAtDistanceShell_of_smallScale_of_finiteHornRealization_of_coneLimit
      hsmall hhorn hcone)

theorem finiteHornConeLimitShell_iff_not_nonempty_realizedFiniteHorn
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    FiniteHornConeLimitShell.{u} kappa sigma Phi ↔
      ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ¬ Nonempty (RealizedFiniteHorn X.toFlowSequence) := by
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, fun eps hp hle X hX =>
      coneFlowLimit_not_nonempty (X := X.toFlowSequence) (h eps hp hle X hX)⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, fun eps hp hle X hX => absurd hX (h eps hp hle X)⟩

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

structure ConeBlowupLimit {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) where
  delta : ℝ
  delta_pos : 0 < delta
  flow : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))
  limit_complete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (flow.atTime 0)
  patch : Set flow.M
  open_patch : IsOpen patch
  compact_patch : IsCompact (closure patch)
  connected_patch : IsConnected patch
  base_mem : flow.basepoint ∈ patch
  cone : DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.ConeChart (flow.S.metric 0) patch
  nonflat : ∃ x ∈ patch, metricScalarAt (flow.S.metric 0) x ≠ 0
  nonnegative : ∀ s ∈ Set.Icc (-delta) 0, SecLower (flow.S.metric s) 0 patch
  normalized : PointedFlowScalarAtBase flow 1
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  scale : ℕ → ℝ
  scale_pos : ∀ i, 0 < scale i
  scale_tendsto : Filter.Tendsto scale Filter.atTop Filter.atTop
  map : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel flow.M (X.term (subseq i)).M ∞
  contains_patch : ∀ i, patch ⊆ (map i).source
  window : ∀ᶠ i in Filter.atTop,
    Set.Icc (-delta / scale i) 0 ⊆ (X.interval (subseq i)).carrier
  rate : ℕ → ℝ
  rate_pos : ∀ i, 0 < rate i
  rate_tendsto : Filter.Tendsto rate Filter.atTop (nhds 0)
  annular_convergence : ∀ K : Set flow.M, IsCompact K → K ⊆ patch → ∀ m : ℕ,
    ∀ᶠ i in Filter.atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => flow.S.metric s)
      (rescaledMetric (X.term (subseq i)).S 0 (scale i) (scale_pos i))
      (map i) K (Set.Icc (-delta) 0) m (rate i))

namespace ConeBlowupLimit

variable {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
  {X : NormalizedSequence.{u} eps kappa sigma Phi}

def toConeFlowLimit (L : ConeBlowupLimit X) : ConeFlowLimit X.toFlowSequence where
  delta := L.delta
  delta_pos := L.delta_pos
  flow := L.flow
  patch := L.patch
  open_patch := L.open_patch
  compact_patch := L.compact_patch
  connected_patch := L.connected_patch
  base_mem := L.base_mem
  cone := L.cone
  nonnegative := L.nonnegative
  normalized := L.normalized
  subseq := L.subseq
  strictMono := L.strictMono
  scale := L.scale
  scale_pos := L.scale_pos
  scale_tendsto := L.scale_tendsto
  map := L.map
  contains_patch := L.contains_patch
  window := L.window
  converges := by
    intro K hK hKU m eps heps
    filter_upwards [L.annular_convergence K hK hKU m,
      L.rate_tendsto.eventually (eventually_lt_nhds heps)] with i hi hri
    exact ⟨(hi.some).mono (subset_refl K) le_rfl hri.le⟩

theorem false (L : ConeBlowupLimit X) : False :=
  solution_cone_terminal_exclusion L.flow.S L.flow.isSolution (by linarith [L.delta_pos])
    (by intro t ht; exact ht) (by intro t ht; exact ht) L.patch L.cone L.nonnegative L.nonflat

theorem not_subsequenceCurvatureEscape (L : ConeBlowupLimit X) :
    ¬ SubsequenceCurvatureEscape X :=
  fun _ => L.false

end ConeBlowupLimit

theorem not_nonempty_coneBlowupLimit {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} :
    ¬ Nonempty (ConeBlowupLimit X) :=
  fun h => h.elim fun L => L.false

def ConeBlowupLimitRealization.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi,
      SubsequenceCurvatureEscape X → Nonempty (ConeBlowupLimit X)

theorem coneLimitEscapeShell_of_coneBlowupLimitRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ConeBlowupLimitRealization.{u} kappa sigma Phi) :
    ConeLimitEscapeShell.{u} kappa sigma Phi := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun eps hp hle X hsub =>
    (hb eps hp hle X hsub).map fun L => L.toConeFlowLimit⟩

theorem noSubsequenceCurvatureEscapeShell_of_coneBlowupLimitRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ConeBlowupLimitRealization.{u} kappa sigma Phi) :
    NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun eps hp hle X =>
    fun hsub => (hb eps hp hle X hsub).elim fun L => L.not_subsequenceCurvatureEscape hsub⟩

theorem coneBlowupLimitRealization_iff_noSubsequenceCurvatureEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    ConeBlowupLimitRealization.{u} kappa sigma Phi ↔
      NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi :=
  ⟨noSubsequenceCurvatureEscapeShell_of_coneBlowupLimitRealization,
    fun ⟨e, he, hn⟩ => ⟨e, he, fun eps hp hle X hsub => (hn eps hp hle X hsub).elim⟩⟩

theorem coneLimitEscapeShell_iff_coneBlowupLimitRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    ConeLimitEscapeShell.{u} kappa sigma Phi ↔
      ConeBlowupLimitRealization.{u} kappa sigma Phi :=
  ⟨fun h => coneBlowupLimitRealization_iff_noSubsequenceCurvatureEscapeShell.mpr
      (coneLimitEscapeShell_iff_noSubsequenceCurvatureEscapeShell.mp h),
    coneLimitEscapeShell_of_coneBlowupLimitRealization⟩

theorem boundedAtDistanceShell_of_smallScale_of_coneBlowupLimitRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (h : ConeBlowupLimitRealization.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi :=
  boundedAtDistanceShell_of_smallScale_of_coneLimitEscapeShell hsmall
    (coneLimitEscapeShell_of_coneBlowupLimitRealization h)

theorem curvatureEscapeRealization_of_smallScale_of_coneBlowupLimitRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (h : ConeBlowupLimitRealization.{u} kappa sigma Phi) :
    CurvatureEscapeRealization.{u} kappa sigma Phi :=
  curvatureEscapeRealization_of_boundedAtDistance
    (boundedAtDistanceShell_of_smallScale_of_coneBlowupLimitRealization hsmall h)

theorem boundedAtDistanceShell_of_modelCurvatureBound_of_coneBlowupLimitRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) (hsigma : 0 < sigma)
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (h : ConeBlowupLimitRealization.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi := by
  obtain ⟨e, r, he, hr, hb⟩ := exists_pos_curvatureBoundedWithin_of_modelScale hmod
  exact boundedAtDistanceShell_of_smallScale_of_coneBlowupLimitRealization
    ⟨e, r, he, hr, fun eps hp hle X => hb eps hp hle sigma hsigma Phi hPhi X⟩ h

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

private def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.emptyConeChart :
    ConeChart (euclideanMetric (E := ThreeSpace)) (∅ : Set ThreeSpace) where
  surface := EuclideanSpace ℝ (Fin 2)
  metric := euclideanMetric (E := EuclideanSpace ℝ (Fin 2))
  map :=
    { toPartialEquiv :=
        { toFun := fun _ => (0 : ThreeSpace)
          invFun := fun _ => (0, 0)
          source := ∅
          target := ∅
          map_source' := fun x hx => absurd hx (by simp)
          map_target' := fun x hx => absurd hx (by simp)
          left_inv' := fun x hx => absurd hx (by simp)
          right_inv' := fun x hx => absurd hx (by simp) }
      open_source := isOpen_empty
      open_target := isOpen_empty
      contMDiffOn_toFun := fun x hx => absurd hx (by simp)
      contMDiffOn_invFun := fun x hx => absurd hx (by simp) }
  positive_radius := fun z hz => absurd hz (by simp)
  target_eq := rfl
  radial_metric := fun z hz => absurd hz (by simp)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.exists_coneChart_not_exists_metricScalarAt_ne_zero :
    ∃ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace) (U : Set ThreeSpace),
      Nonempty (ConeChart g U) ∧ ¬ ∃ x ∈ U, metricScalarAt g x ≠ 0 :=
  ⟨euclideanMetric (E := ThreeSpace), ∅, ⟨⟨emptyConeChart⟩, by simp⟩⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

theorem metricPullbackTendsto_reindex
    {X : Compactness.Foundations.PointedFlowSeq (I := I)}
    {L : Compactness.Foundations.PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : Compactness.Foundations.MetricPullbackTendsto (I := I) Φ)
    (φ : Nat → Nat) (hφ : StrictMono φ) :
    Compactness.Foundations.MetricPullbackTendsto (I := I) (Φ.compSubseq φ hφ) := by
  intro t ht x v w
  exact (h t ht x v w).comp hφ.tendsto_atTop

theorem scalarPullbackTendsto_reindex
    {X : Compactness.Foundations.PointedFlowSeq (I := I)}
    {L : Compactness.Foundations.PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : Compactness.Foundations.ScalarPullbackTendsto (I := I) Φ)
    (φ : Nat → Nat) (hφ : StrictMono φ) :
    Compactness.Foundations.ScalarPullbackTendsto (I := I) (Φ.compSubseq φ hφ) := by
  intro t ht x
  exact (h t ht x).comp hφ.tendsto_atTop

theorem ricciPullbackTendsto_reindex
    {X : Compactness.Foundations.PointedFlowSeq (I := I)}
    {L : Compactness.Foundations.PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : Compactness.Foundations.RicciPullbackTendsto (I := I) Φ)
    (φ : Nat → Nat) (hφ : StrictMono φ) :
    Compactness.Foundations.RicciPullbackTendsto (I := I) (Φ.compSubseq φ hφ) := by
  intro t ht x v w
  exact (h t ht x v w).comp hφ.tendsto_atTop

theorem ricNormPullback_reindex
    {X : Compactness.Foundations.PointedFlowSeq (I := I)}
    {L : Compactness.Foundations.PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : Compactness.Foundations.RicNormPullback (I := I) Φ)
    (φ : Nat → Nat) (hφ : StrictMono φ) :
    Compactness.Foundations.RicNormPullback (I := I) (Φ.compSubseq φ hφ) := by
  intro t ht x
  exact (h t ht x).comp hφ.tendsto_atTop

def SourceDomainMetricDataReindexing
    {X : Compactness.Foundations.PointedFlowSeq (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {subseq : Nat → Nat}
    (Φ : Compactness.Foundations.PointedCGHMaps (I := I) X P subseq) (φ : Nat → Nat) (hφ : StrictMono φ) : Prop :=
  ∀ D : ∀ k : Nat, Compactness.Foundations.SourceDomainMetricData (I := I) Φ k,
    ∃ D' : ∀ k : Nat, Compactness.Foundations.SourceDomainMetricData (I := I) (Φ.compSubseq φ hφ) k,
      ∀ (k : Nat) (K : Set P.M) (p : Nat) (t : Real),
        (D' k).derivNormSupOn (I := I) K p t = (D (φ k)).derivNormSupOn (I := I) K p t

theorem smoothCGHConverges_compSubseq_of_sourceDomainMetricDataReindexing
    {X : Compactness.Foundations.PointedFlowSeq (I := I)}
    {L : Compactness.Foundations.PointedFlowData (I := I) X.D}
    {subseq : Nat → Nat}
    (hc : Compactness.Foundations.SmoothCGHConverges (I := I) X L subseq)
    (φ : Nat → Nat) (hφ : StrictMono φ)
    (h : SourceDomainMetricDataReindexing (I := I) hc.spatial.maps φ hφ) :
    Nonempty (Compactness.Foundations.SmoothCGHConverges (I := I) X L (subseq ∘ φ)) := by
  obtain ⟨D', hD'⟩ := h hc.spatial.metrics.domain
  refine ⟨{
    spatial := {
      maps := hc.spatial.maps.compSubseq φ hφ
      metrics := {
        domain := D'
        converges := by
          intro K hK p t ht ε hε
          obtain ⟨k0, hk0⟩ := hc.spatial.metrics.converges K hK p t ht ε hε
          refine ⟨k0, fun k hk => ?_⟩
          obtain ⟨hsrc, hbound⟩ := hk0 (φ k) (le_trans hk hφ.le_apply)
          exact ⟨by simpa only [Compactness.Foundations.PointedCGHMaps.compSubseq_source] using hsrc,
            by rw [hD' k K p t]; exact hbound⟩ } }
    metric_converges := metricPullbackTendsto_reindex (I := I) hc.metric_converges φ hφ
    scalar_converges := scalarPullbackTendsto_reindex (I := I) hc.scalar_converges φ hφ
    ricci_converges := ricciPullbackTendsto_reindex (I := I) hc.ricci_converges φ hφ
    ricciNorm_converges := ricNormPullback_reindex (I := I) hc.ricciNorm_converges φ hφ
    spacetime := {
      converges_on_windows := by
        intro K hK p a b hab ε hε
        obtain ⟨k0, hk0⟩ := hc.spacetime.converges_on_windows K hK p a b hab ε hε
        refine ⟨k0, fun k hk => ?_⟩
        obtain ⟨hsrc, hbound⟩ := hk0 (φ k) (le_trans hk hφ.le_apply)
        exact ⟨by simpa only [Compactness.Foundations.PointedCGHMaps.compSubseq_source] using hsrc,
          fun t ht => by rw [hD' k K p t]; exact hbound t ht⟩ } }⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

noncomputable abbrev parabolicRescale {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier) :
    PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (parabolicInterval D t Q ht) where
  M := F.M
  topology := F.topology
  charted := F.charted
  smooth := F.smooth
  sigmaCompact := F.sigmaCompact
  t2 := F.t2
  t2TangentBundle := F.t2TangentBundle
  basepoint := F.basepoint
  S := parabolicSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S t Q hQ
  isSolution := parabolicSolution_isSolutionOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S F.isSolution t Q hQ ht

@[simp] theorem parabolicRescale_basepoint {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier) :
    (parabolicRescale F t Q hQ ht).basepoint = F.basepoint := rfl

@[simp] theorem parabolicRescale_solution {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier) :
    (parabolicRescale F t Q hQ ht).S =
      parabolicSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S t Q hQ := rfl

theorem parabolicRescale_metric {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (s : ℝ) :
    (parabolicRescale F t Q hQ ht).S.metric s =
      DifferentialGeometry.scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Q hQ
        (F.S.metric (parabolicTime t Q s)) := by
  rw [parabolicRescale_solution, parabolicSolution_metric]

theorem parabolicRescale_scalar {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (s : ℝ) (x : F.M) :
    (parabolicRescale F t Q hQ ht).S.scalar s x =
      Q⁻¹ * F.S.scalar (parabolicTime t Q s) x := by
  rw [parabolicRescale_solution, parabolicSolution_scalar]

theorem parabolicRescale_rm04 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (s : ℝ) (x : F.M) (v : Fin 4 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((parabolicRescale F t Q hQ ht).S.metric s) x v =
      Q * metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric (parabolicTime t Q s)) x v := by
  have h := congrArg (fun A : Tensor04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := F.M) x => A v)
    (parabolicSolution_rm04 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S t Q hQ s x)
  simpa only [parabolicRescale_solution, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply,
    smul_apply, smul_eq_mul] using h

theorem parabolicRescale_rmNormSq {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (s : ℝ) (x : F.M) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((parabolicRescale F t Q hQ ht).S.metric s) x 4
        (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((parabolicRescale F t Q hQ ht).S.metric s) x) =
      (Q⁻¹) ^ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        (F.S.metric (parabolicTime t Q s)) x 4
        (metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric (parabolicTime t Q s)) x) := by
  have h := parabolicRmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.S t Q hQ s x
  simpa only [parabolicRescale_solution, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using h

theorem parabolicRescale_scalarAtBase {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (hbase : F.S.scalar t F.basepoint = Q) :
    PointedFlowScalarAtBase (parabolicRescale F t Q hQ ht) 1 := by
  have hcoe : (parabolicRescale F t Q hQ ht).basepoint = F.basepoint := rfl
  change (parabolicRescale F t Q hQ ht).S.scalar 0
    (parabolicRescale F t Q hQ ht).basepoint = 1
  rw [hcoe, parabolicRescale_scalar, parabolicTime_zero, hbase]
  field_simp

theorem parabolicRescale_curvDerivNormSq {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (s : ℝ) (y : F.M) :
    CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((parabolicRescale F t Q hQ ht).S.metric s) y =
      (Q⁻¹) ^ 2 * CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0
        (F.S.metric (parabolicTime t Q s)) y := by
  have h₁ : CurvatureOperator.Derivatives.curvCovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := F.M)
      ((parabolicRescale F t Q hQ ht).S.metric s) 0 =
      metricRm04 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := F.M)
        ((parabolicRescale F t Q hQ ht).S.metric s) := rfl
  have h₂ : CurvatureOperator.Derivatives.curvCovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := F.M)
      (F.S.metric (parabolicTime t Q s)) 0 =
      metricRm04 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := F.M) (F.S.metric (parabolicTime t Q s)) := rfl
  rw [CurvatureOperator.Derivatives.curvDerivNormSq, CurvatureOperator.Derivatives.curvDerivNormSq, h₁, h₂, metricRm04_apply, metricRm04_apply]
  exact parabolicRescale_rmNormSq F t Q hQ ht s y

theorem secLower_parabolicRescale {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (s : ℝ) (U : Set F.M) :
    SecLower ((parabolicRescale F t Q hQ ht).S.metric s) 0 U ↔
      SecLower (F.S.metric (parabolicTime t Q s)) 0 U := by
  rw [parabolicRescale_metric]
  simpa only [zero_mul] using
    (DifferentialGeometry.Geometry.Curvature.DimensionThree.secLower_scaleMetric_iff
      (a := Q) (c := 0) hQ (F.S.metric (parabolicTime t Q s)) U)

def ParabolicRmBallBound {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D)
    (s scale ρ C : ℝ) : Prop :=
  ∀ y : F.M,
    ENNReal.ofReal scale *
        riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric s) F.basepoint y ≤
      ENNReal.ofReal ρ →
    CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 (F.S.metric s) y ≤ C

theorem parabolicRescale_rmBallBound_iff {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D) (t Q : ℝ) (hQ : 0 < Q) (ht : t ∈ D.carrier)
    (s scale ρ C : ℝ) :
    ParabolicRmBallBound (parabolicRescale F t Q hQ ht) s scale ρ C ↔
      ParabolicRmBallBound F (parabolicTime t Q s) (Real.sqrt Q * scale) ρ (Q ^ 2 * C) := by
  have hcoef : Q ^ 2 * (Q⁻¹) ^ 2 = 1 := by
    field_simp
  have hcoef' : (Q⁻¹) ^ 2 * Q ^ 2 = 1 := by
    rw [mul_comm, hcoef]
  have hdist : ∀ y : F.M,
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((parabolicRescale F t Q hQ ht).S.metric s)
          (parabolicRescale F t Q hQ ht).basepoint y =
        ENNReal.ofReal (Real.sqrt Q) *
          riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric (parabolicTime t Q s))
            F.basepoint y := by
    intro y
    rw [parabolicRescale_basepoint, parabolicRescale_metric, edistOf_scale]
  have hkey : ∀ e : ℝ≥0∞,
      ENNReal.ofReal (Real.sqrt Q * scale) * e =
        ENNReal.ofReal scale * (ENNReal.ofReal (Real.sqrt Q) * e) := by
    intro e
    calc ENNReal.ofReal (Real.sqrt Q * scale) * e
        = (ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal scale) * e := by
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
      _ = ENNReal.ofReal scale * (ENNReal.ofReal (Real.sqrt Q) * e) := by
          rw [mul_comm (ENNReal.ofReal (Real.sqrt Q)) (ENNReal.ofReal scale), mul_assoc]
  have hscaled : ∀ y : F.M,
      ENNReal.ofReal scale *
          riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((parabolicRescale F t Q hQ ht).S.metric s)
            (parabolicRescale F t Q hQ ht).basepoint y ≤ ENNReal.ofReal ρ ↔
        ENNReal.ofReal (Real.sqrt Q * scale) *
          riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric (parabolicTime t Q s)) F.basepoint y ≤
            ENNReal.ofReal ρ := by
    intro y
    rw [hdist y]
    exact ⟨fun h => by
      rw [hkey]
      exact h, fun h => by
      rw [← hkey]
      exact h⟩
  constructor
  · intro h y hy
    have hy' := (hscaled y).mpr hy
    have h₁ := h y hy'
    rw [parabolicRescale_curvDerivNormSq] at h₁
    calc CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 (F.S.metric (parabolicTime t Q s)) y
        = Q ^ 2 * ((Q⁻¹) ^ 2 *
            CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 (F.S.metric (parabolicTime t Q s)) y) := by
          rw [← mul_assoc, hcoef, one_mul]
      _ ≤ Q ^ 2 * C := mul_le_mul_of_nonneg_left h₁ (by positivity)
  · intro h y hy
    have hy' := (hscaled y).mp hy
    have h₁ := h y hy'
    rw [parabolicRescale_curvDerivNormSq]
    calc (Q⁻¹) ^ 2 * CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0
          (F.S.metric (parabolicTime t Q s)) y
        ≤ (Q⁻¹) ^ 2 * (Q ^ 2 * C) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = C := by rw [← mul_assoc, hcoef', one_mul]

theorem normalizedSequence_zero_mem {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) :
    0 ∈ (X.interval i).carrier := by
  rw [X.carrier_eq i]
  exact ⟨by linarith [X.depth_pos i], le_rfl⟩

noncomputable abbrev parabolicRescaledSlice {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) :
    PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
      (parabolicInterval (X.interval i) 0 (X.scale i) (normalizedSequence_zero_mem X i)) :=
  parabolicRescale (X.term i) 0 (X.scale i) (X.scale_pos i) (normalizedSequence_zero_mem X i)

theorem parabolicRescaledSlice_metric_eq_rescaledMetric {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) (s : ℝ) :
    (parabolicRescaledSlice X i).S.metric s =
      rescaledMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i).S 0 (X.scale i) (X.scale_pos i) s := by
  rw [parabolicRescale_metric]
  rfl

theorem parabolicRescaledSlice_rmBallBound_iff {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (i : ℕ) (s scale ρ C : ℝ) :
    ParabolicRmBallBound (parabolicRescaledSlice X i) s scale ρ C ↔
      ParabolicRmBallBound (X.term i) (parabolicTime 0 (X.scale i) s)
        (Real.sqrt (X.scale i) * scale) ρ ((X.scale i) ^ 2 * C) :=
  parabolicRescale_rmBallBound_iff (X.term i) 0 (X.scale i) (X.scale_pos i)
    (normalizedSequence_zero_mem X i) s scale ρ C

def TerminalScaledRmBallBound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (start ρ C : ℝ) : Prop :=
  ∀ i, ∀ s ∈ Set.Icc start 0,
    ParabolicRmBallBound (X.term i) (parabolicTime 0 (X.scale i) s)
      (Real.sqrt (X.scale i)) ρ ((X.scale i) ^ 2 * C)

theorem parabolicRescaledSlice_rmBallBound_of_terminalScaledRmBallBound
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) {start ρ C : ℝ}
    (h : TerminalScaledRmBallBound X start ρ C) :
    ∀ i, ∀ s ∈ Set.Icc start 0,
      ParabolicRmBallBound (parabolicRescaledSlice X i) s 1 ρ C := by
  intro i s hs
  rw [parabolicRescaledSlice_rmBallBound_iff, mul_one]
  exact h i s hs

structure RescaledLimitFlow {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) where
  delta : ℝ
  delta_pos : 0 < delta
  flow : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))
  limit_complete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (flow.atTime 0)
  normalized : PointedFlowScalarAtBase flow 1
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  scale : ℕ → ℝ
  scale_pos : ∀ i, 0 < scale i
  scale_tendsto : Filter.Tendsto scale Filter.atTop Filter.atTop
  scale_eq : ∀ i, scale i = X.scale (subseq i)
  map : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel flow.M (X.term (subseq i)).M ∞
  window : ∀ᶠ i in Filter.atTop,
    Set.Icc (-delta / scale i) 0 ⊆ (X.interval (subseq i)).carrier
  rate : ℕ → ℝ
  rate_pos : ∀ i, 0 < rate i
  rate_tendsto : Filter.Tendsto rate Filter.atTop (nhds 0)
  annular_convergence : ∀ K : Set flow.M, IsCompact K → ∀ m : ℕ,
    ∀ᶠ i in Filter.atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => flow.S.metric s)
      (rescaledMetric (X.term (subseq i)).S 0 (scale i) (scale_pos i))
      (map i) K (Set.Icc (-delta) 0) m (rate i))

structure LimitConeData {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} (L : RescaledLimitFlow X) where
  patch : Set L.flow.M
  open_patch : IsOpen patch
  compact_patch : IsCompact (closure patch)
  connected_patch : IsConnected patch
  base_mem : L.flow.basepoint ∈ patch
  cone : DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.ConeChart (L.flow.S.metric 0) patch
  nonflat : ∃ x ∈ patch, metricScalarAt (L.flow.S.metric 0) x ≠ 0
  nonnegative : ∀ s ∈ Set.Icc (-L.delta) 0, SecLower (L.flow.S.metric s) 0 patch
  contains_patch : ∀ i, patch ⊆ (L.map i).source

namespace RescaledLimitFlow

variable {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
  {X : NormalizedSequence.{u} eps kappa sigma Phi}

noncomputable def toConeBlowupLimit (L : RescaledLimitFlow X) (D : LimitConeData L) :
    ConeBlowupLimit X where
  delta := L.delta
  delta_pos := L.delta_pos
  flow := L.flow
  limit_complete := L.limit_complete
  patch := D.patch
  open_patch := D.open_patch
  compact_patch := D.compact_patch
  connected_patch := D.connected_patch
  base_mem := D.base_mem
  cone := D.cone
  nonflat := D.nonflat
  nonnegative := D.nonnegative
  normalized := L.normalized
  subseq := L.subseq
  strictMono := L.strictMono
  scale := L.scale
  scale_pos := L.scale_pos
  scale_tendsto := L.scale_tendsto
  map := L.map
  contains_patch := D.contains_patch
  window := L.window
  rate := L.rate
  rate_pos := L.rate_pos
  rate_tendsto := L.rate_tendsto
  annular_convergence := fun K hK _ m => L.annular_convergence K hK m

theorem false (L : RescaledLimitFlow X) (D : LimitConeData L) : False :=
  (L.toConeBlowupLimit D).false

end RescaledLimitFlow

def ParabolicConeUpgradeRealization.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, SubsequenceCurvatureEscape X →
      ∃ L : RescaledLimitFlow X, Nonempty (LimitConeData L)

theorem coneBlowupLimitRealization_of_parabolicConeUpgradeRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ParabolicConeUpgradeRealization.{u} kappa sigma Phi) :
    ConeBlowupLimitRealization.{u} kappa sigma Phi := by
  obtain ⟨e, he, hb⟩ := h
  refine ⟨e, he, fun eps hp hle X hsub => ?_⟩
  obtain ⟨L, ⟨D⟩⟩ := hb eps hp hle X hsub
  exact ⟨L.toConeBlowupLimit D⟩

theorem noSubsequenceCurvatureEscapeShell_of_parabolicConeUpgradeRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ParabolicConeUpgradeRealization.{u} kappa sigma Phi) :
    NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun eps hp hle X hsub => by
    obtain ⟨L, ⟨D⟩⟩ := hb eps hp hle X hsub
    exact L.false D⟩

theorem coneLimitEscapeShell_of_parabolicConeUpgradeRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ParabolicConeUpgradeRealization.{u} kappa sigma Phi) :
    ConeLimitEscapeShell.{u} kappa sigma Phi :=
  coneLimitEscapeShell_of_coneBlowupLimitRealization
    (coneBlowupLimitRealization_of_parabolicConeUpgradeRealization h)

theorem parabolicConeUpgradeRealization_iff_noSubsequenceCurvatureEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    ParabolicConeUpgradeRealization.{u} kappa sigma Phi ↔
      NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi := by
  constructor
  · exact noSubsequenceCurvatureEscapeShell_of_parabolicConeUpgradeRealization
  · rintro ⟨e, he, hno⟩
    exact ⟨e, he, fun eps hp hle X hsub => (hno eps hp hle X hsub).elim⟩

theorem not_nonempty_limitConeData {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} (L : RescaledLimitFlow X) :
    ¬ Nonempty (LimitConeData L) :=
  fun h => h.elim fun D => L.false D

theorem parabolicRmBallBound_of_flat_slice {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D) (s scale ρ : ℝ)
    (hflat : ∀ y : F.M, metricRm04At (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric s) y = 0) :
    ParabolicRmBallBound F s scale ρ 0 := by
  intro y _
  rw [CurvatureOperator.Derivatives.curvDerivNormSq]
  have hzero : CurvatureOperator.Derivatives.curvCovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := F.M) (F.S.metric s) 0 =
      metricRm04 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := F.M) (F.S.metric s) := rfl
  rw [hzero, metricRm04_apply, hflat y]
  simpa using ((DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_zero_iff (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (F.S.metric s) y 4 0).mpr rfl).le

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
