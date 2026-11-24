module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.CoreBase
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCompactSlimFaces
public import DifferentialGeometry.Analysis.Calculus.AdjustmentFactorization
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRemainderInSource
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSupply
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Topology.Surface.Recognition.EmbeddedFacePartition
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroDomainsOfSelectedCores
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedSmoothCore
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
public import DifferentialGeometry.Geometry.Collapse.Boundary.Charts
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspRequest
public import DifferentialGeometry.Geometry.Collapse.Boundary.BoundaryDataGeometry
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedInterior
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortGlobalBlockMapBridge
public import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockProfile
public import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockModel
public import DifferentialGeometry.Geometry.Fibration.StagePlaneData
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.CuspLocalModel
public import DifferentialGeometry.Topology.Support.Invariant
public import DifferentialGeometry.Geometry.Collapse.BoundaryCircle.VerticalLocalModel
public import DifferentialGeometry.Topology.Fibration.LocalProductChart

@[expose] public section

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F}

local notation "BI" => BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
local notation "BA" => BoundaryAmbient BI (Fin P.cusp.count)

namespace BoundarySupplyCore

def isSlimEdgeOrZero : BI → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr _))) => false

def isSlimOrZero : BI → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr _))) => false

def isStageOneTag : BI → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr t))) => !t

def isStageTwoTag : BI → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr (.inl _))) => true
  | .inr (.inr (.inr (.inr t))) => !t

def stageTags : Fin 3 → Finset BI :=
  ![Finset.univ, Finset.univ.filter fun t => isSlimEdgeOrZero t = true,
    Finset.univ.filter fun t => isSlimOrZero t = true]

def stageTagsWithScale : Fin 3 → Finset BI :=
  ![Finset.univ, Finset.univ.filter fun t => isStageOneTag t = true,
    Finset.univ.filter fun t => isStageTwoTag t = true]

def circleMarker (j : CircleIdx (M := M) (Bscale := Bscale) (F := F)) : BA →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inl (.inl j))

def circleVector (j : CircleIdx (M := M) (Bscale := Bscale) (F := F)) : BA →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inl (.inl j))

def edgeMarker (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F)) : BA →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
    (Sum.inl (.inr (.inr (.inl j))))

def edgeVector (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F)) : BA →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
    (Sum.inl (.inr (.inr (.inl j))))

def slimMarker (j : SlimIdx (M := M) (Bscale := Bscale) (F := F)) : BA →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
    (Sum.inl (.inr (.inl j)))

def slimVector (j : SlimIdx (M := M) (Bscale := Bscale) (F := F)) : BA →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
    (Sum.inl (.inr (.inl j)))

def heightMarker : BA →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inl (edgeTag (M := M) (Bscale := Bscale) (F := F)))

def heightVector : BA →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inl (edgeTag (M := M) (Bscale := Bscale) (F := F)))

def heightFun : BA →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).comp
    (blockVectorCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
      (Sum.inl (edgeTag (M := M) (Bscale := Bscale) (F := F))))

def circleCutoffW (j : CircleIdx (M := M) (Bscale := Bscale) (F := F)) : W.Carrier → ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  Subtype.val.extend (F.circle.cutoff j.1) 0

def circleCoordW (j : CircleIdx (M := M) (Bscale := Bscale) (F := F)) : W.Carrier → ℝ² :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  Subtype.val.extend (F.circle.coord j.1) 0

def edgeCutoffW (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F)) : W.Carrier → ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  Subtype.val.extend (F.edgeB.cutoff j.1) 0

def edgeCoordW (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F)) : W.Carrier → ℝ² :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  Subtype.val.extend (fun x => planeAxis (F.edgeB.coord j.1 x)) 0

def edgeDomW (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F)) : Set W.Carrier :=
  letI := inducedMetricSpace M.metric
  Subtype.val '' ball j.1 (100 * Δ * Bscale.rho j.1)

def slimCutoffW (j : SlimIdx (M := M) (Bscale := Bscale) (F := F)) : W.Carrier → ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  Subtype.val.extend (F.slim.cutoff j.1) 0

def slimCoordW (j : SlimIdx (M := M) (Bscale := Bscale) (F := F)) : W.Carrier → ℝ² :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  Subtype.val.extend (fun x => planeAxis
    ((F.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)) 0

def edgeHeightW : W.Carrier → ℝ :=
  Subtype.val.extend (edgeHeightRaw M Bscale F) 0

def markerCutoffW : MarkerIdx (M := M) (Bscale := Bscale) (F := F) → W.Carrier → ℝ
  | .inl j => circleCutoffW j
  | .inr (.inl j) => slimCutoffW j
  | .inr (.inr j) => edgeCutoffW j

def cutoffZero : BA → ℝ :=
  markerLocalitySourceCutoff edgeTransition
    (fun j : CircleIdx (M := M) (Bscale := Bscale) (F := F) => Bscale.rho j.1) circleVector
    circleMarker

def cutoffOne : BA → ℝ :=
  cfsBufferedEdgeCutoff edgeTransition Δ
    (fun j : EdgeIdx (M := M) (Bscale := Bscale) (F := F) => Bscale.rho j.1) edgeVector
    edgeMarker (scaleMarker M Bscale F P) heightVector heightMarker

def cutoffTwo : BA → ℝ :=
  cfsUniformAxisCutoff edgeTransition (10 ^ 5 * Δ)
    (fun j : SlimIdx (M := M) (Bscale := Bscale) (F := F) => Bscale.rho j.1) slimVector
    slimMarker

end BoundarySupplyCore

namespace BoundarySupplyCore

theorem circleCutoffW_val (j : CircleIdx (M := M) (Bscale := Bscale) (F := F))
    (q : W.pieceInterior ⊤) :
    circleCutoffW j q.val =
      (letI := inducedMetricSpace M.metric
       letI := M.complete
       F.circle.cutoff j.1 q) :=
  Subtype.val_injective.extend_apply _ _ q

theorem circleCoordW_val (j : CircleIdx (M := M) (Bscale := Bscale) (F := F))
    (q : W.pieceInterior ⊤) :
    circleCoordW j q.val =
      (letI := inducedMetricSpace M.metric
       letI := M.complete
       F.circle.coord j.1 q) :=
  Subtype.val_injective.extend_apply _ _ q

theorem edgeCutoffW_val (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F))
    (q : W.pieceInterior ⊤) :
    edgeCutoffW j q.val =
      (letI := inducedMetricSpace M.metric
       letI := M.complete
       F.edgeB.cutoff j.1 q) :=
  Subtype.val_injective.extend_apply _ _ q

theorem edgeCoordW_val (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F))
    (q : W.pieceInterior ⊤) :
    edgeCoordW j q.val =
      (letI := inducedMetricSpace M.metric
       letI := M.complete
       planeAxis (F.edgeB.coord j.1 q)) :=
  Subtype.val_injective.extend_apply _ _ q

theorem slimCutoffW_val (j : SlimIdx (M := M) (Bscale := Bscale) (F := F))
    (q : W.pieceInterior ⊤) :
    slimCutoffW j q.val =
      (letI := inducedMetricSpace M.metric
       letI := M.complete
       F.slim.cutoff j.1 q) :=
  Subtype.val_injective.extend_apply _ _ q

theorem slimCoordW_val (j : SlimIdx (M := M) (Bscale := Bscale) (F := F))
    (q : W.pieceInterior ⊤) :
    slimCoordW j q.val =
      (letI := inducedMetricSpace M.metric
       letI := M.complete
       planeAxis ((F.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord q)) :=
  Subtype.val_injective.extend_apply _ _ q

theorem edgeHeightW_val (q : W.pieceInterior ⊤) :
    edgeHeightW (M := M) (Bscale := Bscale) (F := F) q.val = edgeHeightRaw M Bscale F q :=
  Subtype.val_injective.extend_apply _ _ q

theorem circleCutoffW_of_notMem (j : CircleIdx (M := M) (Bscale := Bscale) (F := F))
    {p : W.Carrier} (hp : ¬ ∃ q : W.pieceInterior ⊤, q.val = p) : circleCutoffW j p = 0 := by
  unfold circleCutoffW
  rw [Function.extend_apply' _ _ _ hp]
  rfl

theorem circleCoordW_of_notMem (j : CircleIdx (M := M) (Bscale := Bscale) (F := F))
    {p : W.Carrier} (hp : ¬ ∃ q : W.pieceInterior ⊤, q.val = p) : circleCoordW j p = 0 := by
  unfold circleCoordW
  rw [Function.extend_apply' _ _ _ hp]
  rfl

theorem edgeCutoffW_of_notMem (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F))
    {p : W.Carrier} (hp : ¬ ∃ q : W.pieceInterior ⊤, q.val = p) : edgeCutoffW j p = 0 := by
  unfold edgeCutoffW
  rw [Function.extend_apply' _ _ _ hp]
  rfl

theorem edgeCoordW_of_notMem (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F))
    {p : W.Carrier} (hp : ¬ ∃ q : W.pieceInterior ⊤, q.val = p) : edgeCoordW j p = 0 := by
  unfold edgeCoordW
  rw [Function.extend_apply' _ _ _ hp]
  rfl

theorem slimCutoffW_of_notMem (j : SlimIdx (M := M) (Bscale := Bscale) (F := F))
    {p : W.Carrier} (hp : ¬ ∃ q : W.pieceInterior ⊤, q.val = p) : slimCutoffW j p = 0 := by
  unfold slimCutoffW
  rw [Function.extend_apply' _ _ _ hp]
  rfl

theorem slimCoordW_of_notMem (j : SlimIdx (M := M) (Bscale := Bscale) (F := F))
    {p : W.Carrier} (hp : ¬ ∃ q : W.pieceInterior ⊤, q.val = p) : slimCoordW j p = 0 := by
  unfold slimCoordW
  rw [Function.extend_apply' _ _ _ hp]
  rfl

theorem norm_circleVector_le (j : CircleIdx (M := M) (Bscale := Bscale) (F := F)) (z : BA) :
    ‖circleVector j z‖ ≤ ‖z‖ := by
  simp only [circleVector, blockVectorCLM_apply]
  exact (WithLp.norm_fst_le (x := z _)).trans (PiLp.norm_apply_le z _)

theorem edgeEta_eq_coord (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F))
    (q : W.pieceInterior ⊤) :
    edgeEta M Bscale F j.1 q =
      (letI := inducedMetricSpace M.metric
       letI := M.complete
       F.edgeB.coord j.1 q) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  rw [F.edgeB.coord_eq_coordOfMem_of_mem hj]
  simp only [edgeEta, hj, ↓reduceDIte]

theorem slimEta_eq_coord (j : SlimIdx (M := M) (Bscale := Bscale) (F := F))
    (q : W.pieceInterior ⊤) :
    slimEta M Bscale F j.1 q =
      (letI := inducedMetricSpace M.metric
       letI := M.complete
       (F.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord q) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  simp only [slimEta, hj, ↓reduceDIte]

theorem edgeHeightRaw_eq (z : W.pieceInterior ⊤) :
    edgeHeightRaw M Bscale F z = edgeSmoothing (M := M) (Bscale := Bscale) (F := F) z / Bscale.rho z.val :=
  rfl

theorem abs_heightFun_le (z : BA) :
    |heightFun (M := M) (Bscale := Bscale) (F := F) z| ≤ ‖z‖ :=
  DifferentialGeometry.Geometry.Collapse.abs_proj_blockVector_le
    (Sum.inl (edgeTag (M := M) (Bscale := Bscale) (F := F))) z

end BoundarySupplyCore

theorem contDiff_cuspRatio (i : Fin P.cusp.count) :
    ContDiff ℝ ∞ (cuspRatio (M := M) (Bscale := Bscale) (F := F) i) :=
  (contDiff_const.mul (blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
    (Sum.inr i)).contDiff).sub ((EuclideanSpace.proj (0 : Fin 2)).comp
      (blockVectorCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inr i))).contDiff

theorem contDiffOn_circleHeight :
    ContDiffOn ℝ ∞ (circleHeight (M := M) (Bscale := Bscale) (F := F)) {x | scaleMarker M Bscale F P x ≠ 0} :=
  (((EuclideanSpace.proj (0 : Fin 2)).comp
      (blockVectorCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
        (Sum.inl (edgeTag (M := M) (Bscale := Bscale) (F := F))))).contDiff.contDiffOn.div
    (scaleMarker M Bscale F P).contDiff.contDiffOn fun _ hx => hx)

namespace Slots

theorem stageProj_inr (st : Fin 3) (v : BA) (i : Fin P.cusp.count) :
    Φ.stageProj st v (Sum.inr i) = v (Sum.inr i) :=
  blockRestrict_disjSum_inr _ v i

theorem starProjection_stageQ (st : Fin 3) :
    (Φ.stageQ st).starProjection = Φ.stageProj st :=
  blockRestrict_eq_starProjection _

theorem boundarySubmodule_le_stageQ (st : Fin 3) :
    augmentedBoundarySubmodule ≤ Φ.stageQ st :=
  boundarySubmodule_le_range _

theorem augmentedBoundaryCoord_stageProj (st : Fin 3) (v : BA) (i : Fin P.cusp.count) :
    augmentedBoundaryCoord i (Φ.stageProj st v) = augmentedBoundaryCoord i v := by
  simp only [augmentedBoundaryCoord, Φ.stageProj_inr st v i]

theorem boundaryCoord_stageProj (st : Fin 3) (i : Fin P.cusp.count) (x : BA) :
    augmentedBoundaryCoord i (Φ.stageProj st x) = augmentedBoundaryCoord i x := by
  have hmem : (Sum.inr i : BI ⊕ Fin P.cusp.count) ∈ Φ.stageTagsAug st := by
    simp [Slots.stageTagsAug]
  have h : Φ.stageProj st x (Sum.inr i) = x (Sum.inr i) := by
    simp [Slots.stageProj, blockRestrict_apply, hmem]
  simp only [augmentedBoundaryCoord, h]

theorem orthogonal_stageQ_le_ker (st : Fin 3) (i : Fin P.cusp.count) :
    (Φ.stageQ st)ᗮ ≤ LinearMap.ker ((boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i :
      BA →L[ℝ] WithLp 2 (ℝ² × ℝ)) : BA →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := fun _ hv =>
  slot_eq_zero_of_mem_orthogonal
    (Submodule.orthogonal_le (Φ.boundarySubmodule_le_stageQ st) hv) i

theorem orthogonal_stageQ_le_ker_marker (st : Fin 3) (i : Fin P.cusp.count) :
    (Φ.stageQ st)ᗮ ≤ LinearMap.ker ((boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i :
      BA →L[ℝ] ℝ) : BA →ₗ[ℝ] ℝ) := fun w hw => by
  have h := slot_eq_zero_of_mem_orthogonal
    (Submodule.orthogonal_le (Φ.boundarySubmodule_le_stageQ st) hw) i
  change (w (Sum.inr i)).snd = 0
  rw [h]
  rfl

theorem orthogonal_stageQ_le_ker_tag {st : Fin 3} {t : BI}
    (ht : t ∈ Φ.stageTags st) :
    (Φ.stageQ st)ᗮ ≤ LinearMap.ker ((blockProjCLM
      (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²) (Sum.inl t) :
        BA →L[ℝ] WithLp 2 (ℝ² × ℝ)) : BA →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := fun v hv => by
  have h0 : Φ.stageProj st v = 0 :=
    (DFunLike.congr_fun (Φ.starProjection_stageQ st) v).symm.trans
      (((Φ.stageQ st).starProjection_apply_eq_zero_iff).mpr hv)
  have h1 : Φ.stageProj st v (Sum.inl t) = v (Sum.inl t) := by
    change blockRestrict (Φ.stageTagsAug st) v (Sum.inl t) = _
    rw [Slots.stageTagsAug, blockRestrict_disjSum_inl ht]
  rw [LinearMap.mem_ker]
  change v (Sum.inl t) = 0
  rw [← h1, h0]
  rfl

end Slots

namespace BoundaryStageSlot

variable {D : AugmentedData P M Bscale F Φ} {st : Fin 3} {Kj : ℕ} {Ξ sg cw : ℝ}

def map (σ : StageSlot D st Kj Ξ sg cw) : BA → BA :=
  match σ with
  | StageSlot.active O => fun y => O.ambient y
  | StageSlot.inactive _ _ => fun y => y

end BoundaryStageSlot

theorem adjust_contDiffAt {D : AugmentedData P M Bscale F Φ} {st : Fin 3} {Kj : ℕ}
    {Ξ sg cw : ℝ} (σ : StageSlot D st Kj Ξ sg cw) {x z : BA}
    (hx : x ∈ Φ.stageCloud st) {r : ℝ}
    (hr : D.stageRadius st sg x = r) (hz : ‖Φ.stageProj st z - x‖ < r)
    (hψ : ContDiffAt ℝ ∞ (Φ.cutoff st) z) : ContDiffAt ℝ ∞ (Φ.adjust st σ.map) z := by
  have hball : Φ.stageProj st z ∈ ball x (D.stageRadius st sg x) := by
    rw [hr, mem_ball, dist_eq_norm]; exact hz
  refine adjustmentMap_contDiffAt_of_notMem_tsupport_or_contDiffAt _ _ _ (Or.inr ⟨hψ, ?_⟩)
  rw [stageQ_starProjection]
  exact σ.map_contDiffAt hx hball

theorem adjust_contDiffAt_of_notMem (st : Fin 3) (a : BA → BA) {z : BA}
    (hz : z ∉ tsupport (Φ.cutoff st)) : ContDiffAt ℝ ∞ (Φ.adjust st a) z :=
  adjustmentMap_contDiffAt_of_notMem_tsupport_or_contDiffAt _ _ _ (Or.inl hz)

private theorem norm_adjust_sub_self_V2 {D : AugmentedData P M Bscale F Φ} {st : Fin 3} {Kj : ℕ}
    {Ξ sg cw : ℝ} (σ : StageSlot D st Kj Ξ sg cw) {a : BA}
    (ha : a ∉ tsupport (Φ.cutoff st)) : ‖Φ.adjust st σ.map a - a‖ = 0 := by
  rw [adjust_eq_of_notMem st σ.map ha, sub_self, norm_zero]

private theorem norm_adjust_sub_self_add_V2 {D : AugmentedData P M Bscale F Φ} {st : Fin 3} {Kj : ℕ}
    {Ξ sg cw : ℝ} (σ : StageSlot D st Kj Ξ sg cw) {a c : BA}
    (ha : a ∉ tsupport (Φ.cutoff st)) :
    ‖Φ.adjust st σ.map a - a + (a - c)‖ = ‖a - c‖ := by
  rw [adjust_eq_of_notMem st σ.map ha, sub_self, zero_add]

section Fibres

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

def circleLabelsAt (Kc : CompactSlimChoice (C := C) Bs)
    (y : BA) : Finset (CircleFaceLabel Kc) := by
  classical
  exact Finset.univ.filter fun f => Bs.fibre 0 y ⊆ circleFaceSet Kc f

theorem mem_circleLabelsAt {Kc : CompactSlimChoice (C := C) Bs} {y : BA}
    {f : CircleFaceLabel Kc} :
    f ∈ circleLabelsAt Kc y ↔ Bs.fibre 0 y ⊆ circleFaceSet Kc f := by
  classical
  unfold circleLabelsAt
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ f, h⟩⟩

theorem vertical_card_le_one (Kc : CompactSlimChoice (C := C) Bs) (y : BA) :
    ((circleLabelsAt (C := C) Kc y).filter fun f => f.isRight).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  rcases a with a | a <;> rcases b with b | b
  · simp at ha
  · simp at ha
  · simp at hb
  · rfl

theorem circleFibre_nonempty {Kc : CompactSlimChoice (C := C) Bs}
    (hrem : Kc.remainder ⊆ Bs.source 0) {y : BA}
    (hy : y ∈ C.stageMap 0 '' Kc.remainder) : (Bs.fibre 0 y).Nonempty := by
  obtain ⟨p, hp, rfl⟩ := hy
  exact ⟨p, hrem hp, rfl⟩

theorem circleFibre_subset_remainder {Kc : CompactSlimChoice (C := C) Bs}
    (hsat : Kc.remainder = Bs.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' Kc.remainder))
    {y : BA} (hy : y ∈ C.stageMap 0 '' Kc.remainder) : Bs.fibre 0 y ⊆ Kc.remainder := by
  intro q hq
  rw [hsat]
  refine ⟨hq.1, ?_⟩
  have hqy : C.stageMap 0 q = y := hq.2
  change C.stageMap 0 q ∈ C.stageMap 0 '' Kc.remainder
  rw [hqy]
  exact hy

theorem circleFibre_subset_M₂ {Kc : CompactSlimChoice (C := C) Bs}
    (hsat : Kc.remainder = Bs.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' Kc.remainder))
    {y : BA} (hy : y ∈ C.stageMap 0 '' Kc.remainder) : Bs.fibre 0 y ⊆ Kc.M₂ :=
  (circleFibre_subset_remainder hsat hy).trans sdiff_subset

end Fibres

namespace BoundarySupplyCore

def zeroBall (z : zeroIndex (M := M) (Bscale := Bscale) (F := F)) : Set W.Carrier :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  riemannianBallOf g z.1.val (F.zero.zero z.1 z.2).radius

theorem geometric_alternative
    (hzero : ∀ (z : zeroIndex (M := M) (Bscale := Bscale) (F := F)) (i : Fin P.cusp.count),
      Disjoint (zeroBall z)
        ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) :
    (∃ (i j : Fin P.cusp.count), i ≠ j ∧
        ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1) W.Carrier ∞,
          (∀ p, D p ∈ P.cusp.component i ↔ (p.2 : ℝ) = 0) ∧
            ∀ p, D p ∈ P.cusp.component j ↔ (p.2 : ℝ) = 1) ∨
      ((∀ i j : Fin P.cusp.count, i ≠ j →
        Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
          ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
        ∀ (z : zeroIndex (M := M) (Bscale := Bscale) (F := F)) (i : Fin P.cusp.count),
          Disjoint (zeroBall z)
            ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) := by
  rcases P.alternative with hprod | hsep''
  · exact Or.inl hprod
  · exact Or.inr ⟨fun i j hij => (hsep'' i j hij).1, hzero⟩

theorem cuspCore_disjoint_of_subset_supplyZeroBall
    {u v : Fin P.cusp.count → W.Carrier → ℝ}
    (h : P.toBoundaryCollar.BoundaryCuspCoreSpec u v (zeroBall (M := M) (Bscale := Bscale) (F := F)))
    {κ : Type*} (Z : κ → Set W.Carrier) (c : κ → W.pieceInterior ⊤)
    (hZ : ∀ k,
      letI := inducedMetricSpace M.metric
      letI := M.complete
      letI := F.instMetricN
      letI := F.instChartedN
      letI := F.instMetricC
      ∃ hk : c k ∈ F.zero.centres,
        Z k ⊆ riemannianBallOf g (c k).val (F.zero.zero (c k) hk).radius)
    (i : Fin P.cusp.count) (k : κ) :
    Disjoint (P.cuspCore i u v) (Z k) := by
  obtain ⟨hk, hsub⟩ := hZ k
  exact BoundaryCollar.cuspCore_disjoint_of_subset_zeroBall h
    (j := (⟨c k, hk⟩ : zeroIndex (M := M) (Bscale := Bscale) (F := F)))
    (by simpa [zeroBall] using hsub) i

theorem heightCoord_boundaryOriginalMap (q : W.pieceInterior ⊤) :
    heightCoord M Bscale F P (boundaryOriginalMap P M Bscale F q.val) =
      (letI := inducedMetricSpace M.metric
       letI := M.complete
       F.edgeBMarker q * F.edgeB.smoothing q) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hE := boundaryOriginalMap_edgePrime_formula P M Bscale F q
  have hrq := Bscale.rho_pos q.val
  unfold heightCoord
  simp only [blockVectorCLM_apply, hE]
  change ((Bscale.rho q.val * F.edgeBMarker q) • planeAxis (F.edgeBHeight q)) 0 = _
  rw [planeAxis_apply]
  unfold LocalChartFamilyWithEdgeFamilyOn.edgeBHeight
  simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
  field_simp

theorem heightCoord_boundaryOriginalMap_le (q : W.pieceInterior ⊤) :
    heightCoord M Bscale F P (boundaryOriginalMap P M Bscale F q.val) ≤ edgeSmoothing (M := M) (Bscale := Bscale) (F := F) q := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  rw [heightCoord_boundaryOriginalMap]
  have h1 := (F.edgeBMarker_mem_Icc q).2
  have h2 := F.edgeB.smoothing_nonneg q
  exact mul_le_of_le_one_left h2 h1

end BoundarySupplyCore

theorem abs_rho_sub_le_of_dist_lt (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hV : 0 ≤ V)
    (hβ1 : 0 < β 1) (hb : 0 < b)
    (htransport : letI := inducedMetricSpace M.metric
      ∀ j : W.pieceInterior ⊤,
      ENNReal.ofReal 10 < distanceToBoundary W g j →
      ∀ y ∈ ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j),
        ∀ z ∈ ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j),
          riemannianEDistOf g y.val z.val = edist y z)
    {j q : W.pieceInterior ⊤}
    (hj : ENNReal.ofReal 10 < distanceToBoundary W g j) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 2000000 * Δ)
    (hq : letI := inducedMetricSpace M.metric; dist q j < r * Bscale.rho j) :
    |Bscale.rho q - Bscale.rho j| ≤ Λ * (r * Bscale.rho j) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hΔ : 0 < Δ := by linarith
  have htr := htransport j hj
  have hK0 := DifferentialGeometry.Geometry.Collapse.BoundarySupplyCore.baseConstant_le_augmentedConstant hΔ hV hβ1 hb
  have hrj := Bscale.rho_pos j
  have hqK : q ∈ ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j) := by
    rw [mem_ball]
    refine hq.trans_le (mul_le_mul_of_nonneg_right ?_ hrj.le)
    linarith
  have hjK : j ∈ ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j) :=
    mem_ball_self (mul_pos (by nlinarith) hrj)
  have hdist : riemannianEDistOf g q.val j.val = edist q j := htr q hqK j hjK
  have hedist : edist q j < ENNReal.ofReal (r * Bscale.rho j) := edist_lt_ofReal.mpr hq
  have hlip := Bscale.lipschitz q.val j.val
  have h1 : ENNReal.ofReal |Bscale.rho q.val - Bscale.rho j.val| ≤
      ENNReal.ofReal (Λ * (r * Bscale.rho j)) := by
    refine hlip.trans ?_
    rw [hdist, ENNReal.ofReal_mul hΛ]
    exact mul_le_mul_right hedist.le _
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

theorem four_lt_distanceToBoundary_of_dist_lt (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (hΔ : 0 ≤ Δ)
    (htransport : letI := inducedMetricSpace M.metric
      ∀ j : W.pieceInterior ⊤,
      ENNReal.ofReal 10 < distanceToBoundary W g j →
      Subtype.val '' Metric.ball j
          (4 * (2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j) =
        riemannianBallOf g j.val
          (4 * (2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j) ∧
      ∀ y ∈ Metric.ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j),
        ∀ z ∈ Metric.ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j),
          riemannianEDistOf g y.val z.val = edist y z)
    {a q : W.pieceInterior ⊤} (ha : ENNReal.ofReal 10 < distanceToBoundary W g a.val)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ 950000 * Δ)
    (hq : letI := inducedMetricSpace M.metric; dist q a < C * Bscale.rho a) :
    ENNReal.ofReal 4 < distanceToBoundary W g q.val := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  set K₀ := 2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹ with hK₀
  have hρa := Bscale.rho_pos a
  have hK₀C : C ≤ K₀ := by
    have : 0 ≤ (β 1)⁻¹ := inv_nonneg.mpr hβ1.le
    have : 0 ≤ b⁻¹ := inv_nonneg.mpr hb.le
    nlinarith
  have hball := (htransport a ha).1
  have hR := ofReal_le_distanceToBoundary_of_image_ball (g := g) M.metric hball
  have hadd := distanceToBoundary_le_add W g a.val q.val
  have hdg : riemannianEDistOf g a.val q.val < ENNReal.ofReal (C * Bscale.rho a) := by
    refine lt_of_le_of_lt (BoundarySupply.riemannianEDistOf_le_ofReal_dist (M := M) a q) ?_
    rw [dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg hq)).mpr hq
  by_contra h4
  push Not at h4
  have hlt : distanceToBoundary W g a.val < ENNReal.ofReal (4 + C * Bscale.rho a) := by
    calc distanceToBoundary W g a.val ≤ distanceToBoundary W g q.val +
          riemannianEDistOf g a.val q.val := hadd
      _ < ENNReal.ofReal 4 + ENNReal.ofReal (C * Bscale.rho a) :=
          ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h4) h4 hdg
      _ = ENNReal.ofReal (4 + C * Bscale.rho a) := (ENNReal.ofReal_add (by norm_num)
          (by positivity)).symm
  have h1 : (10 : ℝ) < 4 + C * Bscale.rho a :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (ha.trans hlt)
  have h2 : 4 * K₀ * Bscale.rho a < 4 + C * Bscale.rho a :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (lt_of_le_of_lt hR hlt)
  have h3 : C * Bscale.rho a ≤ K₀ * Bscale.rho a := mul_le_mul_of_nonneg_right hK₀C hρa.le
  nlinarith

section ChainLemmas

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ}

theorem segment_one (a b' : BA) : ((1 : ℝ) - 1) • a + (1 : ℝ) • b' = b' := by
  simp

namespace BoundaryStageChain

def zeroBindMap (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) :
    W.pieceInterior ⊤ → BlockSpace (fun _ : BI => ℝ²) :=
  fun x => augmentedInteriorProj (C.E x.val)

theorem isClosed_M₁ (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) :
    IsClosed C.zeroDomainCuspCoreInteriorComplement :=
  isOpen_interior.isClosed_compl

theorem delta_zero_lt (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (hΔ : 1 ≤ Δ) (hT : 1600 * (1000000 * Δ) ≤ T) :
    200 * c 2 / T < 1 / 1000 := by
  have hT0 : 0 < T := by nlinarith only [hT, hΔ]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc2, -⟩ := C.numbers
  have hc20 : 0 ≤ c 2 := (BoundaryStageChain.c_pos_mono C).1.le.trans (BoundaryStageChain.c_pos_mono C).2.1 |>.trans (BoundaryStageChain.c_pos_mono C).2.2
  rw [div_lt_iff₀ hT0]
  nlinarith only [hc2, hc20, hT, hΔ]

theorem continuousAt_stageMap (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) {Bs : Bases C} {st : Fin 3} {p : W.Carrier}
    (hp : p ∈ Bs.source st) : ContinuousAt (C.stageMap st) p := by
  have hne : mvfderiv W.model (C.stageMap st) p ≠ 0 :=
    DifferentialGeometry.Analysis.ContinuousLinearMap.ne_zero_of_finrank_range _
      (gafStageDim_ne_zero st) (Bs.rank_eq st p hp)
  by_contra hc
  have hnd : ¬ MDifferentiableAt W.model
      𝓘(ℝ, BA) (C.stageMap st) p :=
    fun h => hc h.continuousAt
  apply hne
  simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hnd]

theorem continuousOn_stageMap (C : Chain D Kj Ξ Sg eg c cw bcut bder κ) {Bs : Bases C} (st : Fin 3) :
    ContinuousOn (C.stageMap st) (Bs.source st) :=
  fun _ hp => (continuousAt_stageMap C hp).continuousWithinAt

end BoundaryStageChain

namespace CompactSlimChoice

theorem M₂_subset {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Kc : CompactSlimChoice Bs)
    (hM₁ : C.zeroDomainCuspCoreInteriorComplement ⊆
      {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p}) :
    Kc.M₂ ⊆ {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} :=
  sdiff_subset.trans hM₁

end CompactSlimChoice

theorem not_isBoundaryPoint_of_mem_source {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : Bases C} (WF : BoundarySmoothWholeFiberSpec C Bs) {st : Fin 3} {p : W.Carrier}
    (hp : p ∈ Bs.source st) : ¬ W.model.IsBoundaryPoint p := by
  intro hb
  have h5 : ENNReal.ofReal 5 < distanceToBoundary W g p := WF.source_buffered st hp
  have hle : distanceToBoundary W g p ≤ riemannianEDistOf g p p :=
    iInf_le (fun q : W.model.boundary W.Carrier => riemannianEDistOf g p q) ⟨p, hb⟩
  rw [riemannianEDistOf_self] at hle
  exact ENNReal.not_lt_zero (h5.trans_le hle)

namespace BoundaryZeroDomains

theorem interior_actualZeroDomain {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}
    (Zd : BoundaryZeroDefining C) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) :
    interior (C.actualZeroDomain k) = {p | Zd.defFn k p < 0} := by
  rw [← self_sdiff_frontier, Zd.frontier_eq k, Zd.domain_eq k, Zd.face_eq k]
  ext p
  simp only [Set.mem_sdiff, mem_ofPred_eq]
  exact ⟨fun h => lt_of_le_of_ne h.1 h.2, fun h => ⟨h.le, h.ne⟩⟩

theorem M₁_saturated {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Z : BoundaryZeroDomains C Bs) (st : Fin 3) (hst : st ≠ 1) :
    C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source st =
      Bs.source st ∩ C.stageMap st ⁻¹' (C.stageMap st '' (C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source st)) := by
  ext q
  constructor
  · rintro ⟨hqM, hqX⟩
    exact ⟨hqX, q, ⟨hqM, hqX⟩, rfl⟩
  · rintro ⟨hqX, p, ⟨hpM, hpX⟩, hpq⟩
    exact ⟨Z.face_saturated st hst p hpX q hqX hpq.symm hpM, hqX⟩

end BoundaryZeroDomains

end ChainLemmas

namespace BoundarySupplyCore

theorem augmentedBoundaryCoord_boundaryOriginalMap (p : W.Carrier) (i : Fin P.cusp.count) :
    augmentedBoundaryCoord i (boundaryOriginalMap P M Bscale F p) =
      P.toBoundaryCollar.block i p :=
  augmentedBoundaryCoord_boundaryAugmentedMap (interiorMapW M Bscale F)
    P.toBoundaryCollar.block p i

def edgeRegion (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F)) : Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace M.metric
  {z | z ∈ ball j.1 (100 * Δ * Bscale.rho j.1) ∧ |edgeEta M Bscale F j.1 z| < 8 * Δ ∧
    3 / 10 * Δ < edgeHeightRaw M Bscale F z ∧ edgeHeightRaw M Bscale F z < 8 * Δ}

def markerCore8 (m : MarkerIdx (M := M) (Bscale := Bscale) (F := F)) :
    Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace M.metric
  match m with
  | .inl j => {p | dist p j.1 < 200 * Bscale.rho j.1 ∧ ‖circleEta M Bscale F j.1 p‖ ≤ 8}
  | .inr (.inl j) => {p | dist p j.1 < 1000000 * Δ * Bscale.rho j.1 ∧
      |slimEta M Bscale F j.1 p| ≤ 8 * (100000 * Δ)}
  | .inr (.inr j) => {p | dist p j.1 < 100 * Δ * Bscale.rho j.1 ∧
      |edgeEta M Bscale F j.1 p| ≤ 8 * Δ ∧ edgeHeightRaw M Bscale F p ≤ 8 * Δ}

end BoundarySupplyCore

section BasesLemmas

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

theorem edge_ball_subset_interior (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ)
    (hμ : μ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    {j : W.pieceInterior ⊤} (hj : j ∈ stageCentres M Bscale F 1) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace M.metric; dist q j < 2 * Δ * Bscale.rho j) :
    q.val ∈ interior (Bs.source 1) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hj' : j ∈ F.edgeB.centres := hj
  have hr := Bscale.rho_pos j
  have hΔΛ : 2 * Δ * Λ ≤ 1 / 4 := by nlinarith
  have heta : edgeEta M Bscale F j q = F.edgeB.coord j q := by
    unfold edgeEta
    rw [dite_eq_left hj', F.edgeB.coord_eq_coordOfMem_of_mem hj']
  have hht : edgeHeightRaw M Bscale F q = F.edgeB.smoothing q / Bscale.rho q := rfl
  refine Bs.edge_original_subset q j hj ?_ ?_ ?_
  · have : 2 * Δ * Bscale.rho j ≤ 100 * Δ * Bscale.rho j := by nlinarith
    linarith
  · rw [heta]
    exact F.edgeB.abs_coord_le hΔ hσc hj' hq
  · rw [hht]
    exact F.edgeB.smoothing_div_le hΔ hΛ F.lipschitz_scale hμ hΔΛ hj' hq

end BasesLemmas

namespace BoundarySupply

theorem circleEta_norm_lt {j : W.pieceInterior ⊤} (hj : j ∈ stageCentres M Bscale F 0)
    {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace M.metric; dist q j < 2 * Bscale.rho j) :
    ‖circleEta M Bscale F j q‖ < 2 * (1 + γ) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hj' : j ∈ F.circle.centres := hj
  have hr := Bscale.rho_pos j
  have hqd : (Bscale.rho j)⁻¹ * dist q j < 2 := by
    rw [inv_mul_lt_iff₀ hr]
    linarith
  obtain ⟨Dq, hDq⟩ : ∃ D : ℝ, D = (Bscale.rho j)⁻¹ * dist q j := ⟨_, rfl⟩
  rw [← hDq] at hqd
  have heta : circleEta M Bscale F j =
      (let c := F.circle.chart j hj'
       letI := (inducedMetricSpace M.metric).rescale (Bscale.rho j)⁻¹
         (inv_pos.mpr (Bscale.rho_pos j))
       c.coord) := by
    unfold circleEta
    rw [dite_eq_left hj']
  have ad := F.circleAdapted j hj'
  have hγ0 : 0 ≤ γ := by
    have h := ad.adapted j (by
      let _ := (inducedMetricSpace M.metric).rescale (Bscale.rho j)⁻¹
        (inv_pos.mpr (Bscale.rho_pos j))
      exact mem_ball_self (by norm_num))
    exact (norm_nonneg _).trans h.le
  have hcc := F.circle.chart_center j hj'
  have hlip := ad.lipschitz
  let c := F.circle.chart j hj'
  let _ := (inducedMetricSpace M.metric).rescale (Bscale.rho j)⁻¹ (inv_pos.mpr hr)
  have hcc' : c.center = j := hcc
  have h0 : c.coord j = 0 := by
    have h := c.coord_center
    rwa [hcc'] at h
  have hqB : q ∈ ball j 200 := by
    rw [hDq] at hqd
    exact hqd.trans (by norm_num)
  have hjB : j ∈ ball j 200 := mem_ball_self (by norm_num)
  have hl : LipschitzOnWith (Real.toNNReal (1 + γ)) c.coord (ball j 200) := hlip
  have hd := hl.dist_le_mul q hqB j hjB
  rw [h0, dist_zero_right, Real.coe_toNNReal _ (by linarith)] at hd
  have hd' : ‖c.coord q‖ ≤ (1 + γ) * Dq := by
    rw [hDq]
    exact hd
  rw [heta]
  change ‖c.coord q‖ < 2 * (1 + γ)
  have hpos : 0 < 1 + γ := by linarith
  calc ‖c.coord q‖ ≤ (1 + γ) * Dq := hd'
    _ < (1 + γ) * 2 := mul_lt_mul_of_pos_left hqd hpos
    _ = 2 * (1 + γ) := by ring

end BoundarySupply

section WithBoundsLemmas

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {Γ : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}
  {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

theorem bder_nonneg (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (p : W.Carrier) : 0 ≤ bder := by
  by_contra h
  have h : bder < 0 := lt_of_not_ge h
  have hv : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : TangentSpace W.model p) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h0
    simp at h1
  have hpos := g.pos p _ hv
  have h2 : 0 < Real.sqrt (g.inner p (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) := Real.sqrt_pos.mpr hpos
  have h3 := C.deriv_bound p (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h4 := mul_neg_of_neg_of_pos h h2
  linarith [norm_nonneg (mvfderiv W.model Φ.stageMap p
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))]

end BoundaryStageChainWithBounds

end WithBoundsLemmas

section PlaneModelLemmas

variable {D : AugmentedData P M Bscale F Φ} {Γ Sg eg : Fin 3 → ℝ}
  {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}

namespace BoundaryAugmentedPlaneModel

theorem normal (st : Fin 3) :
    ∀ x ∈ Φ.stageCloud st, ∀ q : W.pieceInterior ⊤,
      Φ.stageProj st (Φ.stageMap q.val) = x →
      ∀ v : TangentSpace W.model q.val,
        ‖(DP.toAugmentedData.stagePlane st x)ᗮ.starProjection (Φ.stageProj st
            (mvfderiv W.model Φ.stageMap q.val v))‖ ≤
          eg st * Real.sqrt (g.inner q.val v v) := by
  fin_cases st
  · exact DP.circle_spec.normal
  · exact DP.edge_spec.normal
  · exact DP.slim_spec.normal

theorem plane_le_stageQ (st : Fin 3) :
    ∀ x ∈ Φ.stageCloud st, DP.toAugmentedData.stagePlane st x ≤ Φ.stageQ st := by
  fin_cases st
  · exact fun x hx => (DP.circle_spec.dimension x hx).2
  · exact fun x hx => (DP.edge_spec.dimension x hx).2
  · exact fun x hx => (DP.slim_spec.dimension x hx).2

end BoundaryAugmentedPlaneModel

namespace BoundaryAugmentedPlaneModel

theorem contributor_zeroBlock_window {Ξs : ℝ} (hΞ : 0 < Ξs) (st : Fin 3)
    (hsgΞ : Sg st ≤ Ξs / 10000) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    {q : W.pieceInterior ⊤}
    (hx : Φ.stageProj st (Φ.stageMap q.val) ∈ Φ.stageCloud st)
    (hρq : 200 * zeroRadius M Bscale F k / T < Bscale.rho q)
    {y : BA} (hy : y ∈ Φ.stageCloud st)
    (hwin : (closedBall y (80 * Ξs⁻¹ * DP.toAugmentedData.stageRadius st (Sg st) y) ∩
      ball (Φ.stageProj st (Φ.stageMap q.val))
        (8 * Ξs⁻¹ * DP.toAugmentedData.stageRadius st (Sg st)
          (Φ.stageProj st (Φ.stageMap q.val)))).Nonempty) :
    zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k y = 0 ∧
      DP.toAugmentedData.stagePlane st y ≤ LinearMap.ker ((zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k :
        BA →L[ℝ] WithLp 2 (ℝ² × ℝ)) :
          BA →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  fin_cases st
  · exact DP.circle_spec.zero_block _ _ hΞ hsgΞ _ k q hx hρq y hy hwin
  · exact DP.edge_spec.zero_block _ _ hΞ hsgΞ _ k q hx hρq y hy hwin
  · exact DP.slim_spec.zero_block _ _ hΞ hsgΞ _ k q hx hρq y hy hwin

end BoundaryAugmentedPlaneModel

end PlaneModelLemmas

section MoreWithBounds

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {Γ : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}
  {bcut bder κ cadj : ℝ}
  (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)

namespace BoundaryStageChainWithBounds

theorem circleChart_raw {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {y : BA} (hy : y ∈ Bs.base 0) :
    ∃ (σ : EuclideanSpace ℝ (Fin 2) → BA) (φ : EuclideanSpace ℝ (Fin 2) × Circle → W.Carrier)
      (O : Set BA),
      σ 0 = y ∧ ContDiff ℝ ∞ σ ∧ IsEmbedding σ ∧ (∀ x, Injective (fderiv ℝ σ x)) ∧ IsOpen O ∧
      range σ = Bs.base 0 ∩ O ∧ IsSmoothEmbedding ((𝓡 2).prod (𝓡 1)) W.model ∞ φ ∧
      range φ = Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' range σ ∧
      ∀ x z, C.toChain.stageMap 0 (φ (x, z)) = σ x := by
  obtain ⟨σ, φ, O, h0, hs, hσ, hd, hO, hrange, hφ, hr, hf⟩ := WF.circle_chart y hy
  exact ⟨σ, φ, O, h0, hs, hσ, hd, hO, hrange, hφ, hr, hf⟩

theorem fibre_subset_verticalFace {Bs : Bases C.toChain}
    (h0 : Φ.stageTags 0 = Finset.univ)
    {Kc : CompactSlimChoice Bs} {y : BA}
    (hM : Bs.fibre 0 y ⊆ Kc.M₂) {p : W.Carrier} (hp : p ∈ Bs.fibre 0 y)
    (hpV : p ∈ Kc.verticalFace) : Bs.fibre 0 y ⊆ Kc.verticalFace := by
  intro q hq
  have hpX₂ : p ∈ Bs.source 1 := hpV.1.2
  have hy2 : C.toChain.stageMap 1 p ∈ Bs.base 1 := Bs.image_eq 1 ▸ mem_image_of_mem _ hpX₂
  have hsub := BoundarySmoothWholeFiberSpec.circleFibre_subset_rim (C := C.toChain) (Bs := Bs) h0 hy2
    (p := p) ⟨hpX₂, rfl⟩ hpV.2
  have hpy : C.toChain.stageMap 0 p = y := hp.2
  have hq' : q ∈ Bs.fibre 0 (C.toChain.stageMap 0 p) := by
    rw [hpy]
    exact hq
  obtain ⟨hq1, hqT⟩ := hsub hq'
  exact ⟨⟨hM hq, hq1.1⟩, hqT⟩

end BoundaryStageChainWithBounds

namespace BoundaryStageChain

variable {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}

theorem stageCloud_zero_of_tsupport (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (p : W.Carrier) (h : Φ.stageMap p ∈ tsupport (Φ.cutoff 0)) :
    Φ.stageProj 0 (Φ.stageMap p) ∈ Φ.stageCloud 0 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  obtain ⟨q, hq, j, hj, hd, hη⟩ := C.cutoff_bindings.1.2.2.2.1 p h
  have hj' : j ∈ F.circle.finite_centres.toFinset :=
    F.circle.finite_centres.mem_toFinset.mpr hj
  have hmem : q ∈ markerCore7 M Bscale F (Sum.inl ⟨j, hj'⟩) := ⟨hd, by linarith⟩
  exact ⟨q, hcore 0 (Set.mem_iUnion₂.mpr ⟨Sum.inl ⟨j, hj'⟩, rfl, hmem⟩),
    congrArg (fun y => Φ.stageProj 0 (Φ.stageMap y)) hq⟩

theorem stageCloud_one_of_tsupport (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (p : W.Carrier) (h : C.g₁ p ∈ tsupport (Φ.cutoff 1))
    (hg : C.g₁ p = Φ.adjust 0 (C.slot 0).map (Φ.stageMap p)) :
    Φ.stageProj 1 (Φ.stageMap p) ∈ Φ.stageCloud 1 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  rw [hg] at h
  obtain ⟨q, hq, j, hj, hd, hη, ht⟩ := C.cutoff_bindings.2.1.2.2.2.1 p h
  have hj' : j ∈ F.edgeB.finite_centres.toFinset :=
    F.edgeB.finite_centres.mem_toFinset.mpr hj
  have hmem : q ∈ markerCore7 M Bscale F (Sum.inr (Sum.inr ⟨j, hj'⟩)) := ⟨hd, hη.le, ht.le⟩
  exact ⟨q, hcore 1 (Set.mem_iUnion₂.mpr ⟨Sum.inr (Sum.inr ⟨j, hj'⟩), rfl, hmem⟩),
    congrArg (fun y => Φ.stageProj 1 (Φ.stageMap y)) hq⟩

end BoundaryStageChain

namespace BoundarySupplyCore

theorem block_eq_zero_of_le_rho
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (i : Fin P.cusp.count) {x : W.Carrier} (hx : rd ≤ Bscale.rho x) :
    P.toBoundaryCollar.block i x = 0 := by
  by_contra h
  exact absurd (rho_lt_of_mem_tsupport_block hrd hprem hcusp
    (subset_tsupport _ (Function.mem_support.mpr h))) (not_lt.mpr hx)

theorem rho_lt_two_of_meets
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) {C : ℝ} (hΛC : Λ * C ≤ 1 / 2) {a : W.Carrier} {i : Fin P.cusp.count}
    (hmeet : ∃ x ∈ tsupport (P.toBoundaryCollar.block i),
      riemannianEDistOf g a x < ENNReal.ofReal (C * Bscale.rho a)) :
    Bscale.rho a < 2 * rd := by
  obtain ⟨x, hx, hax⟩ := hmeet
  have hρx := rho_lt_of_mem_tsupport_block hrd hprem hcusp hx
  have hlip := Bscale.lipschitz a x
  have hCpos : 0 < C * Bscale.rho a := by
    by_contra hneg
    rw [ENNReal.ofReal_of_nonpos (not_lt.mp hneg)] at hax
    exact absurd hax (not_lt.mpr bot_le)
  have h1 : ENNReal.ofReal |Bscale.rho a - Bscale.rho x| ≤ ENNReal.ofReal (Λ * (C * Bscale.rho a)) := by
    refine hlip.trans ?_
    rw [ENNReal.ofReal_mul hΛ]
    gcongr
  have h2 : |Bscale.rho a - Bscale.rho x| ≤ Λ * (C * Bscale.rho a) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have h3 : Λ * (C * Bscale.rho a) ≤ Bscale.rho a / 2 := by
    have := Bscale.rho_pos a
    nlinarith
  have h4 := (abs_le.mp h2).2
  linarith

theorem circleRow_value_bound {j : W.pieceInterior ⊤}
    (hj : j ∈ stageCentres M Bscale F 0)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    {i : Fin P.cusp.count} (hi : i ∈ boundaryList P Bscale (Δ := Δ) 0 j) :
    letI := inducedMetricSpace M.metric
    ∀ y : W.pieceInterior ⊤, dist y j < 10 * Bscale.rho j →
      |(P.height i y - P.height i j) / Bscale.rho j -
        circleRow P M Bscale F (h := hcircle) j i
          (circleEta M Bscale F j y - circleEta M Bscale F j j)| < θ := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hj' : j ∈ F.forgetZeroSublevelTypes.circle.centres := hj
  have hmeet : ∃ x ∈ tsupport (P.toBoundaryCollar.block i),
      riemannianEDistOf g j.val x < ENNReal.ofReal (10 * Bscale.rho j) :=
    BoundaryCollar.mem_boundarySupportList_iff_edist.mp hi
  have hrow : circleRow P M Bscale F (h := hcircle) j i =
      (EuclideanSpace.proj (0 : Fin 1)).comp
        (Classical.choose (hcircle j hj' i hmeet)) := by
    unfold circleRow
    rw [dite_eq_left ⟨hj', hmeet⟩]
  have heta : circleEta M Bscale F j =
      (let c := F.forgetZeroSublevelTypes.circle.chart j hj'
       letI := (inducedMetricSpace M.metric).rescale (Bscale.rho j)⁻¹
         (inv_pos.mpr (Bscale.rho_pos j))
       c.coord) := by
    unfold circleEta
    rw [dite_eq_left (show j ∈ F.circle.centres from hj)]
    rfl
  intro y hy
  have hle : |(P.height i y - P.height i j) / Bscale.rho j -
      circleRow P M Bscale F (h := hcircle) j i
        (circleEta M Bscale F j y - circleEta M Bscale F j j)| ≤
      ‖EuclideanSpace.single 0 ((P.height i y - P.height i j) / Bscale.rho j) -
        (Classical.choose (hcircle j hj' i hmeet))
          (circleEta M Bscale F j y - circleEta M Bscale F j j)‖ := by
    rw [hrow]
    have h := PiLp.norm_apply_le (EuclideanSpace.single 0
      ((P.height i y - P.height i j) / Bscale.rho j) -
      (Classical.choose (hcircle j hj' i hmeet))
        (circleEta M Bscale F j y - circleEta M Bscale F j j)) (0 : Fin 1)
    rw [Real.norm_eq_abs] at h
    convert h using 2
    simp
  exact lt_of_le_of_lt hle (by simpa [heta] using (Classical.choose_spec (hcircle j hj' i hmeet)).2.1 y hy)

theorem edgeRow_value_and_deriv_bounds {j : W.pieceInterior ⊤}
    (hj : j ∈ stageCentres M Bscale F 1)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    {i : Fin P.cusp.count} (hi : i ∈ boundaryList P Bscale (Δ := Δ) 1 j) :
    letI := inducedMetricSpace M.metric
    (∀ y : W.pieceInterior ⊤, dist y j < 20 * Δ * Bscale.rho j →
      |(P.height i y - P.height i j) / Bscale.rho j -
        edgeRow P M Bscale F (h := hedge) j i (edgeEta M Bscale F j y - edgeEta M Bscale F j j)| < θ) ∧
    ∀ x : W.pieceInterior ⊤, dist x j < 20 * Δ * Bscale.rho j → ∃ θ' < θ,
      ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3)
            (fun y : W.pieceInterior ⊤ => (P.height i y - P.height i j) / Bscale.rho j)
            x u - edgeRow P M Bscale F (h := hedge) j i (mvfderiv 𝓘(ℝ, E3) (edgeEta M Bscale F j) x u)| ≤
          θ' * Real.sqrt ((scaleMetric ((Bscale.rho j)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (Bscale.rho_pos j)) 2) M.metric).inner x u u) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hj' : j ∈ F.forgetZeroSublevelTypes.edgeB.centres := hj
  have hmeet : ∃ x ∈ tsupport (P.toBoundaryCollar.block i),
      riemannianEDistOf g j.val x < ENNReal.ofReal (20 * Δ * Bscale.rho j) :=
    BoundaryCollar.mem_boundarySupportList_iff_edist.mp hi
  have hrow : edgeRow P M Bscale F (h := hedge) j i =
      Classical.choose (hedge j hj' i hmeet) • ContinuousLinearMap.id ℝ ℝ := by
    unfold edgeRow
    rw [dite_eq_left ⟨hj', hmeet⟩]
  have heta : edgeEta M Bscale F j = F.forgetZeroSublevelTypes.edgeB.coordOfMem j hj' := by
    unfold edgeEta
    rw [dite_eq_left (show j ∈ F.edgeB.centres from hj)]
    rfl
  have hspec := Classical.choose_spec (hedge j hj' i hmeet)
  rw [hrow, heta]
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · exact hspec.2.1 y hy
  · obtain ⟨θ', hθ', hu⟩ := hspec.2.2 x hx
    exact ⟨θ', hθ', hu⟩

theorem slimRow_value_and_deriv_bounds {j : W.pieceInterior ⊤}
    (hj : j ∈ stageCentres M Bscale F 2)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    {i : Fin P.cusp.count} (hi : i ∈ boundaryList P Bscale (Δ := Δ) 2 j) :
    letI := inducedMetricSpace M.metric
    (∀ y : W.pieceInterior ⊤, dist y j < 950000 * Δ * Bscale.rho j →
      |(P.height i y - P.height i j) / Bscale.rho j -
        slimRow P M Bscale F (h := hslim) j i (slimEta M Bscale F j y - slimEta M Bscale F j j)| < θ) ∧
    ∀ x : W.pieceInterior ⊤, dist x j < 950000 * Δ * Bscale.rho j → ∃ θ' < θ,
      ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3)
            (fun y : W.pieceInterior ⊤ => (P.height i y - P.height i j) / Bscale.rho j)
            x u - slimRow P M Bscale F (h := hslim) j i (mvfderiv 𝓘(ℝ, E3) (slimEta M Bscale F j) x u)| ≤
          θ' * Real.sqrt ((scaleMetric ((Bscale.rho j)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (Bscale.rho_pos j)) 2) M.metric).inner x u u) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hj' : j ∈ F.forgetZeroSublevelTypes.slim.centres := hj
  have hmeet : ∃ x ∈ tsupport (P.toBoundaryCollar.block i),
      riemannianEDistOf g j.val x < ENNReal.ofReal (950000 * Δ * Bscale.rho j) :=
    BoundaryCollar.mem_boundarySupportList_iff_edist.mp hi
  have hrow : slimRow P M Bscale F (h := hslim) j i =
      Classical.choose (hslim j hj' i hmeet) • ContinuousLinearMap.id ℝ ℝ :=
    dite_eq_left ⟨hj', hmeet⟩
  have heta : slimEta M Bscale F j = (F.forgetZeroSublevelTypes.slim.centre j hj').coord :=
    dite_eq_left (show j ∈ F.slim.centres from hj)
  have hspec := Classical.choose_spec (hslim j hj' i hmeet)
  exact hrow.symm ▸ heta.symm ▸ hspec.2

end BoundarySupplyCore

end MoreWithBounds

section FinalP01b

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ}

theorem exists_label_of_vertical_fibre {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : Bases C} (Kc : CompactSlimChoice Bs) (er : RelativeEdgeRestriction Kc)
    (hF1 : ∀ y ∈ Bs.base 1, ∀ p ∈ Bs.fibre 1 y, C.heightRatio p = 4 * Δ →
      Bs.fibre 1 y ∩ {q | C.heightRatio q = 4 * Δ} =
        Bs.fibre 0 (C.stageMap 0 p)) {p : W.Carrier} (hpBd : p ∈ frontier Kc.M₂)
    (hpX : p ∈ Bs.source 0)
    (hfib : Bs.fibre 0 (C.stageMap 0 p) ⊆ Kc.verticalFace) :
    ∃ ℓ, Bs.fibre 0 (C.stageMap 0 p) ⊆ Kc.edgeFaceSet ℓ := by
  have hpV : p ∈ Kc.verticalFace := hfib ⟨hpX, rfl⟩
  have hpX₂ : p ∈ Bs.source 1 := hpV.1.2
  obtain ⟨ℓ, hℓ⟩ := er.face_complete p ⟨hpBd, hpX₂⟩
  have hy : C.stageMap 1 p ∈ Bs.base 1 := Bs.image_eq 1 ▸ mem_image_of_mem _ hpX₂
  have hrim := hF1 _ hy p ⟨hpX₂, rfl⟩ hpV.2
  refine ⟨ℓ, fun q hq => ?_⟩
  have hqV : q ∈ Kc.verticalFace := hfib hq
  have hq1 : q ∈ Bs.fibre 1 (C.stageMap 1 p) ∩ {q | C.heightRatio q = 4 * Δ} :=
    hrim ▸ hq
  have hf2 : C.stageMap 1 q = C.stageMap 1 p := hq1.1.2
  exact er.face_label ℓ q ⟨hqV.1.1, hqV.1.2⟩ (by rw [hf2]; exact hℓ)

theorem slim_exclusion_of_mem_M₂ {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Kc : CompactSlimChoice Bs) (hΔ : 0 ≤ Δ) (hσs : 0 ≤ σs) :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    ∀ q : W.pieceInterior ⊤, q.val ∈ Kc.M₂ →
      ∀ k (hk : k ∈ F.slim.centres), dist q k < 9 * Δ * Bscale.rho k →
        10 * Δ ≤ |(F.slim.centre k hk).coord q| := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  intro q hqM k hk hqk
  by_contra hη
  push Not at hη
  have hrk := Bscale.rho_pos k
  set R : Set (W.pieceInterior ⊤) := {p | dist p k < 9 * Δ * Bscale.rho k ∧
    |(F.slim.centre k hk).coord p| < 10 * Δ} with hR
  have hcoord : Continuous (F.slim.centre k hk).coord := by
    have hc0 : 0 ≤ (1 + σs) * (Bscale.rho k)⁻¹ := by positivity
    have hL : LipschitzWith (Real.toNNReal ((1 + σs) * (Bscale.rho k)⁻¹))
        (F.slim.centre k hk).coord :=
      LipschitzWith.of_dist_le_mul fun y z => by
        rw [Real.coe_toNNReal _ hc0, Real.dist_eq]
        exact (F.slim.centre k hk).abs_coord_sub_le hσs y z
    exact hL.continuous
  have hRopen : IsOpen R :=
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
      (isOpen_lt (continuous_abs.comp hcoord) continuous_const)
  have hqR : q ∈ R := ⟨hqk, hη⟩
  have hkc : k ∈ stageCentres M Bscale F 2 := hk
  have hslab : ∀ p ∈ R, p ∈ slimSlabs M Bscale F := by
    rintro p ⟨hp1, hp2⟩
    refine ⟨k, hkc, ?_, ?_⟩
    · have : 9 * Δ * Bscale.rho k ≤ 1000000 * Δ * Bscale.rho k := by nlinarith
      linarith
    · have he : slimEta M Bscale F k p = (F.slim.centre k hk).coord p := by
        unfold slimEta
        rw [dite_eq_left hk]
      rw [he]
      linarith
  have hX₃ : ∀ p ∈ R, p.val ∈ Bs.source 2 := by
    intro p hp
    obtain ⟨j, hj, hpj, hpη⟩ := hslab p hp
    exact Bs.slim_original_subset p j hj hpj hpη
  have hK₃ : ∀ p ∈ R, C.stageMap 2 p.val ∈ Kc.K₃ := by
    intro p hp
    have h := Kc.slabs_subset ⟨p.val, ⟨p, hslab p hp, rfl⟩, rfl⟩
    obtain ⟨hbase, O, hO, hxO, hOK⟩ := mem_relInterior_iff.mp h
    exact hOK ⟨hxO, hbase⟩
  have hRS : ∀ p ∈ R, p.val ∈ C.zeroDomainCuspCoreInteriorComplement → p.val ∈ Kc.piece := by
    intro p hp hpM
    exact ⟨hX₃ p hp, hK₃ p hp, ⟨p.val, ⟨hpM, hX₃ p hp⟩, rfl⟩⟩
  have hRW : IsOpen (Subtype.val '' R : Set W.Carrier) :=
    (W.pieceInterior ⊤).isOpen.isOpenMap_subtype_val R hRopen
  have hqM₁ : q.val ∈ C.zeroDomainCuspCoreInteriorComplement := hqM.1
  have hrel : q.val ∈ relInterior C.zeroDomainCuspCoreInteriorComplement Kc.piece := by
    refine ⟨⟨q.val, hqM₁⟩, ?_, rfl⟩
    refine mem_interior.mpr ⟨Subtype.val ⁻¹' (Subtype.val '' R), ?_,
      hRW.preimage continuous_subtype_val, ⟨q, hqR, rfl⟩⟩
    rintro ⟨y, hyM⟩ ⟨p, hp, hpy⟩
    have hpy' : p.val = y := hpy
    change y ∈ Kc.piece
    subst hpy'
    exact hRS p hp hyM
  exact hqM.2 hrel

theorem edgePiece_inter_remainder_subset {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Kc : CompactSlimChoice Bs) :
    Kc.edgePiece ∩ Kc.remainder ⊆ Kc.verticalFace := by
  rintro p ⟨hpP, hpM, hpR⟩
  refine ⟨hpP, ?_⟩
  by_contra hT
  have hp1 : p ∈ Bs.source 1 := hpP.2
  have hp1' := hp1
  rw [Bs.parent.edgeParent_cut] at hp1'
  have hle : C.heightRatio p ≤ 4 * Δ := hp1'.2
  have hne : C.heightRatio p ≠ 4 * Δ := hT
  have hlt : C.heightRatio p < 4 * Δ := lt_of_le_of_ne hle hne
  have hUo : IsOpen (Bs.edgeParent ∩ {q | C.heightRatio q < 4 * Δ}) :=
    Bs.parent.isOpen_edgeParent.inter (isOpen_lt Bs.heightRatio_continuous continuous_const)
  have hUsub : Bs.edgeParent ∩ {q | C.heightRatio q < 4 * Δ} ⊆ Bs.source 1 := by
    rw [Bs.parent.edgeParent_cut]
    exact fun q hq => ⟨hq.1, (le_of_lt hq.2 : C.heightRatio q ≤ 4 * Δ)⟩
  refine hpR ⟨⟨p, hpM⟩, ?_, rfl⟩
  rw [mem_interior]
  refine ⟨Subtype.val ⁻¹' (Bs.edgeParent ∩ {q | C.heightRatio q < 4 * Δ}), ?_,
    hUo.preimage continuous_subtype_val, ⟨hp1'.1, hlt⟩⟩
  intro z hz
  exact ⟨z.2, hUsub hz⟩

theorem corner_unique {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
    (Kc : CompactSlimChoice Bs) (er : RelativeEdgeRestriction Kc) {p : W.Carrier}
    (hp : p ∈ Kc.verticalFace ∩ Kc.horizontalFace) :
    ∃! ℓ, er.faceFun ℓ (C.stageMap 1 p) = 0 := by
  obtain ⟨hpV, hpH⟩ := hp
  obtain ⟨ℓ, hℓ⟩ := er.face_complete p hpH
  refine ⟨ℓ, hℓ, fun ℓ' hℓ' => ?_⟩
  by_contra hne
  obtain ⟨O, -, hyO, hpos⟩ := er.local_single (C.stageMap 1 p) ⟨p, hpV.1, rfl⟩ ℓ hℓ
  have hyB : C.stageMap 1 p ∈ Bs.base 1 := by
    rw [← Bs.image_eq 1]
    exact ⟨p, hpV.1.2, rfl⟩
  have h := hpos ℓ' hne (C.stageMap 1 p) ⟨hyO, hyB⟩
  rw [hℓ'] at h
  exact lt_irrefl _ h

theorem exists_isOpen_inter_image_eq_singleton {C : Chain D Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : Bases C} (WF : BoundarySmoothWholeFiberSpec C Bs) {Fd : W.Carrier → ℝ}
    (hFd : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ Fd) {cc : ℝ} {p : W.Carrier} (hpX : p ∈ Bs.source 2)
    (hfib : ∀ q ∈ Bs.source 2, C.stageMap 2 q = C.stageMap 2 p → Fd q = cc)
    (hsat : ∀ q ∈ Bs.source 2, ∀ q' ∈ Bs.source 2,
      C.stageMap 2 q = C.stageMap 2 q' → Fd q = cc → Fd q' = cc)
    (hreg : mfderiv W.model 𝓘(ℝ, ℝ) Fd p ≠ 0) :
    ∃ O : Set BA, IsOpen O ∧
      O ∩ C.stageMap 2 '' ({q | Fd q = cc} ∩ Bs.source 2) = {C.stageMap 2 p} := by
  have hw : C.stageMap 2 p ∈ Bs.base 2 := Bs.image_eq 2 ▸ mem_image_of_mem _ hpX
  have hB : C.stageMap 2 '' Bs.source 2 ⊆ Bs.base 2 := (Bs.image_eq 2).subset
  rcases WF.slim_chart _ hw with h | h
  · exact DifferentialGeometry.Topology.SmoothProductChartAt.exists_isOpen_inter_image_eq_singleton h hB
      (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]) hFd hfib hsat hpX rfl hreg
  · exact DifferentialGeometry.Topology.SmoothProductChartAt.exists_isOpen_inter_image_eq_singleton h hB
      (by rw [finrank_euclideanSpace_fin, Module.finrank_prod, finrank_euclideanSpace_fin]) hFd hfib
      hsat hpX rfl hreg

end FinalP01b

section Structures

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ}

structure BoundaryZeroCuspExitOfBufferedDecomposition
    (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (dec : BoundaryDecompositionSourceBufferedFive C) where
  Et : BoundaryTori W P.cusp.count
  labels : ∀ i, range (Et.torusMap i) = P.cusp.component i
  zero : ZeroDomains W
  zero_link : ∃ σ : Fin zero.count ≃ ZeroIdx (M := M) (Bscale := Bscale) (F := F), ∀ k,
    range (zero.piece k).map = C.actualZeroDomain (σ k) ∧
      zero.ratio k = dec.zero.defFn (σ k)
  cusp : CuspCores W Et
  cusp_link : ∀ i, range (cusp.piece i).map = C.cuspCore i ∧
    (range fun t => (cusp.piece i).map (cusp.product i (t, iccEnd true))) = C.cuspFront i ∧
    ∀ x ∈ cusp.near i,
      cusp.cuspFn i x = chainBoundaryU C.E i x - 40 * chainBoundaryV C.E i x

structure BoundaryRowsLinkSourceBufferedFive
    (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (dec : BoundaryDecompositionSourceBufferedFive C) (Et : BoundaryTori W P.cusp.count)
    (Rw : Rows W Et) : Prop where
  zero : ∃ σ : Fin Rw.zero.count ≃ ZeroIdx (M := M) (Bscale := Bscale) (F := F), ∀ k,
    range (Rw.zero.piece k).map = C.actualZeroDomain (σ k) ∧
      Rw.zero.ratio k = dec.zero.defFn (σ k)
  cusp : ∀ i, range (Rw.cusp.piece i).map = C.cuspCore i ∧
    (range fun t => (Rw.cusp.piece i).map (Rw.cusp.product i (t, iccEnd true))) = C.cuspFront i
        ∧
    ∀ x ∈ Rw.cusp.near i,
      Rw.cusp.cuspFn i x = chainBoundaryU C.E i x - 40 * chainBoundaryV C.E i x
  slim : Rw.slim.union = dec.slim.piece ∧
    ∃ σ : Fin Rw.slim.count ≃ Component (dec.slim.K₃ ∩ dec.bases.slimBaseDomain),
      ∀ j, range (Rw.slim.piece j).map = dec.bases.source 2 ∩ C.stageMap 2 ⁻¹' (σ j).1
  edge : ∃ ι : Rw.edge.Base → BA,
    IsEmbedding ι ∧ range ι ⊆ dec.bases.base 1 ∧
    ι '' Rw.edge.cbase = C.stageMap 1 '' dec.slim.edgePiece ∧
    (∀ x : Rw.edge.source, x.1 ∈ dec.bases.edgeParent ∧ ι (Rw.edge.proj x) = C.stageMap 1 x.1 ∧
      Rw.edge.height x = C.heightRatio x.1) ∧
    Rw.edge.level = 4 * Δ ∧ (∀ c', Rw.edge.disk c' = dec.bases.fibre 1 (ι c')) ∧
    Rw.edge.edgePiece = dec.slim.edgePiece
  circle : ∃ ι : Rw.circle.Base → BA,
    IsEmbedding ι ∧ range ι ⊆ dec.bases.base 0 ∧
    ι '' Rw.circle.cbase = C.stageMap 0 '' dec.slim.remainder ∧
    (∀ x : Rw.circle.domain, x.1 ∈ dec.bases.source 0 ∧ ι (Rw.circle.proj x) = C.stageMap 0 x.1) ∧
    (∀ c', Rw.circle.fibre c' = dec.bases.fibre 0 (ι c')) ∧
    Rw.circle.region = dec.slim.remainder
  regions : zeroCuspComplement Rw.zero Rw.cusp = C.zeroDomainCuspCoreInteriorComplement ∧
    slimExcisedRegion Rw.slim = dec.slim.M₂ ∧
    edgeExcisedRegion Rw.slim Rw.edge = dec.slim.remainder

end Structures

section RemainingP01b

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

theorem exists_zeroDomains (Z : BoundaryZeroDomains C Bs)
    (Q : ∀ k : ZeroIdx (M := M) (Bscale := Bscale) (F := F),
      SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ | zeroRadial M Bscale F k q ≤ 2 / 5}) :
    ∃ (zero : ZeroDomains W) (σ : Fin zero.count ≃ ZeroIdx (M := M) (Bscale := Bscale) (F := F)),
      ∀ j, range (zero.piece j).map = C.actualZeroDomain (σ j) ∧
        zero.ratio j = Z.defFn (σ j) ∧
        pieceBoundary (zero.piece j) = C.actualZeroFace (σ j) ∧
        ((zero.model j).isRight = true ↔ (Q (σ j)).IsClosed) := by
  classical
  choose Ψ hΨ using Z.transport
  choose O hO hfO _ using Z.ratio_near
  have hι := contMDiff_pieceInteriorVal W
  have hιb := bijective_mfderiv_pieceInteriorVal W
  have hιo := (W.pieceInterior ⊤).isOpenEmbedding'
  have hιi : Injective (Subtype.val : W.pieceInterior ⊤ → W.Carrier) := Subtype.val_injective
  let σ : Fin (Fintype.card (ZeroIdx (M := M) (Bscale := Bscale) (F := F))) ≃
      ZeroIdx (M := M) (Bscale := Bscale) (F := F) := (Fintype.equivFin _).symm
  have hrange : ∀ k, range ((Q k).pieceVia Subtype.val hι hιb hιi (Ψ k)).map =
      C.actualZeroDomain k := fun k =>
    ((Q k).range_pieceVia Subtype.val hι hιb hιi (Ψ k)).trans (hΨ k).1
  have hbdry : ∀ k, pieceBoundary ((Q k).pieceVia Subtype.val hι hιb hιi (Ψ k)) =
      C.actualZeroFace k := fun k => by
    rw [(Q k).pieceBoundary_pieceVia Subtype.val hι hιb hιi (Ψ k) hιo, (hΨ k).1,
      Z.frontier_eq k]
  have hint : ∀ k, C.actualZeroFace k ⊆ W.interior := fun k y hy => by
    have hyZ : y ∈ C.actualZeroDomain k := by
      rw [Z.domain_eq k]
      rw [Z.face_eq k] at hy
      exact le_of_eq hy
    rw [← (hΨ k).1] at hyZ
    obtain ⟨x, ⟨q, -, rfl⟩, rfl⟩ := hyZ
    exact diffeo_val_mem_interior (Ψ k) q
  refine ⟨{
    count := Fintype.card (ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    piece := fun j => (Q (σ j)).pieceVia Subtype.val hι hιb hιi (Ψ (σ j))
    disjoint := fun j j' hjj' => by
      beta_reduce
      rw [hrange, hrange]
      exact Z.pairwise_disjoint (σ.injective.ne hjj')
    ratio := fun j => Z.defFn (σ j)
    near := fun j => ⟨O (σ j), hO (σ j)⟩ ⊓ W.interior
    near_interior := fun j x hx => hx.2
    ratio_smooth := fun j => Z.defFn_smooth (σ j)
    ratio_regular := fun j => Z.defFn_regular (σ j)
    zero_subset_near := fun j y hy => by
      have hf : y ∈ C.actualZeroFace (σ j) := by
        rw [Z.face_eq]
        exact hy
      exact ⟨hfO (σ j) hf, hint (σ j) hf⟩
    boundary_eq := fun j => (hbdry (σ j)).trans (Z.face_eq (σ j))
    range_eq := fun j => (hrange (σ j)).trans (Z.domain_eq (σ j))
    model := fun j => (Q (σ j)).modelVia Subtype.val hι hιb hιi (Ψ (σ j)) }, σ,
    fun j => ⟨hrange (σ j), rfl, hbdry (σ j), ?_⟩⟩
  exact SelectedSmoothCore.modelVia_isRight_iff_isClosed Subtype.val hι hιb hιi (Ψ (σ j))

end RemainingP01b

theorem abs_rho_sub_le_mul_dist (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (j : CircleIdx (M := M) (Bscale := Bscale) (F := F))
    (htransport : letI := inducedMetricSpace M.metric
      ∀ j : W.pieceInterior ⊤,
      ENNReal.ofReal 10 < distanceToBoundary W g j →
      ∀ y ∈ ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j),
        ∀ z ∈ ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j),
          riemannianEDistOf g y.val z.val = edist y z)
    (p q : W.pieceInterior ⊤)
    (hp : letI := inducedMetricSpace M.metric; dist p j.1 < 200 * Bscale.rho j.1)
    (hq : letI := inducedMetricSpace M.metric; dist q j.1 < 200 * Bscale.rho j.1) :
    |Bscale.rho p.val - Bscale.rho q.val| ≤
      Λ * (letI := inducedMetricSpace M.metric; dist p q) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
    (F.circle.centres_subset hj).1
  have htr := htransport j.1 hj1
  have hrj := Bscale.rho_pos j.1
  have hC : (200 : ℝ) ≤ 2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹ := by
    have hβinv : 0 ≤ (β 1)⁻¹ := inv_nonneg.mpr hβ1.le
    have hbinv : 0 ≤ b⁻¹ := inv_nonneg.mpr hb.le
    linarith only [hΔ, hV, hβinv, hbinv]
  have hrad := mul_le_mul_of_nonneg_right hC hrj.le
  have hpK : p ∈ ball j.1 ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j.1) :=
    _root_.Metric.ball_subset_ball hrad (mem_ball.mpr hp)
  have hqK : q ∈ ball j.1 ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j.1) :=
    _root_.Metric.ball_subset_ball hrad (mem_ball.mpr hq)
  have hdist : riemannianEDistOf g p.val q.val = edist p q := htr p hpK q hqK
  have hlip := Bscale.lipschitz p.val q.val
  have h1 : ENNReal.ofReal |Bscale.rho p.val - Bscale.rho q.val| ≤ ENNReal.ofReal (Λ * dist p q) := by
    refine hlip.trans ?_
    rw [hdist, ENNReal.ofReal_mul hΛ, edist_dist]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hΛ dist_nonneg)).mp h1

namespace BoundaryStageChain

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ}

theorem stagePre_zero (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (p : W.Carrier) (h : Φ.stageMap p ∈ tsupport (Φ.cutoff 0)) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧
      Φ.stageProj 0 (Φ.stageMap p) ∈ Φ.stageCloud 0 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  obtain ⟨q, hq, -⟩ := C.cutoff_bindings.1.2.2.2.1 p h
  exact ⟨q, hq, stageCloud_zero_of_tsupport C hcore p h⟩

theorem stagePre_one (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (p : W.Carrier) (h : C.g₁ p ∈ tsupport (Φ.cutoff 1))
    (hg : C.g₁ p = Φ.adjust 0 (C.slot 0).map (Φ.stageMap p)) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧
      Φ.stageProj 1 (Φ.stageMap p) ∈ Φ.stageCloud 1 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  have h' := h
  rw [hg] at h
  obtain ⟨q, hq, -⟩ := C.cutoff_bindings.2.1.2.2.2.1 p h
  exact ⟨q, hq, stageCloud_one_of_tsupport C hcore p h' hg⟩

end BoundaryStageChain


namespace BoundarySupplyCore

theorem contMDiff_interiorMapW (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (he : e ≤ 1 / 10) (htr : boundaryTransportBall M Bscale β Δ V b)
    (hzt : boundaryTransportZeroBallMetrics M F) :
    ContMDiff W.model 𝓘(ℝ, BlockSpace (fun _ : BI => ℝ²)) ∞ (interiorMapW M Bscale F) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  have hK0 := DifferentialGeometry.Geometry.Collapse.BoundarySupplyCore.baseConstant_le_augmentedConstant hΔ hV hβ1 hb
  have hplane : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ²) ∞ planeAxis := planeAxis.contMDiff
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : BI => WithLp 2 (ℝ² × ℝ)).symm :
    (∀ _ : BI, WithLp 2 (ℝ² × ℝ)) →L[ℝ]
      BlockSpace (fun _ : BI => ℝ²)).contMDiff.comp
    (contMDiff_pi_space.2 fun t => ?_)
  rcases t with j | j | j | i | bb
  · simp only [intSlotW]
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
      (F.circle.centres_subset hj).1
    have htr' := htr j.1 hj1
    have hrj := Bscale.rho_pos j.1
    have hKr := mul_le_mul_of_nonneg_right hK0 hrj.le
    have hpos := mul_pos hΔ hrj
    have hsupp := F.circle.tsupport_subset_ball j.1 hj
    refine contMDiff_extend_zero_of_tsupport_subset_transportBall g M.metric
      (r := 200 * Bscale.rho j.1) (by positivity)
      (by linarith only [hKr, hrj, hpos]) (by linarith only [hKr, hrj, hpos]) htr'.1 htr'.2
      ((DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => Bscale.rho j.1) (F.circle.cutoff j.1)
        (F.circle.coord j.1)).trans hsupp) ?_
    exact DifferentialGeometry.Analysis.contMDiff_block_slot isOpen_ball
      (F.circle.contMDiffOn_coord hj) (F.circle.contMDiff_cutoff j.1 hj) contMDiff_const hsupp
  · simp only [intSlotW]
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
      (F.slim.centres_subset hj).1
    have htr' := htr j.1 hj1
    have hrj := Bscale.rho_pos j.1
    have hKr := mul_le_mul_of_nonneg_right hK0 hrj.le
    have hpos := mul_pos hΔ hrj
    have hS : tsupport (F.slim.cutoff j.1) ⊆ Metric.ball j.1 (10 ^ 6 * Δ * Bscale.rho j.1) :=
      (F.slim.tsupport_cutoff_subset j.1).trans
        (closedBall_subset_ball (by linarith only [hpos]))
    refine contMDiff_extend_zero_of_tsupport_subset_transportBall g M.metric
      (r := 10 ^ 6 * Δ * Bscale.rho j.1) (by positivity)
      (by linarith only [hKr, hrj, hpos]) (by linarith only [hKr, hrj, hpos]) htr'.1 htr'.2
      ((DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => Bscale.rho j.1) (F.slim.cutoff j.1)
        (fun x => planeAxis ((F.slim.centre j.1 hj).coord x))).trans hS) ?_
    exact DifferentialGeometry.Analysis.contMDiff_block_slot isOpen_ball
      (hplane.comp_contMDiffOn (F.slim.centre j.1 hj).contMDiffOn_coord)
      (F.slim.contMDiff_cutoff j.1) contMDiff_const hS
  · simp only [intSlotW]
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hj2 : ENNReal.ofReal 20 < distanceToBoundary W g j.1 :=
      F.edgeB.centres_subset hj
    have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
      lt_trans (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by norm_num, by norm_num⟩) hj2
    have htr' := htr j.1 hj1
    have hrj := Bscale.rho_pos j.1
    have hKr := mul_le_mul_of_nonneg_right hK0 hrj.le
    have hpos := mul_pos hΔ hrj
    have hS := (F.tsupport_edgeB_cutoff_subset hΛ hΔ hμ hτ hΔΛ hj).2.2
    refine contMDiff_extend_zero_of_tsupport_subset_transportBall g M.metric
      (r := 100 * Δ * Bscale.rho j.1) (by positivity)
      (by linarith only [hKr, hrj, hpos]) (by linarith only [hKr, hrj, hpos]) htr'.1 htr'.2
      ((DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => Bscale.rho j.1) (F.edgeB.cutoff j.1)
        (fun x => planeAxis (F.edgeB.coord j.1 x))).trans hS) ?_
    exact DifferentialGeometry.Analysis.contMDiff_block_slot isOpen_ball
      (hplane.comp_contMDiffOn (F.edgeB.contMDiffOn_coord hj))
      (F.contMDiff_edgeB_cutoff hΛ hΔ hμ hτ hΔΛ j.1) contMDiff_const hS
  · simp only [intSlotW]
    have hi := (Set.Finite.mem_toFinset _).mp i.2
    have hI := hzt i.1 hi
    have hcen := F.zero.zero_center i.1 hi
    have hr := (F.zero.zero i.1 hi).radius_pos
    have hO := Classical.choose_spec (F.zero.zero i.1 hi).radial_spec.2.1
    have hspec := (F.zero.zero i.1 hi).radial_spec.2.2.2.2.2.2.2.2.2.2.2
    have hts := hspec.choose_spec.2.2.2.2.2.1
    have hball : tsupport (fun x => Calculus.annularCutoff Calculus.cutoffProfile
        ((F.zero.zero i.1 hi).radial x)) ⊆
        Metric.ball i.1 (F.zero.zero i.1 hi).radius := by
      intro x hx
      have h := (hts hx).2
      have h' : ((F.zero.zero i.1 hi).radius)⁻¹ *
          dist x (F.zero.zero i.1 hi).center < 9 / 10 + e := h
      rw [hcen, inv_mul_lt_iff₀ hr] at h'
      rw [Metric.mem_ball]
      have her := mul_le_mul_of_nonneg_right he hr.le
      linarith only [h', her]
    have hdom : tsupport (fun x => Calculus.annularCutoff Calculus.cutoffProfile
        ((F.zero.zero i.1 hi).radial x)) ⊆
        Classical.choose (F.zero.zero i.1 hi).radial_spec.2.1 := by
      refine hts.trans (fun x hx => hO.2.1 ⟨?_, ?_⟩)
      · linarith only [hx.1, he]
      · linarith only [hx.2, he]
    refine contMDiff_extend_zero_of_tsupport_subset_transportBall g M.metric
      (r := (F.zero.zero i.1 hi).radius) hr
      (by linarith only [hr]) (by linarith only [hr]) hI.1 hI.2
      ((DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => (F.zero.zero i.1 hi).radius)
        (fun x => Calculus.annularCutoff Calculus.cutoffProfile
          ((F.zero.zero i.1 hi).radial x))
        (fun x => planeAxis ((F.zero.zero i.1 hi).radial x))).trans hball) ?_
    exact DifferentialGeometry.Analysis.contMDiff_block_slot hO.1 (hplane.comp_contMDiffOn hO.2.2)
      hspec.choose_spec.2.2.1 contMDiff_const hdom
  · cases bb
    · simp only [intSlotW]
      exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ² ℝ).symm :
        (ℝ² × ℝ) →L[ℝ] WithLp 2 (ℝ² × ℝ)).contMDiff.comp
          (contMDiff_const.prodMk_space Bscale.smooth)
    · simp only [intSlotW]
      refine contMDiff_extend_zero_of_tsupport_subset_distanceToBoundary g (c := 10)
        (by norm_num) ?_ ?_
      · intro x hx
        have h : ENNReal.ofReal 10 < distanceToBoundary W g x :=
          F.tsupport_edgeBMarker_subset_region hΛ hΔ hμ hτ hΔΛ
            ((DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun y : W.pieceInterior ⊤ => Bscale.rho y)
              F.edgeBMarker
              (fun y => planeAxis (F.edgeBHeight y))) hx)
        exact h.le
      · have hH : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F.edgeBHeight F.edgeBDomain := by
          intro x hx
          obtain ⟨k, hk, hxk, hck, hk1, hk2⟩ := hx
          exact (F.edgeB.contMDiffAt_height_of_collar hk hxk hck.le hk1.le
            hk2.le).contMDiffWithinAt
        exact DifferentialGeometry.Analysis.contMDiff_block_slot F.isOpen_edgeBDomain
          (hplane.comp_contMDiffOn hH)
          (F.contMDiff_edgeBMarker hΛ hΔ hμ hτ hΔΛ) F.contMDiff_scale
          (F.tsupport_edgeBMarker_subset_domain hΛ hΔ hμ hτ hΔΛ)

theorem interiorMapOn_eq_cgpGlobalMap :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    letI := F.instMetricN
    letI := F.instChartedN
    letI := F.instMetricC
    interiorMapOn M Bscale F = globalBlockMap F.toLocalChartFamilyWithEdgeFamilyOn F.zero := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  have hcoord : intCoord M Bscale F =
      blockCoord F.toLocalChartFamilyWithEdgeFamilyOn F.zero := by
    funext t
    rcases t with j | j | j | i | bb
    · have hj := (Set.Finite.mem_toFinset _).mp j.2
      change F.circle.coord j.1 = _
      unfold CircleFamilyOn.coord
      rw [dite_eq_left hj]
      rfl
    · rfl
    · rfl
    · rfl
    · cases bb <;> rfl
  have hrad : intRadius M Bscale F =
      blockRadius F.toLocalChartFamilyWithEdgeFamilyOn F.zero := by
    funext t
    rcases t with j | j | j | i | bb
    · rfl
    · rfl
    · rfl
    · rfl
    · cases bb <;> rfl
  have hcut : intCutoff M Bscale F =
      blockCutoff F.toLocalChartFamilyWithEdgeFamilyOn F.zero := by
    funext t
    rcases t with j | j | j | i | bb
    · rfl
    · rfl
    · rfl
    · rfl
    · cases bb <;> rfl
  funext x
  change blockMap (intRadius M Bscale F) (intCutoff M Bscale F) (intCoord M Bscale F) x =
    blockMap (blockRadius F.toLocalChartFamilyWithEdgeFamilyOn F.zero)
      (blockCutoff F.toLocalChartFamilyWithEdgeFamilyOn F.zero)
      (blockCoord F.toLocalChartFamilyWithEdgeFamilyOn F.zero) x
  rw [hrad, hcut, hcoord]

end BoundarySupplyCore

namespace BoundaryStageReferences

variable {st : Fin 3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {eta : W.pieceInterior ⊤ → W.pieceInterior ⊤ → E}
  {row : W.pieceInterior ⊤ → Fin P.cusp.count → E →L[ℝ] ℝ}
  (R : References P M Bscale F Φ st E eta row)

theorem plane_le_ker_boundaryBlock_of_notMem_slot
    (hslot : ∀ a v (i : Fin P.cusp.count), R.planes.prune a v (Sum.inr i) = v (Sum.inr i))
    {y : BA} (hy : y ∈ Φ.stageCloud st)
    {i : Fin P.cusp.count} (hi : i ∉ boundaryList P Bscale (Δ := Δ) st (R.planes.ref ⟨y, hy⟩)) :
    R.planes.plane y ≤ LinearMap.ker ((boundaryBlockCLM (M := M) (Bscale := Bscale) (F := F) i :
      BA →L[ℝ] WithLp 2 (ℝ² × ℝ)) : BA →ₗ[ℝ] WithLp 2 (ℝ² × ℝ)) := by
  have ha := R.ref_mem ⟨y, hy⟩
  have hpl : R.planes.plane y = stagePlane R.planes.model R.planes.prune R.planes.coord
      (R.planes.ref ⟨y, hy⟩) (R.planes.pre ⟨y, hy⟩) :=
    R.planes.plane_of_mem hy
  have hzero : ∀ u, (⇑(R.planes.prune (R.planes.ref ⟨y, hy⟩)) ∘
      R.planes.model (R.planes.ref ⟨y, hy⟩)) u (Sum.inr i) = 0 := fun u => by
    simp only [Function.comp_apply]
    rw [hslot]
    exact R.model_unlisted _ ha i hi u
  rw [hpl]
  by_cases hd : DifferentiableAt ℝ (⇑(R.planes.prune (R.planes.ref ⟨y, hy⟩)) ∘
      R.planes.model (R.planes.ref ⟨y, hy⟩))
      (R.planes.coord (R.planes.ref ⟨y, hy⟩) (R.planes.pre ⟨y, hy⟩))
  · exact stagePlane_le_ker_proj (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
      R.planes.model R.planes.prune R.planes.coord _ _ (Sum.inr i) hd
      (Filter.Eventually.of_forall hzero)
  · have h0 := fderiv_zero_of_not_differentiableAt hd
    intro v hv
    obtain ⟨u, hu⟩ := hv
    subst hu
    simp only [ContinuousLinearMap.coe_coe, h0, zero_apply,
      Submodule.zero_mem]

theorem plane_le_ker_marker_of_listed_slot
    (hslot : ∀ a v (i : Fin P.cusp.count), R.planes.prune a v (Sum.inr i) = v (Sum.inr i))
    {i : Fin P.cusp.count} {y : BA} (hy : y ∈ Φ.stageCloud st)
    (hi : i ∈ boundaryList P Bscale (Δ := Δ) st (R.planes.ref ⟨y, hy⟩))
    (hh : 30 < boundaryModelHeight (P.height i (R.planes.ref ⟨y, hy⟩))
        (Bscale.rho (R.planes.ref ⟨y, hy⟩)) (row (R.planes.ref ⟨y, hy⟩) i)
        (eta (R.planes.ref ⟨y, hy⟩) (R.planes.ref ⟨y, hy⟩))
        (eta (R.planes.ref ⟨y, hy⟩) (R.planes.pre ⟨y, hy⟩)) ∧
      boundaryModelHeight (P.height i (R.planes.ref ⟨y, hy⟩))
        (Bscale.rho (R.planes.ref ⟨y, hy⟩)) (row (R.planes.ref ⟨y, hy⟩) i)
        (eta (R.planes.ref ⟨y, hy⟩) (R.planes.ref ⟨y, hy⟩))
        (eta (R.planes.ref ⟨y, hy⟩) (R.planes.pre ⟨y, hy⟩)) < 80) :
    R.planes.plane y ≤ LinearMap.ker ((boundaryMarkerCLM (M := M) (Bscale := Bscale) (F := F) i :
      BA →L[ℝ] ℝ) : BA →ₗ[ℝ] ℝ) := by
  have ha := R.ref_mem ⟨y, hy⟩
  have hpl : R.planes.plane y = stagePlane R.planes.model R.planes.prune R.planes.coord
      (R.planes.ref ⟨y, hy⟩) (R.planes.pre ⟨y, hy⟩) := R.planes.plane_of_mem hy
  have hcoord := R.coord_eq _ ha
  have hcont : ContinuousAt (boundaryModelHeight (P.height i (R.planes.ref ⟨y, hy⟩))
      (Bscale.rho (R.planes.ref ⟨y, hy⟩)) (row (R.planes.ref ⟨y, hy⟩) i)
      (eta (R.planes.ref ⟨y, hy⟩) (R.planes.ref ⟨y, hy⟩)))
      (eta (R.planes.ref ⟨y, hy⟩) (R.planes.pre ⟨y, hy⟩)) :=
    (hasFDerivAt_boundaryModelHeight _ _ _ _ _).continuousAt
  have hev := hcont.eventually (boundaryProfile_eventuallyEq_one ⟨hh.1, hh.2⟩)
  have hval : ∀ u, ((⇑(R.planes.prune (R.planes.ref ⟨y, hy⟩)) ∘
      R.planes.model (R.planes.ref ⟨y, hy⟩)) u (Sum.inr i)).snd =
      (Bscale.rho (R.planes.ref ⟨y, hy⟩))⁻¹ * boundaryProfile (boundaryModelHeight
        (P.height i (R.planes.ref ⟨y, hy⟩)) (Bscale.rho (R.planes.ref ⟨y, hy⟩))
        (row (R.planes.ref ⟨y, hy⟩) i) (eta (R.planes.ref ⟨y, hy⟩) (R.planes.ref ⟨y, hy⟩)) u) :=
    fun u => by
      have h1 := (hslot (R.planes.ref ⟨y, hy⟩) (R.planes.model (R.planes.ref ⟨y, hy⟩) u)
        i).trans (R.model_listed _ ha i hi u)
      have h2 := congrArg (fun v : WithLp 2 (ℝ² × ℝ) => v.snd) h1
      refine h2.trans ?_
      simp only [planeBlockEmbed_snd, boundaryModel, Prod.smul_snd, boundaryBlock_snd,
        smul_eq_mul]
  have hloc0 : ∀ᶠ u in 𝓝 (eta (R.planes.ref ⟨y, hy⟩) (R.planes.pre ⟨y, hy⟩)),
      ((⇑(R.planes.prune (R.planes.ref ⟨y, hy⟩)) ∘
        R.planes.model (R.planes.ref ⟨y, hy⟩)) u (Sum.inr i)).snd =
        (Bscale.rho (R.planes.ref ⟨y, hy⟩))⁻¹ :=
    hev.mono fun u hu => by rw [hval u, hu, mul_one]
  have hc := congrFun hcoord (R.planes.pre ⟨y, hy⟩)
  have hpl2 : R.planes.plane y = stagePlane R.planes.model R.planes.prune eta
      (R.planes.ref ⟨y, hy⟩) (R.planes.pre ⟨y, hy⟩) := by
    rw [hpl]
    simp only [stagePlane, hc]
  rw [hpl2]
  by_cases hd : DifferentiableAt ℝ (⇑(R.planes.prune (R.planes.ref ⟨y, hy⟩)) ∘
      R.planes.model (R.planes.ref ⟨y, hy⟩))
      (eta (R.planes.ref ⟨y, hy⟩) (R.planes.pre ⟨y, hy⟩))
  · exact stagePlane_le_ker_marker
      (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
      R.planes.model R.planes.prune eta _ _ (Sum.inr i) hd hloc0
  · have h0 := fderiv_zero_of_not_differentiableAt hd
    intro v hv
    obtain ⟨u, hu⟩ := hv
    subst hu
    simp only [ContinuousLinearMap.coe_coe, h0, zero_apply,
      Submodule.zero_mem]

theorem rsel_cmp {Γ sg eg : ℝ} (hR : BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg)
    (x₀ : W.pieceInterior ⊤) {x : BA} (hx : x ∈ Φ.stageCloud st)
    {q : W.pieceInterior ⊤} (hq : Φ.stageProj st (Φ.stageMap q.val) = x) :
    3 / 5 * Bscale.rho q ≤ Bscale.rho (R.planes.rsel x₀ x).val ∧
      Bscale.rho (R.planes.rsel x₀ x).val ≤ 5 / 3 * Bscale.rho q := by
  have hT : x ∈ Φ.stageCloudEnlarged st := Set.image_mono hR.cloud_subset hx
  have hsel := R.rpre_spec ⟨x, hT⟩
  rw [R.planes.rsel_of_mem x₀ hT]
  have h1 := hR.preimage_comparable x hT (R.planes.rpre ⟨x, hT⟩) q hsel hq
  have h2 := hR.preimage_comparable x hT q (R.planes.rpre ⟨x, hT⟩) hq hsel
  constructor <;> linarith

theorem radius_window {Γ sg eg : ℝ} (hR : BoundaryEnhancedPlaneSpecWithComparableRadii R Γ sg eg)
    (x₀ : W.pieceInterior ⊤) {Ξs : ℝ} (hΞ : 0 < Ξs) (hsgΞ : sg ≤ Ξs / 10000)
    {x y : BA} (hx : x ∈ Φ.stageCloud st) (hy : y ∈ Φ.stageCloud st)
    (hd : dist y x ≤ 88 * Ξs⁻¹ * max (sg * Bscale.rho (R.planes.rsel x₀ y).val)
      (sg * Bscale.rho (R.planes.rsel x₀ x).val)) :
    sg * Bscale.rho (R.planes.rsel x₀ x).val / (5 / 3) ≤ sg * Bscale.rho (R.planes.rsel x₀ y).val ∧
      sg * Bscale.rho (R.planes.rsel x₀ y).val ≤
        5 / 3 * (sg * Bscale.rho (R.planes.rsel x₀ x).val) := by
  have hsel : ∀ z ∈ Φ.stageCloudEnlarged st,
      Φ.stageProj st (Φ.stageMap (R.planes.rsel x₀ z).val) = z := fun z hz => by
    rw [R.planes.rsel_of_mem x₀ hz]
    exact R.rpre_spec ⟨z, hz⟩
  have hL : 0 ≤ 88 * Ξs⁻¹ := by positivity
  have hLs : 88 * Ξs⁻¹ * sg ≤ 1 / 5 := by
    have h1 : Ξs⁻¹ * sg ≤ 1 / 10000 := by
      rw [inv_mul_le_iff₀ hΞ]
      linarith only [hsgΞ]
    linarith only [h1]
  exact hR.radius_mcb (R.planes.rsel x₀) hsel (88 * Ξs⁻¹) hL hLs x
    (Set.image_mono hR.cloud_subset hx) y (Set.image_mono hR.cloud_subset hy) hd

end BoundaryStageReferences

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
