module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFlow
public import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingFromOpen
public import DifferentialGeometry.Topology.Embedding.Open
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold Bundle TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)

theorem backwardSurvivorTerminalFaceMap_isOpenEmbedding :
    _root_.Topology.IsOpenEmbedding (H.backwardSurvivorTerminalFaceMap first i hle) :=
  IsLocalHomeomorph.isOpenEmbedding_of_injective
    (H.backwardSurvivorTerminalFaceMap_isLocalDiffeomorph first i hle).isLocalHomeomorph
    (H.backwardSurvivorTerminalFaceMap_injective first i hle)

theorem image_preimage_backwardSurvivorTerminalFaceMap
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val)) :
    H.backwardSurvivorTerminalFaceMap first i hle ''
      (H.backwardSurvivorTerminalFaceMap first i hle ⁻¹' K) = K :=
  Set.image_preimage_eq_of_subset
    (f := H.backwardSurvivorTerminalFaceMap first i hle)
    (fun x hx => (H.mem_range_backwardSurvivorTerminalFaceMap_iff first i hle x).mpr
      (htrace x hx))

theorem isCompact_preimage_backwardSurvivorTerminalFaceMap
    (K : Set (H.event i).incoming.terminalRegularOpen) (hK : IsCompact K)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val)) :
    IsCompact (H.backwardSurvivorTerminalFaceMap first i hle ⁻¹' K) :=
  (_root_.Topology.IsInducing.isCompact_preimage_iff
    (H.backwardSurvivorTerminalFaceMap_isOpenEmbedding first i hle).isInducing
    (fun x hx => (H.mem_range_backwardSurvivorTerminalFaceMap_iff first i hle x).mpr
      (htrace x hx))).mpr hK

theorem isConnected_preimage_backwardSurvivorTerminalFaceMap
    (K : Set (H.event i).incoming.terminalRegularOpen) (hK : IsConnected K)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val)) :
    IsConnected (H.backwardSurvivorTerminalFaceMap first i hle ⁻¹' K) :=
  ((H.backwardSurvivorTerminalFaceMap_isOpenEmbedding first i hle).isConnected_preimage_iff
    (fun x hx => (H.mem_range_backwardSurvivorTerminalFaceMap_iff first i hle x).mpr
      (htrace x hx))).mpr hK

theorem preimage_interior_backwardSurvivorTerminalFaceMap
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    H.backwardSurvivorTerminalFaceMap first i hle ⁻¹' interior K =
      interior (H.backwardSurvivorTerminalFaceMap first i hle ⁻¹' K) :=
  _root_.IsOpenMap.preimage_interior_eq_interior_preimage
    (H.backwardSurvivorTerminalFaceMap_isOpenEmbedding first i hle).isOpenMap
    (H.backwardSurvivorTerminalFaceMap_isOpenEmbedding first i hle).continuous K

def backwardSurvivorFootprintInterior
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    Opens (H.backwardSurvivorTerminalFace first i hle) :=
  ⟨H.backwardSurvivorTerminalFaceMap first i hle ⁻¹' interior K,
    isOpen_interior.preimage
      (H.backwardSurvivorTerminalFaceMap_isOpenEmbedding first i hle).continuous⟩

def backwardSurvivorFootprintMap
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    H.backwardSurvivorFootprintInterior first i hle K →
      (H.event i).incoming.terminalRegularOpen :=
  H.backwardSurvivorTerminalFaceMap first i hle ∘ Subtype.val

theorem backwardSurvivorFootprintMap_isLocalDiffeomorph
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (H.backwardSurvivorFootprintMap first i hle K) := by
  intro x
  exact (DifferentialGeometry.isLocalDiffeomorph_subtype_val (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (H.backwardSurvivorFootprintInterior first i hle K) x).comp DifferentialGeometry.Topology.Manifold.Background.ThreeModel _
      (H.backwardSurvivorTerminalFaceMap_isLocalDiffeomorph first i hle x.val)

theorem backwardSurvivorFootprintMap_injective
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    Function.Injective (H.backwardSurvivorFootprintMap first i hle K) :=
  (H.backwardSurvivorTerminalFaceMap_injective first i hle).comp Subtype.val_injective

theorem range_backwardSurvivorFootprintMap
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val)) :
    range (H.backwardSurvivorFootprintMap first i hle K) = interior K := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    obtain ⟨y, hy⟩ := (H.mem_range_backwardSurvivorTerminalFaceMap_iff first i hle x).mpr
      (htrace x (interior_subset hx))
    exact ⟨⟨y, by change H.backwardSurvivorTerminalFaceMap first i hle y ∈ interior K
                  rwa [hy]⟩, hy⟩

theorem backwardSurvivorTerminalFaceMetric_restrict_footprint_terminal
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    (H.backwardSurvivorTerminalFaceMetric first i hle (H.time i.succ)).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K) =
      localPullMetric (H.event i).terminal.metric (H.backwardSurvivorFootprintMap first i hle K)
        (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K) := by
  rw [H.backwardSurvivorTerminalFaceMetric_terminal]
  rw [← DifferentialGeometry.localPullMetric_subtype_val]
  exact DifferentialGeometry.localPullMetric_comp _ _ _ _ _ _

open scoped TopologicalSpace.Opens

private local instance : SigmaCompactSpace (H.backwardSurvivorTerminalFace first i hle) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorTerminalFace first i hle).isOpen)

instance instSigmaCompactSpaceBackwardSurvivorFootprintInterior
    {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    SigmaCompactSpace (H.backwardSurvivorFootprintInterior first i hle K) := by
  let : SigmaCompactSpace (H.backwardSurvivorDomain first i.castSucc hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorDomain first i.castSucc hle).isOpen)
  let : SigmaCompactSpace (H.backwardSurvivorTerminalFace first i hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorTerminalFace first i hle).isOpen)
  exact isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorFootprintInterior first i hle K).isOpen)

private theorem footprint_restrictOpen_jointContMDiffOn
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    (F : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (V : Opens M)
    (J : Set ℝ)
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M =>
        (⟨q.2, (F q.1).inner q.2⟩ : TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × V =>
        (⟨q.2, ((F q.1).restrictOpen V).inner q.2⟩ :
          TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
            (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ univ) := by
  apply DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
    (fun t => (F t).restrictOpen V) _
  intro p j k
  apply DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback F _ hsm
    (fun t => (F t).restrictOpen V) Subtype.val contMDiff_subtype_val
  intro t ht x v w
  simp only [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply]

theorem exists_backwardSurvivorFootprint_isSolutionOn
    (K : Set (H.event i).incoming.terminalRegularOpen) :
    ∃ G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorFootprintInterior first i hle K),
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
            (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
              (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      (∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
        G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
          (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      G (H.time i.succ) = localPullMetric (H.event i).terminal.metric
        (H.backwardSurvivorFootprintMap first i hle K)
        (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
        (fun q : ℝ × H.backwardSurvivorFootprintInterior first i hle K =>
          (⟨q.2, (G q.1).inner q.2⟩ : TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
            (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
        (Icc (H.time first) (H.time i.succ) ×ˢ univ) ∧
      IsSolutionOn ({ metric := G } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K)) (Analysis.TimeInterval.RealTimeInterval.closed (H.time first) (H.time i.succ)
            (H.time_strictMono.monotone (hle.trans i.castSucc_lt_succ.le))) := by
  obtain ⟨F, hslabs, hlast, hsm, hsol⟩ :=
    H.exists_backwardSurvivorTerminal_isSolutionOn first i hle
  let V := H.backwardSurvivorFootprintInterior first i hle K
  let restrictMetric : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorTerminalFace first i hle) → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V :=
    fun g => g.restrictOpen V
  let G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V := fun t => restrictMetric (F t)
  let _ : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 V := IsManifold.of_le (n := ∞) (by decide)
  exact ⟨G,
    fun j hf hl t ht => congrArg restrictMetric (hslabs j hf hl t ht),
    fun t ht => congrArg restrictMetric (hlast t ht),
    (congrArg restrictMetric
      (hlast _ ⟨(H.time_strictMono i.castSucc_lt_succ).le, le_rfl⟩)).trans
        (H.backwardSurvivorTerminalFaceMetric_restrict_footprint_terminal first i hle K),
    footprint_restrictOpen_jointContMDiffOn F V _ hsm,
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen _ hsol V⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)

def backwardSurvivorFootprintPoint
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (p : (H.event i).incoming.terminalRegularOpen) (hp : p ∈ interior K) :
    H.backwardSurvivorFootprintInterior first i hle K :=
  ⟨⟨⟨p.val, htrace p (interior_subset hp)⟩, p.property⟩, hp⟩

@[simp] theorem backwardSurvivorFootprintMap_point
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (p : (H.event i).incoming.terminalRegularOpen) (hp : p ∈ interior K) :
    H.backwardSurvivorFootprintMap first i hle K
      (H.backwardSurvivorFootprintPoint first i hle K htrace p hp) = p := rfl

theorem terminal_closedBall_subset_range_backwardSurvivorFootprintMap
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (p : (H.event i).incoming.terminalRegularOpen) (R : ℝ≥0)
    (hball : {x | riemannianEDistOf (H.event i).terminal.metric p x ≤ R} ⊆ interior K) :
    {x | riemannianEDistOf (H.event i).terminal.metric p x ≤ R} ⊆
      range (H.backwardSurvivorFootprintMap first i hle K) := by
  rw [H.range_backwardSurvivorFootprintMap first i hle K htrace]
  exact hball

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)

variable {X : Type*}

def backwardSurvivorFootprintLift
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (F : X → (H.event i).incoming.terminalRegularOpen) (hF : range F ⊆ interior K) :
    X → H.backwardSurvivorFootprintInterior first i hle K := fun x =>
  H.backwardSurvivorFootprintPoint first i hle K htrace (F x) (hF (mem_range_self x))

@[simp] theorem backwardSurvivorFootprintMap_lift
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (F : X → (H.event i).incoming.terminalRegularOpen) (hF : range F ⊆ interior K) (x : X) :
    H.backwardSurvivorFootprintMap first i hle K
      (H.backwardSurvivorFootprintLift first i hle K htrace F hF x) = F x := rfl

@[simp] theorem backwardSurvivorFootprintMap_comp_lift
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (F : X → (H.event i).incoming.terminalRegularOpen) (hF : range F ⊆ interior K) :
    H.backwardSurvivorFootprintMap first i hle K ∘
      H.backwardSurvivorFootprintLift first i hle K htrace F hF = F := rfl

theorem backwardSurvivorFootprintLift_unique
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (F : X → (H.event i).incoming.terminalRegularOpen) (hF : range F ⊆ interior K)
    (L : X → H.backwardSurvivorFootprintInterior first i hle K)
    (hL : H.backwardSurvivorFootprintMap first i hle K ∘ L = F) :
    L = H.backwardSurvivorFootprintLift first i hle K htrace F hF := by
  funext x
  apply H.backwardSurvivorFootprintMap_injective first i hle K
  exact congrFun hL x

variable {E XH : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace XH] {I : ModelWithCorners ℝ E XH}
  [TopologicalSpace X] [ChartedSpace XH X]

theorem backwardSurvivorFootprintLift_contMDiff
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (F : X → (H.event i).incoming.terminalRegularOpen) (hF : range F ⊆ interior K)
    {n : ℕ∞ω} (hsmooth : ContMDiff I DifferentialGeometry.Topology.Manifold.Background.ThreeModel n F) :
    ContMDiff I DifferentialGeometry.Topology.Manifold.Background.ThreeModel n (H.backwardSurvivorFootprintLift first i hle K htrace F hF) := by
  apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff
    (H.backwardSurvivorFootprintInterior first i hle K) _).mp
  apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff
    (H.backwardSurvivorTerminalFace first i hle) _).mp
  apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff
    (H.backwardSurvivorDomain first i.castSucc hle) _).mp
  change ContMDiff I DifferentialGeometry.Topology.Manifold.Background.ThreeModel n (Subtype.val ∘ F)
  exact contMDiff_subtype_val.comp hsmooth

theorem backwardSurvivorFootprintLift_isSmoothEmbedding
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (F : X → (H.event i).incoming.terminalRegularOpen) (hF : range F ⊆ interior K)
    (hemb : IsSmoothEmbedding I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ F) :
    IsSmoothEmbedding I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (H.backwardSurvivorFootprintLift first i hle K htrace F hF) := by
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen I DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.backwardSurvivorFootprintInterior first i hle K)
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen I DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.backwardSurvivorTerminalFace first i hle)
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen I DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.backwardSurvivorDomain first i.castSucc hle)
  exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen I DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.event i).incoming.terminalRegularOpen F hemb

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

set_option autoImplicit false

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : ObservedHistory.{u}} {first : Fin (H.eventCount + 1)}
  {i : Fin H.eventCount} {hle : first ≤ i.castSucc}

variable {E XH X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace XH] {I : ModelWithCorners ℝ E XH}
  [TopologicalSpace X] [ChartedSpace XH X] [IsManifold I ∞ X] [T2Space X]

private theorem localPullMetric_footprint_restrict_eq
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorTerminalFace first i hle))
    (K₁ K₂ : Set (H.event i).incoming.terminalRegularOpen)
    (Φ₁ : X → H.backwardSurvivorFootprintInterior first i hle K₁)
    (Φ₂ : X → H.backwardSurvivorFootprintInterior first i hle K₂)
    (hΦ₁ : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ₁)
    (hΦ₂ : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ₂)
    (hcomp : H.backwardSurvivorFootprintMap first i hle K₁ ∘ Φ₁ =
      H.backwardSurvivorFootprintMap first i hle K₂ ∘ Φ₂) :
    localPullMetric (g.restrictOpen (H.backwardSurvivorFootprintInterior first i hle K₁))
      Φ₁ hΦ₁ =
    localPullMetric (g.restrictOpen (H.backwardSurvivorFootprintInterior first i hle K₂))
      Φ₂ hΦ₂ := by
  have heq : (Subtype.val ∘ Φ₁ : X → H.backwardSurvivorTerminalFace first i hle) =
      Subtype.val ∘ Φ₂ := by
    funext x
    apply H.backwardSurvivorTerminalFaceMap_injective first i hle
    exact congrFun hcomp x
  rw [← localPullMetric_subtype_val g (H.backwardSurvivorFootprintInterior first i hle K₁),
    ← localPullMetric_subtype_val g (H.backwardSurvivorFootprintInterior first i hle K₂)]
  rw [localPullMetric_comp g Subtype.val Φ₁ _ hΦ₁
      (isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val _) hΦ₁),
    localPullMetric_comp g Subtype.val Φ₂ _ hΦ₂
      (isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val _) hΦ₂)]
  congr 1

theorem localPullMetric_backwardSurvivorFootprint_eq
    (K₁ K₂ : Set (H.event i).incoming.terminalRegularOpen)
    (G₁ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorFootprintInterior first i hle K₁))
    (G₂ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorFootprintInterior first i hle K₂))
    (hslabs₁ : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc)
      (hl : j.succ ≤ i.castSucc), ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
      G₁ t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
        (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K₁))
    (hslabs₂ : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc)
      (hl : j.succ ≤ i.castSucc), ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
      G₂ t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
        (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K₂))
    (hlast₁ : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G₁ t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K₁))
    (hlast₂ : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G₂ t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K₂))
    (Φ₁ : X → H.backwardSurvivorFootprintInterior first i hle K₁)
    (Φ₂ : X → H.backwardSurvivorFootprintInterior first i hle K₂)
    (hΦ₁ : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ₁)
    (hΦ₂ : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ₂)
    (hcomp : H.backwardSurvivorFootprintMap first i hle K₁ ∘ Φ₁ =
      H.backwardSurvivorFootprintMap first i hle K₂ ∘ Φ₂)
    {t : ℝ} (ht : t ∈ Icc (H.time first) (H.time i.succ)) :
    localPullMetric (G₁ t) Φ₁ hΦ₁ = localPullMetric (G₂ t) Φ₂ hΦ₂ := by
  by_cases hlast : H.time i.castSucc ≤ t
  · rw [hlast₁ t ⟨hlast, ht.2⟩, hlast₂ t ⟨hlast, ht.2⟩]
    exact localPullMetric_footprint_restrict_eq _ K₁ K₂ Φ₁ Φ₂ hΦ₁ hΦ₂ hcomp
  have hti : t < H.time i.castSucc := lt_of_not_ge hlast
  let tH : Icc (0 : ℝ) H.horizon :=
    ⟨t, (H.time_nonneg first).trans ht.1, ht.2.trans (H.time_le_horizon_at i.succ)⟩
  let k := H.activeStage tH
  have hk : k < i.castSucc := by
    apply H.time_strictMono.lt_iff_lt.mp
    exact (H.activeStage_time_le tH).trans_lt hti
  have hkfirst : first ≤ k := H.le_activeStage tH first ht.1
  let j : Fin H.eventCount := ⟨k.val, by have := i.isLt; change k.val < H.eventCount; omega⟩
  have hjnext : j.succ ≤ i.castSucc := by
    change k.val + 1 ≤ i.val
    exact hk
  have htj : t ∈ Icc (H.time j.castSucc) (H.time j.succ) :=
    ⟨H.activeStage_time_le tH,
      (H.activeStage_before_next tH (show k.val < H.eventCount from j.isLt)).le⟩
  rw [hslabs₁ j hkfirst hjnext t htj, hslabs₂ j hkfirst hjnext t htj]
  exact localPullMetric_footprint_restrict_eq _ K₁ K₂ Φ₁ Φ₂ hΦ₁ hΦ₂ hcomp

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
