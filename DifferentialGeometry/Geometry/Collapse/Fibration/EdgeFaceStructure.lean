module

public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeRankTwoSubmersion
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeZeroFaceExplicit
public import DifferentialGeometry.Topology.Attachment.ClosedCellConnected
public import DifferentialGeometry.Topology.Ehresmann.ArcEndDescent
public import DifferentialGeometry.Topology.Ehresmann.ZeroDomainLocal
public import DifferentialGeometry.Topology.Manifold.Submersion.Descent
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBaseComponents

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

section EdgeBlockProjection


local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithPlanes

variable {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

def edgeBlockProj (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) :
    X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) := fun y =>
  (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E y)

def edgeValB (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) :
    Ĉ.edgeBaseOpens → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) :=
  fun cc => ((cc : Ĉ.toChain.finalBase 1) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))

theorem edgeValB_edgeProj (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (z : Ĉ.edgeSource) :
    Ĉ.edgeValB (Ĉ.edgeProj z) = Ĉ.edgeBlockProj z.1 := rfl

theorem continuous_edgeBlockProj (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) :
    Continuous Ĉ.edgeBlockProj :=
  (gafStageQ L.toLocalChartFamily L.zero 1).starProjection.continuous.comp
    Ĉ.toChain.stage_smooth.2.2.continuous

theorem contMDiff_edgeBlockProj (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)) ∞
      Ĉ.edgeBlockProj := A.proj.contMDiff_stageProjection 1

theorem contMDiff_edgeValB (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) :
    let _ := A.edgeChartedSpace1
    ContMDiff (𝓡 1) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)) ∞
      Ĉ.edgeValB := by
  intro _
  exact (A.edge_isManifold1.2.1).comp (contMDiff_subtype_val (I := 𝓡 1))

theorem edge_proper (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ2 : 2 ≤ Δ)
    (A : SmoothStageBasis Ĉ.toChain) (Kc : Set Ĉ.edgeBaseOpens) (hKc : IsCompact Kc) :
    let _ := A.edgeChartedSpace1
    IsCompact (Subtype.val '' {x : Ĉ.edgeSource | Ĉ.edgeProj x ∈ Kc ∧
      Ĉ.edgeHeight x ≤ 4 * Δ}) := by
  intro _
  have hcomp : IsCompact (Ĉ.edgeValB '' Kc) :=
    hKc.image (Ĉ.contMDiff_edgeValB A).continuous
  have h := Ĉ.toChain.edgeSublevel_preimage_isCompact (Δ := Δ) hcomp
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨⟨_, hx1, rfl⟩, hx2⟩
  · rintro ⟨⟨cc, hcc, hcy⟩, hy2⟩
    have hR : Ĉ.edgeBlockProj y ∈ edgeRatio L := by
      have h1 : Ĉ.edgeBlockProj y = Ĉ.edgeValB cc := hcy.symm
      rw [h1]
      exact cc.2
    have hys : y ∈ Ĉ.edgeSource := Ĉ.mem_edgeSource hΔ2 hR hy2
    refine ⟨⟨y, hys⟩, ⟨?_, hy2⟩, rfl⟩
    have : Ĉ.edgeProj ⟨y, hys⟩ = cc := by
      apply Subtype.ext
      apply Subtype.ext
      exact hcy.symm
    rw [this]
    exact hcc

theorem edge_descended_mfderiv (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain)
    {N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))} (hN : IsOpen N)
    {hh : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) → ℝ}
    (hhN : ContDiffOn ℝ ∞ hh N) {F : X → ℝ}
    (hFeq : ∀ y, F y = hh (Ĉ.edgeBlockProj y)) (z : Ĉ.edgeSource)
    (hz : Ĉ.edgeBlockProj z.1 ∈ N) :
    let _ := A.edgeChartedSpace1
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun cc => hh (Ĉ.edgeValB cc)) (Ĉ.edgeProj z) ∧
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F z.1 =
        (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (Ĉ.edgeValB cc)) (Ĉ.edgeProj z)).comp
          (mfderiv 𝓘(ℝ, E3) (𝓡 1) Ĉ.edgeProj z) := by
  intro _
  have hval := Ĉ.contMDiff_edgeValB A
  have hproj := Ĉ.edgeProj_contMDiff A
  have hblock := Ĉ.contMDiff_edgeBlockProj A
  have hFsm : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F z.1 := by
    have : F = fun y => hh (Ĉ.edgeBlockProj y) := funext hFeq
    rw [this]
    exact ((hhN.contDiffAt (hN.mem_nhds hz)).contMDiffAt).comp z.1 (hblock z.1)
  have hbsm : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun cc => hh (Ĉ.edgeValB cc))
      (Ĉ.edgeProj z) :=
    contMDiffAt_comp_of_contDiffOn (q := Ĉ.edgeValB) (hh := hh) (N := N)
      (x := Ĉ.edgeProj z) (hval (Ĉ.edgeProj z)) hhN hN hz
  refine ⟨hbsm, ?_⟩
  have h1 : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun w : Ĉ.edgeSource => F w.1) z =
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F z.1 :=
    mfderiv_comp_subtype_val Ĉ.edgeSource (fun _ => rfl) z
      (hFsm.mdifferentiableAt (by simp))
  have hF' : ∀ y : Ĉ.edgeSource, F y.1 = hh (Ĉ.edgeValB (Ĉ.edgeProj y)) := by
    intro y
    exact (hFeq y.1).trans (congrArg hh (Ĉ.edgeValB_edgeProj y).symm)
  have hchain := mfderiv_comp_eq_comp_of_comp (q := Ĉ.edgeProj) (e := Ĉ.edgeValB)
    (hh := hh) (N := N) (F := fun y : Ĉ.edgeSource => F y.1) (x := z)
    (hproj z) (hval (Ĉ.edgeProj z)) hhN hN
    (by rwa [Ĉ.edgeValB_edgeProj z]) hF'
  rw [← h1]
  exact hchain

theorem edge_regular_face_base (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) (M₂ : Set X)
    {N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))} (hN : IsOpen N)
    {hh : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) → ℝ}
    (hhN : ContDiffOn ℝ ∞ hh N)
    (hdef : ∀ y : X, Ĉ.edgeBlockProj y ∈ N → (y ∈ M₂ ↔ 0 ≤ hh (Ĉ.edgeBlockProj y)))
    {F : X → ℝ} (hFeq : ∀ y, F y = hh (Ĉ.edgeBlockProj y))
    (x₁ : Ĉ.edgeSource) (hx₁N : Ĉ.edgeBlockProj x₁.1 ∈ N)
    (hFne : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F x₁.1 ≠ 0)
    (hzero : hh (Ĉ.edgeBlockProj x₁.1) = 0) :
    let _ := A.edgeChartedSpace1
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (Ĉ.edgeValB cc)) (Ĉ.edgeProj x₁) ≠ 0 ∧
      Ĉ.edgeProj x₁ ∈ closure ((Ĉ.edgeProj '' {x : Ĉ.edgeSource |
        (x : X) ∈ M₂ ∧ Ĉ.edgeHeight x ≤ 4 * Δ})ᶜ) := by
  intro _
  obtain ⟨hbsm, hFcomp⟩ := Ĉ.edge_descended_mfderiv A hN hhN hFeq x₁ hx₁N
  have hdb : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (Ĉ.edgeValB cc)) (Ĉ.edgeProj x₁) ≠ 0 := by
    intro h0
    apply hFne
    rw [hFcomp, h0, ContinuousLinearMap.zero_comp]
    rfl
  refine ⟨hdb, ?_⟩
  have hval := Ĉ.contMDiff_edgeValB A
  have hx0 : hh (Ĉ.edgeValB (Ĉ.edgeProj x₁)) = 0 := by
    rw [Ĉ.edgeValB_edgeProj x₁]
    exact hzero
  have hcl : Ĉ.edgeProj x₁ ∈ closure {cc | hh (Ĉ.edgeValB cc) < 0} := by
    simpa only [hx0] using
      (DifferentialGeometry.Topology.Ehresmann.mem_closure_neg_of_mfderiv_ne_zero
        (I := 𝓡 1) (h := fun cc => hh (Ĉ.edgeValB cc)) hdb)
  have hO : IsOpen (Ĉ.edgeValB ⁻¹' N) := hN.preimage hval.continuous
  refine closure_mono ?_ (hO.closure_inter ⟨hcl, hx₁N⟩)
  rintro cc ⟨hcc, hccN⟩ ⟨w, ⟨hwM, -⟩, hw⟩
  have hwN : Ĉ.edgeBlockProj w.1 ∈ N := by
    rw [← Ĉ.edgeValB_edgeProj w, hw]
    exact hccN
  have h1 := (hdef w.1 hwN).mp hwM
  have h2 : hh (Ĉ.edgeValB cc) < 0 := hcc
  rw [← hw, Ĉ.edgeValB_edgeProj w] at h2
  exact (not_le_of_gt h2) h1

theorem edge_regular_face_fibre (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) (M₂ : Set X)
    {N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))} (hN : IsOpen N)
    {hh : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) → ℝ}
    (hhN : ContDiffOn ℝ ∞ hh N)
    (hdef : ∀ y : X, Ĉ.edgeBlockProj y ∈ N → (y ∈ M₂ ↔ 0 ≤ hh (Ĉ.edgeBlockProj y)))
    {F : X → ℝ} (hFeq : ∀ y, F y = hh (Ĉ.edgeBlockProj y))
    (x₁ : Ĉ.edgeSource) (hx₁N : Ĉ.edgeBlockProj x₁.1 ∈ N)
    (hzero : hh (Ĉ.edgeBlockProj x₁.1) = 0) :
    let _ := A.edgeChartedSpace1
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (Ĉ.edgeValB cc)) (Ĉ.edgeProj x₁) ≠ 0 →
      ∀ z : Ĉ.edgeSource, Ĉ.edgeProj z = Ĉ.edgeProj x₁ → z.1 ∈ closure (M₂ᶜ) := by
  intro _ hdb z hz
  have hblk : Ĉ.edgeBlockProj z.1 = Ĉ.edgeBlockProj x₁.1 := by
    rw [← Ĉ.edgeValB_edgeProj z, ← Ĉ.edgeValB_edgeProj x₁, hz]
  have hzN : Ĉ.edgeBlockProj z.1 ∈ N := by
    rw [hblk]
    exact hx₁N
  have hzF : F z.1 = 0 := by
    rw [hFeq, hblk]
    exact hzero
  obtain ⟨-, hFcomp⟩ := Ĉ.edge_descended_mfderiv A hN hhN hFeq z hzN
  have hdb' : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (Ĉ.edgeValB cc)) (Ĉ.edgeProj z) ≠ 0 := by
    rw [hz]
    exact hdb
  have hFne' : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F z.1 ≠ 0 := by
    rw [hFcomp]
    intro hc0
    apply hdb'
    ext w
    obtain ⟨v, hv⟩ := Ĉ.edge_proj_submersion A z w
    have h1 : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (Ĉ.edgeValB cc)) (Ĉ.edgeProj z)
        (mfderiv 𝓘(ℝ, E3) (𝓡 1) Ĉ.edgeProj z v) = 0 := congrArg (fun Lm => Lm v) hc0
    rw [hv] at h1
    exact h1
  have hcl : z.1 ∈ closure {y | F y < 0} := by
    simpa only [hzF] using
      (DifferentialGeometry.Topology.Ehresmann.mem_closure_neg_of_mfderiv_ne_zero
        (I := 𝓘(ℝ, E3)) (h := F) hFne')
  have hO : IsOpen (Ĉ.edgeBlockProj ⁻¹' N) := hN.preimage Ĉ.continuous_edgeBlockProj
  refine closure_mono ?_ (hO.closure_inter ⟨hcl, hzN⟩)
  rintro y ⟨hy1, hyN⟩ hyM
  have h1 := (hdef y hyN).mp hyM
  rw [← hFeq y] at h1
  have h2 : F y < 0 := hy1
  exact (not_le_of_gt h2) h1

end StageChainWithPlanes


end EdgeBlockProjection


section EdgeFaceStructure


local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

section Faces

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

abbrev edgeCarrier
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (K₃ : SmoothCompactOneDomain C.slimBs) : Set X :=
  C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier

abbrev edgeC2
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (K₃ : SmoothCompactOneDomain C.slimBs) : Set C.edgeBaseOpens :=
  C.edgeProj '' {x : C.edgeSource | (x : X) ∈ edgeCarrier C K₃ ∧
    C.edgeHeight x ≤ 4 * Δ}

theorem edge_face_data
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    {x : X} (hx : x ∈ frontier (edgeCarrier C K₃)) :
    x ∈ edgeCarrier C K₃ ∧
    ∃ N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      C.toStageChainWithPlanes.edgeBlockProj x ∈ N ∧
      ∃ hh : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ,
        ContDiffOn ℝ ∞ hh N ∧
        (∀ z : X, C.toStageChainWithPlanes.edgeBlockProj z ∈ N →
          (z ∈ edgeCarrier C K₃ ↔ 0 ≤ hh (C.toStageChainWithPlanes.edgeBlockProj z))) ∧
        ∃ F : X → ℝ, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F x ∧
          mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F x ≠ 0 ∧
          ∀ z : X, F z = hh (C.toStageChainWithPlanes.edgeBlockProj z) := by
  have hSD : C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier :=
    (C.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg).1
  have hKc : IsClosed K₃.carrier := K₃.isCompact_carrier.isClosed
  rcases C.frontier_outsideSlimPieceInterior_cases hεr K₃ D₃ hD hKs hKF hDreg hdD hx with
    ⟨k, hk, hK⟩ | ⟨y, hy, hyC, hxy⟩
  · refine ⟨(C.toStageChainWithPlanes.edge_zero_fibre_subset hεr K₃.carrier k hk hK rfl).2, ?_⟩
    exact C.toStageChainWithPlanes.edge_zero_face_descent hεr hKc k hk hK
  · refine ⟨(C.edge_slim_face_descent hεr K₃ D₃ hSD hy hyC hxy).1 x rfl, ?_⟩
    obtain ⟨-, N, hNo, hxN, hh, hhs, hdef, F, hF, hFne, hFeq⟩ :=
      C.edge_slim_face_descent hεr K₃ D₃ hSD hy hyC hxy
    exact ⟨N, hNo, hxN, hh, hhs.contDiffOn, hdef, F, hF, hFne, hFeq⟩

theorem edge_frontier_H
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (hcpt : IsCompact (edgeCarrier C K₃ ∩
      Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ})) :
    let _ := A.edgeChartedSpace1
    frontier (edgeCarrier C K₃) ∩
        Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ} =
      Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ ∧
        C.edgeProj x ∈ frontier (edgeC2 C K₃)} := by
  intro _
  have hproj := C.edgeProj_contMDiff A
  have hdisk : ∀ cc : C.edgeBaseOpens, ∃ φ : ClosedCell 2 → X, Continuous φ ∧
      range φ = Subtype.val '' {x : C.edgeSource | C.edgeProj x = cc ∧
        C.edgeHeight x ≤ 4 * Δ} := fun cc => by
    obtain ⟨φ, hφ, hr⟩ := C.toStageChainWithPlanes.edgeProj_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc
      hγc1 hβc1 cc
    exact ⟨φ, hφ.isEmbedding.continuous, hr⟩
  ext y
  constructor
  · rintro ⟨hyF, x, hxT, rfl⟩
    refine ⟨x, ⟨hxT, ?_⟩, rfl⟩
    obtain ⟨hyM, N, hN, hyN, hh, hhN, hdef, F, hF, hFne, hFeq⟩ :=
      C.edge_face_data hεr K₃ D₃ hD hKs hKF hDreg hdD hyF
    have hzero := DifferentialGeometry.Topology.Ehresmann.eq_zero_of_mem_frontier_of_descended
      C.toStageChainWithPlanes.continuous_edgeBlockProj hN hhN.continuousOn hdef hyF hyM hyN
    obtain ⟨-, hcl⟩ := C.toStageChainWithPlanes.edge_regular_face_base A _ hN hhN hdef hFeq x hyN hFne
      hzero
    refine ⟨subset_closure ⟨x, ⟨hyM, hxT⟩, rfl⟩, ?_⟩
    rw [interior_eq_compl_closure_compl]
    exact not_not.mpr hcl
  · rintro ⟨x, ⟨hxT, hxf⟩, rfl⟩
    refine ⟨?_, x, hxT, rfl⟩
    obtain ⟨x₁, hx₁c, hx₁T, hx₁F⟩ := C.toStageChainWithPlanes.edgeBase_frontier_facePoint hΔ2 hdisk
      hproj.continuous hcpt hxf
    obtain ⟨hx₁M, N, hN, hx₁N, hh, hhN, hdef, F, hF, hFne, hFeq⟩ :=
      C.edge_face_data hεr K₃ D₃ hD hKs hKF hDreg hdD hx₁F
    have hzero := DifferentialGeometry.Topology.Ehresmann.eq_zero_of_mem_frontier_of_descended
      C.toStageChainWithPlanes.continuous_edgeBlockProj hN hhN.continuousOn hdef hx₁F hx₁M hx₁N
    obtain ⟨hdb, -⟩ := C.toStageChainWithPlanes.edge_regular_face_base A _ hN hhN hdef hFeq x₁ hx₁N
      hFne hzero
    have hcl := C.toStageChainWithPlanes.edge_regular_face_fibre A _ hN hhN hdef hFeq x₁ hx₁N hzero
      hdb x hx₁c.symm
    have hsat := C.edgeDisk_face_saturated hεr hΔ2 K₃ D₃ hD hKs hKF hDreg hdD
      (C.edgeProj x) ⟨x₁.1, ⟨x₁, ⟨hx₁c, hx₁T⟩, rfl⟩, hx₁F⟩ ⟨x, ⟨rfl, hxT⟩, rfl⟩
    refine ⟨subset_closure hsat, ?_⟩
    rw [interior_eq_compl_closure_compl]
    exact not_not.mpr hcl

theorem edge_vertical_V
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (hcpt : IsCompact (edgeCarrier C K₃ ∩
      Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ})) :
    let _ := A.edgeChartedSpace1
    edgeCarrier C K₃ ∩ Subtype.val '' {x : C.edgeSource | C.edgeHeight x = 4 * Δ} =
      Subtype.val '' {x : C.edgeSource | C.edgeProj x ∈ (edgeC2 C K₃) ∧
        C.edgeHeight x = 4 * Δ} := by
  intro _
  obtain ⟨-, hsat, -⟩ := C.edgeCompactDomain A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1
    hβc1 K₃ D₃ hD hKs hKF hDreg hdD hcpt
  ext y
  constructor
  · rintro ⟨hyM, x, hx, rfl⟩
    have h1 : (x : X) ∈ edgeCarrier C K₃ ∩
        Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ} :=
      ⟨hyM, x, hx.le, rfl⟩
    rw [hsat] at h1
    obtain ⟨x', ⟨hx'c, -⟩, hx'y⟩ := h1
    have : x' = x := Subtype.ext hx'y
    subst this
    exact ⟨x', ⟨hx'c, hx⟩, rfl⟩
  · rintro ⟨x, ⟨hxc, hx⟩, rfl⟩
    have h1 : (x : X) ∈ Subtype.val '' {x : C.edgeSource |
        C.edgeProj x ∈ (edgeC2 C K₃) ∧ C.edgeHeight x ≤ 4 * Δ} := ⟨x, ⟨hxc, hx.le⟩, rfl⟩
    rw [← hsat] at h1
    exact ⟨h1.1, x, hx, rfl⟩

theorem edge_components
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (hcpt : IsCompact (edgeCarrier C K₃ ∩
      Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ})) :
    let _ := A.edgeChartedSpace1
    ∃ (m l : ℕ) (e : (Fin m ⊕ Fin l) ≃ Component (edgeC2 C K₃))
      (a : Fin m → Icc (0 : ℝ) 1 → C.edgeBaseOpens)
      (cc : Fin l → Circle → C.edgeBaseOpens)
      (ε : (Fin m × Bool) ≃ {x : C.edgeBaseOpens // x ∈ frontier (edgeC2 C K₃)}),
      (∀ i, IsSmoothEmbedding (𝓡∂ 1) (𝓡 1) ∞ (a i)) ∧
      (∀ i, range (a i) = (e (Sum.inl i)).1) ∧
      (∀ j, IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ (cc j)) ∧
      (∀ j, range (cc j) = (e (Sum.inr j)).1) ∧
      ∀ i b, (ε (i, b)).1 = a i (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.iccEnd b) := by
  intro _
  have : IsManifold (𝓡 1) ∞ (C.toChain.finalBase 1) := A.edge_isManifold1.1
  obtain ⟨hC, -, hdom⟩ := C.edgeCompactDomain A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1
    hβc1 K₃ D₃ hD hKs hKF hDreg hdD hcpt
  exact finite_interval_circle_components hC hdom

theorem edgeBundleData
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) :
    let _ := A.edgeChartedSpace1
    ContMDiff 𝓘(ℝ, E3) (𝓡 1) ∞ C.edgeProj ∧
    (∀ x : C.edgeSource, Function.Surjective (mfderiv 𝓘(ℝ, E3) (𝓡 1) C.edgeProj x)) ∧
    (∀ x : C.edgeSource, C.edgeHeight x = 4 * Δ →
      Function.Surjective (fun v : TangentSpace 𝓘(ℝ, E3) (x : X) =>
        (mfderiv 𝓘(ℝ, E3) (𝓡 1) C.edgeProj x v,
          mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) C.edgeHeight x v))) ∧
    (∀ Kc : Set C.edgeBaseOpens, IsCompact Kc →
      IsCompact (Subtype.val '' {x : C.edgeSource | C.edgeProj x ∈ Kc ∧
        C.edgeHeight x ≤ 4 * Δ})) ∧
    (∀ cc : C.edgeBaseOpens, ∃ φ : ClosedCell 2 → X,
      IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
        range φ = Subtype.val '' {x : C.edgeSource | C.edgeProj x = cc ∧
          C.edgeHeight x ≤ 4 * Δ}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact C.edgeProj_contMDiff A
  · exact fun x => C.toStageChainWithPlanes.edge_proj_submersion A x
  · exact fun x hx => C.toStageChainWithPlanes.edge_rank_two A hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 x hx
  · exact fun Kc hKc => C.toStageChainWithPlanes.edge_proper hΔ2 A Kc hKc
  · exact fun cc =>
      C.toStageChainWithPlanes.edgeProj_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 cc

theorem edgeRow
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (hcpt : IsCompact (edgeCarrier C K₃ ∩
      Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ})) :
    type_of% (C.edgeCompactDomain A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt) ∧
    type_of% (C.edge_components A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt) ∧
    type_of% (C.edgeBundleData A hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1) ∧
    type_of% (C.edge_frontier_H A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt) ∧
    type_of% (C.edge_vertical_V A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact C.edgeCompactDomain A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt
  · exact C.edge_components A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt
  · exact C.edgeBundleData A hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1
  · exact C.edge_frontier_H A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt
  · exact C.edge_vertical_V A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt

end Faces

end StageChainWithAdjustmentBound

end EdgeFaceStructure


section EdgeZeroFaceLocalDefiningFunction


local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithPlanes

variable {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

theorem descended_mfderiv_ne_zero (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain)
    {N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))} (hN : IsOpen N)
    {hh : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) → ℝ}
    (hhN : ContDiffOn ℝ ∞ hh N) {F : X → ℝ}
    (hFeq : ∀ y, F y = hh (Ĉ.edgeBlockProj y)) (w : Ĉ.edgeSource)
    (hwN : Ĉ.edgeBlockProj w.1 ∈ N) (hFne : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F w.1 ≠ 0) :
    let _ := A.edgeChartedSpace1
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => hh (Ĉ.edgeValB cc)) (Ĉ.edgeProj w) ≠ 0 := by
  intro _
  obtain ⟨-, hFcomp⟩ := Ĉ.edge_descended_mfderiv A hN hhN hFeq w hwN
  intro h0
  apply hFne
  rw [hFcomp, h0, ContinuousLinearMap.zero_comp]
  rfl

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

section ZeroEndpoint

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem edge_zero_face_local_smooth_defining_function
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ : SmoothCompactOneDomain C.slimBs)
    {c₀ : C.edgeBaseOpens} (k : P.zero.finite_centres.toFinset)
    (hk : ∀ x : C.edgeSource, C.edgeProj x = c₀ → C.edgeHeight x ≤ 4 * Δ →
      (x : X) ∈ frontier (zspDomain P.toLocalChartFamily P.zero k C.toChain.E) ∧
        C.slimMap x.1 ∉ K₃.carrier) :
    let _ := A.edgeChartedSpace1
    ∃ N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      C.edgeValB c₀ ∈ N ∧
      ContDiffOn ℝ ∞ (zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k) N ∧
      (∀ y : X, C.edgeBlockProj y ∈ N → (y ∈ edgeCarrier C K₃ ↔
        0 ≤ zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
          (C.edgeBlockProj y))) ∧
      (∀ cc : C.edgeBaseOpens, C.edgeValB cc ∈ N → (cc ∈ edgeC2 C K₃ ↔
        0 ≤ zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
          (C.edgeValB cc))) ∧
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun cc => zspBaseFun
        P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k (C.edgeValB cc)) c₀ ≠ 0 := by
  intro _
  have hne : ∀ cc : C.edgeBaseOpens, ∃ w : C.edgeSource, C.edgeProj w = cc ∧
      C.edgeHeight w ≤ 4 * Δ := fun cc => by
    obtain ⟨φ, hφ, hr⟩ := C.toStageChainWithPlanes.edgeProj_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc
      hγc1 hβc1 cc
    obtain ⟨-, y, hy⟩ := isPreconnected_range_closedCell hφ.isEmbedding.continuous
    rw [hr] at hy
    obtain ⟨w, ⟨hw1, hw2⟩, -⟩ := hy
    exact ⟨w, hw1, hw2⟩
  have hw := hne c₀
  obtain ⟨w, hwc, hwT⟩ := hw
  have hwk := hk w hwc hwT
  obtain ⟨hq, hK⟩ := hwk
  have hD := C.toStageChainWithPlanes.edge_zero_face_descent2 hεr K₃.isCompact_carrier.isClosed k hq hK
  obtain ⟨N, hNo, hqN, hhN, hdef, hdF, hdFne⟩ := hD
  have hvx : C.edgeValB c₀ = C.edgeBlockProj w.1 := by
    rw [← hwc]
    exact C.toStageChainWithPlanes.edgeValB_edgeProj w
  have hcN : C.edgeValB c₀ ∈ N := by
    rw [hvx]
    exact hqN
  refine ⟨N, hNo, hcN, hhN, hdef, fun cc hcc => ?_, ?_⟩
  · constructor
    · rintro ⟨x, ⟨hxM, -⟩, rfl⟩
      have hx : C.edgeBlockProj x.1 ∈ N := by
        rw [← C.toStageChainWithPlanes.edgeValB_edgeProj x]
        exact hcc
      exact (hdef x.1 hx).1 hxM
    · intro h0
      obtain ⟨w', hw'c, hw'T⟩ := hne cc
      have hx : C.edgeBlockProj w'.1 ∈ N := by
        rw [← C.toStageChainWithPlanes.edgeValB_edgeProj w', hw'c]
        exact hcc
      have h1 : C.edgeValB (C.edgeProj w') = C.edgeBlockProj w'.1 :=
        C.toStageChainWithPlanes.edgeValB_edgeProj w'
      rw [hw'c] at h1
      have h2 : 0 ≤ zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
          (C.edgeBlockProj w'.1) := h1 ▸ h0
      exact ⟨w', ⟨(hdef w'.1 hx).2 h2, hw'T⟩, hw'c⟩
  · have hwN : C.edgeBlockProj w.1 ∈ N := hvx ▸ hcN
    rw [← hwc]
    exact C.toStageChainWithPlanes.descended_mfderiv_ne_zero A hNo hhN
      (F := C.toStageChainWithPlanes.zeroBaseComp k) (fun _ => rfl) w hwN hdFne

end ZeroEndpoint

end StageChainWithAdjustmentBound


end EdgeZeroFaceLocalDefiningFunction

end DifferentialGeometry.Geometry.Collapse
