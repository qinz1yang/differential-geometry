module

public import DifferentialGeometry.Geometry.Fibration.EdgeRankTwoSubmersion
public import DifferentialGeometry.Topology.Manifold.Submersion.Descent

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem eq_zero_of_mem_frontier_of_descended {Y B : Type*} [TopologicalSpace Y]
    [TopologicalSpace B] {pr : Y → B} (hpr : Continuous pr) {M₂ : Set Y} {N : Set B}
    (hN : IsOpen N) {hh : B → ℝ} (hhc : ContinuousOn hh N)
    (hdef : ∀ y, pr y ∈ N → (y ∈ M₂ ↔ 0 ≤ hh (pr y))) {y : Y} (hy : y ∈ frontier M₂)
    (hyM : y ∈ M₂) (hyN : pr y ∈ N) : hh (pr y) = 0 := by
  refine le_antisymm ?_ ((hdef y hyN).mp hyM)
  by_contra hpos
  push Not at hpos
  have hO : IsOpen (pr ⁻¹' (N ∩ hh ⁻¹' Ioi 0)) :=
    (hhc.isOpen_inter_preimage hN isOpen_Ioi).preimage hpr
  have hsub : pr ⁻¹' (N ∩ hh ⁻¹' Ioi 0) ⊆ M₂ := fun z hz => (hdef z hz.1).mpr (le_of_lt hz.2)
  exact hy.2 (mem_interior.mpr ⟨_, hsub, hO, ⟨hyN, hpos⟩⟩)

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
    X → BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) := fun y =>
  (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E y)

def edgeValB (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) :
    Ĉ.edgeBaseOpens → BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) :=
  fun cc => ((cc : Ĉ.toChain.finalBase 1) :
    BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))

theorem edgeValB_edgeProj (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (z : Ĉ.edgeSource) :
    Ĉ.edgeValB (Ĉ.edgeProj z) = Ĉ.edgeBlockProj z.1 := rfl

theorem continuous_edgeBlockProj (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) :
    Continuous Ĉ.edgeBlockProj :=
  (gafStageQ L.toLocalChartFamily L.zero 1).starProjection.continuous.comp
    Ĉ.toChain.stage_smooth.2.2.continuous

theorem contMDiff_edgeBlockProj (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)) ∞
      Ĉ.edgeBlockProj := A.proj.contMDiff_stageProjection 1

theorem contMDiff_edgeValB (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) :
    let _ := A.edgeChartedSpace1
    ContMDiff (𝓡 1) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)) ∞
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
    {N : Set (BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))} (hN : IsOpen N)
    {hh : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) → ℝ}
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

theorem mem_closure_neg_of_mfderiv_ne_zero {EX HX : Type*} [NormedAddCommGroup EX]
    [NormedSpace ℝ EX] [TopologicalSpace HX] {I : ModelWithCorners ℝ EX HX} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace HX M] {f : M → ℝ} {x : M}
    (hf : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (h0 : f x = 0) : x ∈ closure {y | f y < 0} := by
  have hne : mfderiv I 𝓘(ℝ, ℝ) (-f) x ≠ 0 := by
    rw [mfderiv_neg]
    exact neg_ne_zero.mpr hf
  have h := mem_closure_pos_of_mfderiv_ne_zero (I := I) hne
  refine closure_mono (fun y hy => ?_) h
  change (-f) x < (-f) y at hy
  change f y < 0
  simpa only [Pi.neg_apply, h0, neg_zero, neg_pos] using hy

theorem edge_regular_face_base (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) (M₂ : Set X)
    {N : Set (BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))} (hN : IsOpen N)
    {hh : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) → ℝ}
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
  have hcl := mem_closure_neg_of_mfderiv_ne_zero (I := 𝓡 1) hdb (by
    rw [Ĉ.edgeValB_edgeProj x₁]
    exact hzero)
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
    {N : Set (BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))} (hN : IsOpen N)
    {hh : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) → ℝ}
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
  have hcl := mem_closure_neg_of_mfderiv_ne_zero (I := 𝓘(ℝ, E3)) hFne' hzF
  have hO : IsOpen (Ĉ.edgeBlockProj ⁻¹' N) := hN.preimage Ĉ.continuous_edgeBlockProj
  refine closure_mono ?_ (hO.closure_inter ⟨hcl, hzN⟩)
  rintro y ⟨hy1, hyN⟩ hyM
  have h1 := (hdef y hyN).mp hyM
  rw [← hFeq y] at h1
  have h2 : F y < 0 := hy1
  exact (not_le_of_gt h2) h1

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
