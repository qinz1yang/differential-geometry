module

public import DifferentialGeometry.Geometry.Fibration.StageChainSlimFibres
public import DifferentialGeometry.Geometry.Fibration.StageChainConnectedFibres
public import DifferentialGeometry.Geometry.Fibration.StageChainSlimImage
public import DifferentialGeometry.Topology.Manifold.OneManifold.GraphAtlas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

def slimBs (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  C.toChain.finalBase 2 ∩ slimRatio P.toLocalChartAtlas

def slimParam (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (j : P.slim.finite_centres.toFinset) :
    ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  Classical.choose (C.toChain.finalBase_slim_chart C.rough j)

theorem slimParam_spec (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset) :
    ContDiffOn ℝ ∞ (C.slimParam j) (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
      (∀ b ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)),
        C.slimParam j b ∈ C.toChain.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (C.slimParam j b) = b) ∧
      ∀ y ∈ C.toChain.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ),
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) y ∈
            ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
          C.slimParam j
            (((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) y) =
            y :=
  Classical.choose_spec (C.toChain.finalBase_slim_chart C.rough j)

def slimAtlas (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    DifferentialGeometry.Topology.GraphAtlas1 (P.slim.finite_centres.toFinset)
      C.slimBs where
  coord j := (ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)
  param j := C.slimParam j
  dom j := ball 0 (11 / 2 * (10 ^ 5 * Δ)) ∩
    C.slimParam j ⁻¹' slimRatio P.toLocalChartAtlas
  isOpen_dom j := (C.slimParam_spec j).1.continuousOn.isOpen_inter_preimage isOpen_ball
    (isOpen_slimRatio P.toLocalChartAtlas)
  param_smooth j := (C.slimParam_spec j).1.mono inter_subset_left
  coord_param j b hb := ((C.slimParam_spec j).2.1 b hb.1).2
  piece_relOpen j := by
    obtain ⟨hψ, hin, hout⟩ := C.slimParam_spec j
    obtain ⟨-, h2⟩ := open_piece_of_chart _ _ (ρ j.1) (10 ^ 5 * Δ) (C.slimParam j)
      (C.toChain.finalBase 2) _ (isOpen_slimRatio P.toLocalChartAtlas)
      hψ.continuousOn (fun b hb => (hin b hb).1) hout
    refine ⟨markedCondition
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∩
        slimRatio P.toLocalChartAtlas,
      (isOpen_markedCondition _ _ _ _).inter
        (isOpen_slimRatio P.toLocalChartAtlas), ?_⟩
    rw [← h2, slimBs]
    ext y
    simp only [mem_inter_iff]
    tauto
  cover := by
    ext y
    constructor
    · rintro ⟨hyW, hyR⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (C.toChain.finalBase_slim_cover hyW)
      obtain ⟨hb, hψy⟩ := (C.slimParam_spec j).2.2 y ⟨hyW, hj⟩
      exact mem_iUnion.mpr ⟨j, _, ⟨hb, by rw [mem_preimage, hψy]; exact hyR⟩, hψy⟩
    · intro hy
      obtain ⟨j, b, hb, rfl⟩ := mem_iUnion.mp hy
      exact ⟨((C.slimParam_spec j).2.1 b hb.1).1.1, hb.2⟩

theorem mem_finalBase_of_slimPatch (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ C.toChain.slimPatch j) : w ∈ C.toChain.finalBase 2 :=
  ⟨w, mem_iUnion.mpr ⟨j, hw⟩, rfl⟩

theorem slim_param_coord (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset) {q : X}
    (hq : q ∈ slimChartDomain P.toLocalChartAtlas j) :
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E q) ∈
        C.toChain.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
      C.toChain.slimChartCoord j q ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
      C.slimParam j (C.toChain.slimChartCoord j q) =
        (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E q) := by
  have hV := C.toChain.slim_mem_patch_of_domain5 j hq.1 hq.2
  rw [C.stageMap_two_eq] at hV
  have hWm : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E q) ∈
      C.toChain.finalBase 2 ∩ markedCondition
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) :=
    ⟨C.mem_finalBase_of_slimPatch j hV, hV.2.1, hV.2.2⟩
  obtain ⟨hb, hψ⟩ := (C.slimParam_spec j).2.2 _ hWm
  have hco : ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E q)) =
      C.toChain.slimChartCoord j q :=
    slim_retained_coord_eq (P := P) j _
  rw [hco] at hb hψ
  exact ⟨hWm, hb, hψ⟩

theorem slimSlabImage_subset_slimBs (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    C.toChain.slimSlabImage ⊆ C.slimBs := by
  obtain ⟨-, -, hR, -⟩ := C.toChain.slab_image
  intro w hw
  refine ⟨?_, hR hw⟩
  obtain ⟨p, hp, rfl⟩ := hw
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  have hY : p ∈ slimChartDomain P.toLocalChartAtlas i := by
    have hΔ : 0 < Δ := by
      have hr : 0 < 10 ^ 6 * Δ * ρ i.1 :=
        lt_of_le_of_lt dist_nonneg (mem_ball.mp hi.1)
      have hmul : 0 < 10 ^ 6 * Δ :=
        (mul_pos_iff_of_pos_right (hρ i.1)).mp hr
      nlinarith only [hmul]
    refine ⟨?_, by linarith [hi.2]⟩
    have hb : ball i.1 (1000000 * Δ * ρ i.1) = ball i.1 (10 ^ 6 * Δ * ρ i.1) := by norm_num
    rw [hb]
    exact hi.1
  exact (C.slim_param_coord i hY).1.1

theorem exists_compact_base_cover (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    {F : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))} (hF : F.Finite) :
    ∃ (n : ℕ) (c' : Fin n → P.slim.finite_centres.toFinset) (a b' : Fin n → ℝ),
      (∀ r, a r < b' r ∧ Icc (a r) (b' r) ⊆ C.slimAtlas.dom (c' r) ∧
        C.slimParam (c' r) (a r) ∉ F ∧ C.slimParam (c' r) (b' r) ∉ F) ∧
      IsCompact (⋃ r, C.slimParam (c' r) '' Icc (a r) (b' r)) ∧
      (⋃ r, C.slimParam (c' r) '' Icc (a r) (b' r)) ⊆ C.slimBs ∧
      C.toChain.slimSlabImage ⊆ Subtype.val '' interior
        (Subtype.val ⁻¹' (⋃ r, C.slimParam (c' r) '' Icc (a r) (b' r)) :
          Set C.slimBs) := by
  obtain ⟨-, hI, -⟩ := C.toChain.slab_image
  obtain ⟨n, c', a, b', hab, hK, hKB, hKi, -⟩ :=
    C.slimAtlas.exists_cover_union hI C.slimSlabImage_subset_slimBs hF
      (Dset := ∅) (by simp) (by simp)
  exact ⟨n, c', a, b', hab, hK, hKB, hKi⟩

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem contMDiff_slimCoord (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (j : P.slim.finite_centres.toFinset) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (C.toChain.slimChartCoord j) :=
  (((EuclideanSpace.proj (0 : Fin 2)).comp ((ρ j.1)⁻¹ •
    (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inl j))))).comp (gafStageQ P.toLocalChartFamily P.zero 2).starProjection).contDiff
    |>.comp_contMDiff C.toChain.stage_smooth.2.2

theorem slim_chart_local (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) {p : X}
    (hp : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈
      C.slimBs) :
    ∃ i : P.slim.finite_centres.toFinset, p ∈ slimChartDomain P.toLocalChartAtlas i ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (C.toChain.slimChartCoord i) p) ∧
      ∀ q ∈ slimChartDomain P.toLocalChartAtlas i,
        C.toChain.slimChartCoord i q ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
        C.slimParam i (C.toChain.slimChartCoord i q) =
          (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E q) := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp.2
  obtain ⟨hY, hsurj⟩ := C.toChain.slim_submersion C.c_two_lt i p hi.1 hi.2
  exact ⟨i, hY, hsurj, fun q hq => (C.slim_param_coord i hq).2⟩

theorem isOpen_slimSource (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    IsOpen ((fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      (C.toChain.E p)) ⁻¹' C.slimBs) := by
  have hcont : Continuous
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) :=
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection.continuous.comp
      C.toChain.stage_smooth.2.2.continuous
  refine isOpen_iff_forall_mem_open.mpr fun p hp => ?_
  obtain ⟨i, hY, -, -⟩ := C.slim_chart_local hp
  refine ⟨slimChartDomain P.toLocalChartAtlas i ∩
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) ⁻¹'
        slimRatio P.toLocalChartAtlas, fun q hq => ⟨?_, hq.2⟩,
    (isOpen_slimChartDomain P.toLocalChartAtlas i).inter
      ((isOpen_slimRatio P.toLocalChartAtlas).preimage hcont), hY, hp.2⟩
  exact (C.slim_param_coord i hq.1).1.1

theorem slim_relOpen (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) {W : Set X}
    (hWU : W ⊆ (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      (C.toChain.E p)) ⁻¹' C.slimBs) (hW : IsOpen W) :
    ∃ O : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen O ∧
      O ∩ C.slimBs =
        (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) ''
          W := by
  have hloc : ∀ p ∈ W, ∃ O : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      IsOpen O ∧ (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈ O ∧
      O ∩ C.slimBs ⊆
        (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) ''
          W := by
    intro p hpW
    obtain ⟨i, hY, hsurj, hloc⟩ := C.slim_chart_local (hWU hpW)
    have hmap := DifferentialGeometry.Topology.map_nhds_eq_of_mfderiv_surjective_at
      (((C.contMDiff_slimCoord i) p).of_le (by simp)) hsurj
    have hN : W ∩ slimChartDomain P.toLocalChartAtlas i ∈ 𝓝 p :=
      (hW.inter (isOpen_slimChartDomain P.toLocalChartAtlas i)).mem_nhds ⟨hpW, hY⟩
    have himg : C.toChain.slimChartCoord i '' (W ∩ slimChartDomain P.toLocalChartAtlas i) ∈
        𝓝 (C.toChain.slimChartCoord i p) := by
      rw [← hmap]
      exact image_mem_map hN
    obtain ⟨O', hO'sub, hO', hpO'⟩ := _root_.mem_nhds_iff.mp himg
    have hO'dom : O' ⊆ C.slimAtlas.dom i := by
      intro t ht
      obtain ⟨q, ⟨hqW, hqY⟩, rfl⟩ := hO'sub ht
      obtain ⟨hb, hψ⟩ := hloc q hqY
      refine ⟨hb, ?_⟩
      change C.slimParam i (C.toChain.slimChartCoord i q) ∈
        slimRatio P.toLocalChartAtlas
      rw [hψ]
      exact (hWU hqW).2
    obtain ⟨O, hO, hOB⟩ := C.slimAtlas.image_relOpen hO' hO'dom
    refine ⟨O, hO, ?_, ?_⟩
    · have hmem : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈
          O ∩ C.slimBs := by
        rw [hOB]
        exact ⟨_, hpO', (hloc p hY).2⟩
      exact hmem.1
    · rw [hOB]
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨q, ⟨hqW, hqY⟩, rfl⟩ := hO'sub ht
      exact ⟨q, hqW, ((hloc q hqY).2).symm⟩
  choose! O hO hpO hOsub using hloc
  refine ⟨⋃ p ∈ W, O p, isOpen_biUnion fun p hp => hO p hp, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, hwB⟩
    obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.mp hw
    exact hOsub p hp ⟨hwp, hwB⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mem_iUnion₂.mpr ⟨p, hp, hpO p hp⟩, hWU hp⟩

end StageChainWithAdjustmentBound

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem exists_compact_base_cover_and_open_map
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    {F : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))} (hF : F.Finite) :
    IsOpen ((fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      (C.toChain.E p)) ⁻¹' C.slimBs) ∧
    (∀ W : Set X, W ⊆ (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        (C.toChain.E p)) ⁻¹' C.slimBs → IsOpen W →
      ∃ O : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen O ∧
        O ∩ C.slimBs =
          (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) ''
            W) ∧
    ∃ K' : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      IsCompact K' ∧ K' ⊆ C.slimBs ∧
      C.toChain.slimSlabImage ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K' : Set C.slimBs) := by
  obtain ⟨n, c', a, b', -, hK, hKB, hKi⟩ := C.toStageChainWithPlanes.exists_compact_base_cover hF
  exact ⟨C.isOpen_slimSource, fun W hWU hW => C.slim_relOpen hWU hW, _, hK, hKB, hKi⟩

end Final

end DifferentialGeometry.Geometry.Collapse
