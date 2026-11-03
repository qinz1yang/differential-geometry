module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimOnlyCutGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialCircleRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusCores
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusEdgeCell

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance edgeBaseCarrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance edgeBase_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

theorem rank_two_restrict {W : CompactCarrier.{0}} (E : EdgeHeightSubmersion W)
    (V : TopologicalSpace.Opens E.Base) (x : E.restrictParent V)
    (h : Surjective fun v : TangentSpace W.model (E.restrictIncl V x : W.Carrier) =>
      (mfderiv W.model (𝓡 1) E.proj (E.restrictIncl V x) v,
        mfderiv W.model 𝓘(ℝ, ℝ) E.height (E.restrictIncl V x) v)) :
    Surjective fun v : TangentSpace W.model (x : W.Carrier) =>
      (mfderiv W.model (𝓡 1) (E.restrictProj V) x v,
        mfderiv W.model 𝓘(ℝ, ℝ)
          (fun y : E.restrictParent V => E.height (E.restrictIncl V y)) x v) := by
  intro p
  obtain ⟨v, hv⟩ := h p
  refine ⟨v, ?_⟩
  have hid : mfderiv W.model W.model (E.restrictIncl V) x = ContinuousLinearMap.id ℝ _ :=
    DifferentialGeometry.mfderiv_opens_incl (E.restrictParent_le V) x
  have hinc : MDifferentiableAt W.model W.model (E.restrictIncl V) x :=
    ((contMDiff_inclusion (n := ∞) (E.restrictParent_le V)).mdifferentiableAt (by simp))
  have h1 := DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (I := W.model) (J := 𝓡 1) V
    (E.restrictProj V) x
  have h1' : mfderiv W.model (𝓡 1) (Subtype.val ∘ E.restrictProj V) x =
      (mfderiv W.model (𝓡 1) E.proj (E.restrictIncl V x)).comp
        (mfderiv W.model W.model (E.restrictIncl V) x) :=
    mfderiv_comp x (E.proj_smooth.mdifferentiableAt (by simp)) hinc
  have h2 : mfderiv W.model 𝓘(ℝ, ℝ) (E.height ∘ E.restrictIncl V) x =
      (mfderiv W.model 𝓘(ℝ, ℝ) E.height (E.restrictIncl V x)).comp
        (mfderiv W.model W.model (E.restrictIncl V) x) :=
    mfderiv_comp x (E.height_smooth.mdifferentiableAt (by simp)) hinc
  rw [hid] at h1' h2
  refine Prod.ext ?_ ?_
  · have h3 := congrArg (fun L => L v) (h1.symm.trans h1')
    exact h3.trans (congrArg Prod.fst hv)
  · have h3 := congrArg (fun L => L v) h2
    exact h3.trans (congrArg Prod.snd hv)

def edgeCoordinateLinearEquiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => v 0
      invFun := fun t => EuclideanSpace.single (0 : Fin 1) t
      map_add' := by intro v w; rfl
      map_smul' := by intro c v; rfl
      left_inv := by
        intro v
        ext i
        fin_cases i
        simp
      right_inv := by
        intro t
        simp }

theorem e1_apply (v : EuclideanSpace ℝ (Fin 1)) : edgeCoordinateLinearEquiv v = v 0 := rfl

def coordHomeo : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))) ≃ₜ ℝ :=
  (openDiffeomorphOfForall (I := 𝓡 1) (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))
    (fun _ => trivial)).toHomeomorph.trans edgeCoordinateLinearEquiv.toHomeomorph

theorem coordHomeo_apply (c : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))) :
    coordHomeo c = c.val 0 := rfl

def edgeC2 : Set (EuclideanSpace ℝ (Fin 1)) := {v | 0 ≤ v 0 ∧ v 0 ≤ 1}

theorem cbase_eq :
    (Subtype.val ⁻¹' edgeC2 : Set (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))) =
      coordHomeo ⁻¹' Icc (0 : ℝ) 1 := rfl

theorem cbase_compact :
    IsCompact (Subtype.val ⁻¹' edgeC2 :
      Set (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))) := by
  rw [cbase_eq]
  exact coordHomeo.isCompact_preimage.mpr isCompact_Icc

theorem frontier_cbase :
    frontier (Subtype.val ⁻¹' edgeC2 :
      Set (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))) =
      {c | c.val 0 = 0 ∨ c.val 0 = 1} := by
  rw [cbase_eq, ← coordHomeo.preimage_frontier, frontier_Icc zero_le_one]
  rfl

abbrev Base1 : Type := (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))

theorem hasFDerivAt_coord (a b : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) => b + a * w 0)
      (a • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) v :=
  (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt).const_mul
    a).const_add b

theorem contMDiff_coord (a b : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun c : Base1 => b + a * c.val 0) := by
  have h : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 1) => b + a * w 0) :=
    contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff)
  exact h.contMDiff.comp contMDiff_subtype_val

theorem mfderiv_coord_ne_zero {a : ℝ} (b : ℝ) (ha : a ≠ 0) (c : Base1) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun c' : Base1 => b + a * c'.val 0) c ≠ 0 := by
  rw [DifferentialGeometry.mfderiv_restrict_open (I := 𝓡 1) (J := 𝓘(ℝ, ℝ))
    (fun w : EuclideanSpace ℝ (Fin 1) => b + a * w 0)
    (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))) c, mfderiv_eq_fderiv,
    (hasFDerivAt_coord a b c.val).fderiv]
  intro h
  have h1 := congrArg (fun L => L (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) h
  have h2 : a * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) (0 : Fin 1)) = 0 := h1
  have h3 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) (0 : Fin 1)) = 1 := by simp
  rw [h3, mul_one] at h2
  exact ha h2

theorem cbase_domain : ∀ c ∈ frontier (Subtype.val ⁻¹' edgeC2 : Set Base1),
    ∃ U : TopologicalSpace.Opens Base1, c ∈ U ∧
      ∃ φ : Base1 → ℝ, ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧
        mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧
        (Subtype.val ⁻¹' edgeC2 : Set Base1) ∩ U = {c' | c' ∈ U ∧ 0 ≤ φ c'} := by
  intro c hc
  rw [frontier_cbase] at hc
  rcases hc with h0 | h1
  · refine ⟨⟨{c' | c'.val 0 < 1 / 2}, isOpen_lt
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)
      continuous_const⟩, ?_, fun c' => 0 + 1 * c'.val 0, (contMDiff_coord 1 0).contMDiffOn,
      ?_, mfderiv_coord_ne_zero 0 one_ne_zero c, ?_⟩
    · change c.val 0 < 1 / 2
      rw [h0]
      norm_num
    · simp [h0]
    · ext c'
      constructor
      · rintro ⟨⟨ha, hb⟩, hU⟩
        exact ⟨hU, by linarith [ha]⟩
      · rintro ⟨hU, hφ⟩
        have hU' : c'.val 0 < 1 / 2 := hU
        exact ⟨⟨by linarith, by linarith⟩, hU⟩
  · refine ⟨⟨{c' | 1 / 2 < c'.val 0}, isOpen_lt continuous_const
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)⟩, ?_,
      fun c' => 1 + (-1) * c'.val 0, (contMDiff_coord (-1) 1).contMDiffOn,
      ?_, mfderiv_coord_ne_zero 1 (by norm_num) c, ?_⟩
    · change 1 / 2 < c.val 0
      rw [h1]
      norm_num
    · simp [h1]
    · ext c'
      constructor
      · rintro ⟨⟨ha, hb⟩, hU⟩
        have hU' : 1 / 2 < c'.val 0 := hU
        exact ⟨hU, by linarith⟩
      · rintro ⟨hU, hφ⟩
        have hU' : 1 / 2 < c'.val 0 := hU
        exact ⟨⟨by linarith, by linarith⟩, hU⟩

def circleStage : SmoothSubmersion Wc 2 where
  Base := RadialBand.radialCircleBundle.Base
  parent := RadialBand.radialCircleBundle.domain
  parent_interior := RadialBand.radialCircleBundle.domain_interior
  proj := RadialBand.radialCircleBundle.proj
  proj_smooth := RadialBand.radialCircleBundle.proj_smooth
  proj_submersion := RadialBand.radialCircleBundle.proj_submersion

def stageGeometry (Z : ZeroDomains Wc) : SmoothDecompositionGeometry Wc RadialBand.boundary where
  zero := Z
  cusp := RadialBand.radialCuspCores
  slim := SlimSubmersion.empty Wc
  edge := edgeStage
  circle := circleStage

def qOfBase (b : circleStage.Base) : ℂ := modelPlaneComplex b.val.val

def circleC1 : Set circleStage.Base :=
  {b | 5 / 8 ≤ ‖qOfBase b‖ ^ 2 ∧ ‖qOfBase b‖ ^ 2 ≤ 15 / 16 ∧ (qOfBase b).re ≤ 4 / 5}

theorem edgeC2_nonempty : edgeC2 ≠ ∅ := by
  intro h
  have : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) ∈ edgeC2 := by simp [edgeC2]
  rw [h] at this
  exact this

theorem slimReq : (SlimSubmersion.empty Wc).slabImage ∪ (SlimSubmersion.empty Wc).facePoints ⊆
    interior (∅ : Set (SlimSubmersion.empty Wc).Base) := by
  change (∅ : Set PEmpty.{1}) ∪ ∅ ⊆ interior ∅
  simp

def cutChoice (Z : ZeroDomains Wc) : CutChoice (stageGeometry Z) where
  K₃ := ∅
  D₃ := ∅
  C₂ := edgeC2
  C₁ := circleC1
  edgeBaseOpen := ⊤
  circleBaseOpen := ⊤
  K₃_compact := isCompact_empty
  D₃_compact := isCompact_empty
  D₃_eq := (empty_inter _).symm
  K₃_req := slimReq
  K₃_faces := by
    change Disjoint (frontier (∅ : Set PEmpty.{1})) (∅ : Set PEmpty.{1})
    simp
  C₂_sub := fun _ _ => trivial
  C₁_sub := fun _ _ => trivial
  edgeBaseOpen_empty := fun h => absurd h edgeC2_nonempty

theorem edgeFacts_proper (Z : ZeroDomains Wc)
    (K : Set (cutChoice Z).edgeBaseOpen) (hK : IsCompact K) :
    IsCompact (Subtype.val '' {x : (cutChoice Z).edgeSource |
      (stageGeometry Z).edge.restrictProj (cutChoice Z).edgeBaseOpen x ∈ K ∧
        (cutChoice Z).edgeHeight x ≤ (stageGeometry Z).edge.level}) := by
  have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
  convert edgeProper _ hK' using 1
  ext y
  constructor
  · rintro ⟨x, ⟨hk, hh⟩, rfl⟩
    exact ⟨(stageGeometry Z).edge.restrictParent_le _ x.2, ⟨_, hk, rfl⟩, hh⟩
  · rintro ⟨hy, ⟨k, hk, hkv⟩, hh⟩
    refine ⟨⟨y, (stageGeometry Z).edge.mem_restrictParent_of hy trivial⟩, ⟨?_, hh⟩, rfl⟩
    have : (stageGeometry Z).edge.restrictProj (cutChoice Z).edgeBaseOpen
        ⟨y, (stageGeometry Z).edge.mem_restrictParent_of hy trivial⟩ = k :=
      Subtype.ext hkv.symm
    rw [this]
    exact hk

theorem edgeFacts_fibre (Z : ZeroDomains Wc) (c : (cutChoice Z).edgeBaseOpen) :
    ∃ φ : ClosedCell 2 → Wc.Carrier, IsSmoothEmbedding (𝓡∂ 2) Wc.model ∞ φ ∧
      range φ = Subtype.val '' {x : (cutChoice Z).edgeSource |
        (stageGeometry Z).edge.restrictProj (cutChoice Z).edgeBaseOpen x = c ∧
          (cutChoice Z).edgeHeight x ≤ (stageGeometry Z).edge.level} := by
  let v : EuclideanSpace ℝ (Fin 1) := c.val
  refine ⟨fun w => edgeToW (cellPt w (v 0)), edgeSlice_embedding (v 0), ?_⟩
  rw [range_edgeSlice]
  ext y
  constructor
  · rintro ⟨hy, ht, h1⟩
    refine ⟨⟨y, (stageGeometry Z).edge.mem_restrictParent_of hy trivial⟩, ⟨?_, h1⟩, rfl⟩
    apply Subtype.ext
    change edgeProj ⟨y, hy⟩ = v
    rw [edgeProj_eq_single hy, ht]
    ext i
    fin_cases i
    simp
  · rintro ⟨x, ⟨hc, hh⟩, rfl⟩
    have hy : x.val ∈ edgeParent := (stageGeometry Z).edge.restrictParent_le _ x.2
    refine ⟨hy, ?_, hh⟩
    have h0 : (edgeProj ⟨x.val, hy⟩) 0 = v 0 :=
      congrArg (fun k => (k.val : EuclideanSpace ℝ (Fin 1)) 0) hc
    rw [edgeProj_val] at h0
    exact h0

theorem edgeFacts (Z : ZeroDomains Wc) :
    EdgeCutFacts (stageGeometry Z) (cutChoice Z) where
  rank_two x hx := rank_two_restrict edgeStage ⊤ x (edgeRank_two _ hx)
  proper := edgeFacts_proper Z
  fibre_disk := edgeFacts_fibre Z
  cbase_compact := cbase_compact
  cbase_domain := cbase_domain

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus
