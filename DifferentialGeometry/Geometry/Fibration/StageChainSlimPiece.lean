module

public import DifferentialGeometry.Geometry.Fibration.StageChainSlimZeroFaces
public import DifferentialGeometry.Topology.Manifold.OneManifold.CompactOneManifoldChoice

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
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

def StageChainWithPlanes.slimPiece
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (Kb : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) : Set X :=
  C.slimMap ⁻¹' (Kb ∩ C.slimC3)

namespace StageChainWithAdjustmentBound

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

private theorem slimPiece_topological_spec_ZSP35
    {A B : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [T2Space B] {I : Type*}
    (f : A → B) (Z : Set A) (U D F Kb : Set B) (faces : I → Set A)
    (hf : Continuous f) (hUo : IsOpen (f ⁻¹' U))
    (hrelOpen : ∀ {W : Set A}, W ⊆ f ⁻¹' U → IsOpen W →
      ∃ O, IsOpen O ∧ O ∩ U = f '' W)
    (hsat : (interior Z)ᶜ ∩ f ⁻¹' U = f ⁻¹' U ∩ f ⁻¹' D)
    (hDU : D ⊆ U) (hDimage : D ⊆ range f)
    (hfront : frontier Z = ⋃ k, faces k)
    (hfacePoints : ∀ k x, x ∈ faces k → f x ∈ U → f x ∈ F)
    (hfibre : ∀ k x, x ∈ faces k → f x ∈ U → f ⁻¹' {f x} = faces k)
    (hKc : IsCompact Kb) (hKB : Kb ⊆ U)
    (hFK : F ⊆ Subtype.val '' interior (Subtype.val ⁻¹' Kb : Set U))
    (hDreg : Kb ∩ D ⊆ closure (Subtype.val '' interior
      (Subtype.val ⁻¹' (Kb ∩ D) : Set U))) :
    f ⁻¹' (Kb ∩ D) = (interior Z)ᶜ ∩ f ⁻¹' Kb ∧
    IsCompact (f ⁻¹' (Kb ∩ D)) ∧
    closure (interior (f ⁻¹' (Kb ∩ D))) = f ⁻¹' (Kb ∩ D) ∧
    f '' (f ⁻¹' (Kb ∩ D)) = Kb ∩ D ∧
    f ⁻¹' (Kb ∩ D) ∩ frontier (interior Z)ᶜ ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' (f ⁻¹' (Kb ∩ D)) :
        Set ↥(interior Z)ᶜ) ∧
    f ⁻¹' (Kb ∩ D) ∩ frontier Z =
      ⋃ k ∈ {k : I | (faces k ∩ f ⁻¹' (Kb ∩ D)).Nonempty}, faces k ∧
    (let M₁ : Set A := (interior Z)ᶜ
     let M₂ : Set A := M₁ \ Subtype.val '' interior
       (Subtype.val ⁻¹' (f ⁻¹' (Kb ∩ D)) : Set M₁)
     IsCompact M₂ ∧ Z ∪ f ⁻¹' (Kb ∩ D) ∪ M₂ = univ ∧
      frontier M₂ = (frontier M₁ \ f ⁻¹' (Kb ∩ D)) ∪
        (frontier (f ⁻¹' (Kb ∩ D)) \ frontier M₁) ∧
      Disjoint (frontier M₁ \ f ⁻¹' (Kb ∩ D))
        (frontier (f ⁻¹' (Kb ∩ D)) \ frontier M₁) ∧
      f ⁻¹' (Kb ∩ D) ∩ M₂ = frontier (f ⁻¹' (Kb ∩ D)) \ frontier M₁ ∧
      Disjoint (interior Z) (interior (f ⁻¹' (Kb ∩ D))) ∧
      Disjoint (interior (f ⁻¹' (Kb ∩ D))) (interior M₂) ∧
      Disjoint (interior Z) (interior M₂)) := by
  have hSeq : f ⁻¹' (Kb ∩ D) = (interior Z)ᶜ ∩ f ⁻¹' Kb := by
    ext y
    constructor
    · rintro ⟨hyK, hyD⟩
      have hy : y ∈ f ⁻¹' U ∩ f ⁻¹' D := ⟨hDU hyD, hyD⟩
      rw [← hsat] at hy
      exact ⟨hy.1, hyK⟩
    · rintro ⟨hyM, hyK⟩
      have hy : y ∈ (interior Z)ᶜ ∩ f ⁻¹' U := ⟨hyM, hKB hyK⟩
      rw [hsat] at hy
      exact ⟨hyK, hy.2⟩
  have hSM : f ⁻¹' (Kb ∩ D) ⊆ (interior Z)ᶜ := by
    rw [hSeq]
    exact inter_subset_left
  have hScl : IsClosed (f ⁻¹' (Kb ∩ D)) := by
    rw [hSeq]
    exact isOpen_interior.isClosed_compl.inter (hKc.isClosed.preimage hf)
  have hSc : IsCompact (f ⁻¹' (Kb ∩ D)) := hScl.isCompact
  have hSreg : f ⁻¹' (Kb ∩ D) ⊆ closure (interior (f ⁻¹' (Kb ∩ D))) := by
    intro x hx
    rw [_root_.mem_closure_iff]
    intro N hN hxN
    have hxU : f x ∈ U := hDU hx.2
    obtain ⟨O, hO, hOB⟩ := hrelOpen
      (W := N ∩ f ⁻¹' U) inter_subset_right (hN.inter hUo)
    have hxO : f x ∈ O ∩ U := by
      rw [hOB]
      exact ⟨x, ⟨hxN, hxU⟩, rfl⟩
    obtain ⟨w', hw'O, hw'I⟩ := _root_.mem_closure_iff.mp (hDreg hx) O hO hxO.1
    obtain ⟨hw'U, O', hO', hw'O', hO'D⟩ :=
      DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp hw'I
    have hw' : w' ∈ O ∩ U := ⟨hw'O, hw'U⟩
    rw [hOB] at hw'
    obtain ⟨y, ⟨hyN, hyU⟩, rfl⟩ := hw'
    refine ⟨y, hyN, ?_⟩
    rw [mem_interior]
    exact ⟨f ⁻¹' U ∩ f ⁻¹' O', fun z hz => hO'D ⟨hz.2, hz.1⟩,
      hUo.inter (hO'.preimage hf), hyU, hw'O'⟩
  have hreg : closure (interior (f ⁻¹' (Kb ∩ D))) = f ⁻¹' (Kb ∩ D) :=
    Subset.antisymm (closure_minimal interior_subset hScl) hSreg
  have hfrM : frontier (interior Z)ᶜ ⊆ frontier Z := by
    rw [frontier_compl]
    exact frontier_interior_subset
  have hcollar : f ⁻¹' (Kb ∩ D) ∩ frontier (interior Z)ᶜ ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' (f ⁻¹' (Kb ∩ D)) :
        Set ↥(interior Z)ᶜ) := by
    rintro x ⟨hxS, hxF⟩
    have hxZ := hfrM hxF
    rw [hfront] at hxZ
    obtain ⟨k, hk⟩ := mem_iUnion.mp hxZ
    have hxU : f x ∈ U := hDU hxS.2
    obtain ⟨-, O, hO, hxO, hOK⟩ :=
      DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp
        (hFK (hfacePoints k x hk hxU))
    refine DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mpr
      ⟨hSM hxS, f ⁻¹' U ∩ f ⁻¹' O, hUo.inter (hO.preimage hf),
        ⟨hxU, hxO⟩, fun y hy => ?_⟩
    rw [hSeq]
    exact ⟨hy.2, hOK ⟨hy.1.2, hy.1.1⟩⟩
  have himg : f '' (f ⁻¹' (Kb ∩ D)) = Kb ∩ D := by
    refine Subset.antisymm (image_preimage_subset _ _) ?_
    rintro w ⟨hwK, hwD⟩
    obtain ⟨p, hpw⟩ := hDimage hwD
    refine ⟨p, ?_, hpw⟩
    change f p ∈ Kb ∩ D
    rw [hpw]
    exact ⟨hwK, hwD⟩
  have hfaces : f ⁻¹' (Kb ∩ D) ∩ frontier Z =
      ⋃ k ∈ {k : I | (faces k ∩ f ⁻¹' (Kb ∩ D)).Nonempty}, faces k := by
    ext x
    constructor
    · rintro ⟨hxS, hxZ⟩
      rw [hfront] at hxZ
      obtain ⟨k, hk⟩ := mem_iUnion.mp hxZ
      exact mem_iUnion₂.mpr ⟨k, ⟨x, hk, hxS⟩, hk⟩
    · intro hx
      obtain ⟨k, ⟨p, hpF, hpS⟩, hxk⟩ := mem_iUnion₂.mp hx
      have hpU : f p ∈ U := hDU hpS.2
      have hxp : f x = f p := by
        have : x ∈ f ⁻¹' {f p} := by
          rw [hfibre k p hpF hpU]
          exact hxk
        exact this
      refine ⟨?_, ?_⟩
      · change f x ∈ Kb ∩ D
        rw [hxp]
        exact hpS
      · rw [hfront]
        exact mem_iUnion.mpr ⟨k, hxk⟩
  obtain ⟨-, hcov, hfr2, hdisj, hshared, hd1, hd2, hd3⟩ :=
    DifferentialGeometry.Topology.relative_interior_removal Z (f ⁻¹' (Kb ∩ D))
      hSM hreg hcollar
  exact ⟨hSeq, hSc, hreg, himg, hcollar, hfaces,
    DifferentialGeometry.Topology.isCompact_relative_interior_removal _ _,
    hcov, hfr2, hdisj, hshared, hd1, hd2, hd3⟩

theorem slimPiece_spec
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) {Kb : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))}
    (hKc : IsCompact Kb) (hKB : Kb ⊆ C.slimBs)
    (hFK : C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' Kb : Set C.slimBs))
    (hDreg : Kb ∩ C.slimC3 ⊆ closure (Subtype.val '' interior
      (Subtype.val ⁻¹' (Kb ∩ C.slimC3) : Set C.slimBs))) :
    C.slimPiece Kb = (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' Kb ∧
    IsCompact (C.slimPiece Kb) ∧
    closure (interior (C.slimPiece Kb)) = C.slimPiece Kb ∧
    C.slimMap '' C.slimPiece Kb = Kb ∩ C.slimC3 ∧
    C.slimPiece Kb ∩ frontier (interior C.zeroUnion)ᶜ ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' C.slimPiece Kb :
        Set ↥(interior C.zeroUnion)ᶜ) ∧
    C.slimPiece Kb ∩ frontier C.zeroUnion =
      ⋃ k ∈ {k : P.zero.finite_centres.toFinset |
          (frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∩
            C.slimPiece Kb).Nonempty},
        frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∧
    (let M₁ : Set X := (interior C.zeroUnion)ᶜ
     let M₂ : Set X := M₁ \ Subtype.val '' interior (Subtype.val ⁻¹' C.slimPiece Kb : Set M₁)
     IsCompact M₂ ∧ C.zeroUnion ∪ C.slimPiece Kb ∪ M₂ = univ ∧
      frontier M₂ = (frontier M₁ \ C.slimPiece Kb) ∪
        (frontier (C.slimPiece Kb) \ frontier M₁) ∧
      Disjoint (frontier M₁ \ C.slimPiece Kb)
        (frontier (C.slimPiece Kb) \ frontier M₁) ∧
      C.slimPiece Kb ∩ M₂ = frontier (C.slimPiece Kb) \ frontier M₁ ∧
      Disjoint (interior C.zeroUnion) (interior (C.slimPiece Kb)) ∧
      Disjoint (interior (C.slimPiece Kb)) (interior M₂) ∧
      Disjoint (interior C.zeroUnion) (interior M₂)) := by
  obtain ⟨hsatEq, hC3B, -, -, -⟩ := C.slim_saturated hεr
  have hclk : ∀ k : P.zero.finite_centres.toFinset,
      IsClosed (zspDomain P.toLocalChartFamily P.zero k C.E) := fun k =>
    (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).1.isClosed
  obtain ⟨-, hfrU⟩ := frontier_disjoint_iUnion
    (fun k : P.zero.finite_centres.toFinset => zspDomain P.toLocalChartFamily P.zero k C.E)
    hclk (fun k k' hkk => C.toStageChainWithPlanes.disjoint hεr hkk)
  exact slimPiece_topological_spec_ZSP35 C.slimMap C.zeroUnion
    C.slimBs C.slimC3 C.slimFacePoints Kb
    (fun k : P.zero.finite_centres.toFinset =>
      frontier (zspDomain P.toLocalChartFamily P.zero k C.E))
    C.continuous_slimMap C.isOpen_slimSource
    (fun {W} hW hWo => C.slim_relOpen (W := W) hW hWo) hsatEq hC3B
    (by rintro w ⟨p, -, hpw⟩; exact ⟨p, hpw⟩)
    hfrU
    (fun k x hx hxU => mem_iUnion.mpr ⟨k, x, ⟨hx, hxU⟩, rfl⟩)
    (fun k x hx hxU => C.slim_face_fibre hεr k hx hxU)
    hKc hKB hFK hDreg

theorem exists_slim_piece
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    ∃ K₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs,
      C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
      Disjoint (K₃.carrier \
          Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
        C.slimFacePoints ∧
      IsCompact (K₃.carrier ∩ C.slimC3) ∧
      K₃.carrier ∩ C.slimC3 ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' (K₃.carrier ∩ C.slimC3) : Set C.slimBs)) ∧
      C.slimPiece K₃.carrier =
        (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' K₃.carrier ∧
      IsCompact (C.slimPiece K₃.carrier) ∧
      closure (interior (C.slimPiece K₃.carrier)) = C.slimPiece K₃.carrier ∧
      C.slimMap '' C.slimPiece K₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      slimSlabCover P.toLocalChartAtlas ∩ (interior C.zeroUnion)ᶜ ⊆
        C.slimPiece K₃.carrier ∧
      C.slimPiece K₃.carrier ∩ frontier (interior C.zeroUnion)ᶜ ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' C.slimPiece K₃.carrier :
          Set ↥(interior C.zeroUnion)ᶜ) ∧
      C.slimPiece K₃.carrier ∩ frontier C.zeroUnion =
        ⋃ k ∈ {k : P.zero.finite_centres.toFinset |
            (frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∩
              C.slimPiece K₃.carrier).Nonempty},
          frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∧
      (P.slim.centres = ∅ → C.slimPiece K₃.carrier = ∅) := by
  have hsat := C.slim_saturated hεr
  have hC3B := hsat.2.1
  have hfront := hsat.2.2.2.2
  have hI := C.toChain.slab_image.2.1
  have hFfin := (C.slim_face_points hεr).2
  have hFB : C.slimFacePoints ⊆ C.slimBs := by
    intro w hw
    obtain ⟨k, p, ⟨-, hpU⟩, rfl⟩ := mem_iUnion.mp hw
    exact hpU
  obtain ⟨K₃, hK⟩ := C.slimAtlas.exists_compact_oneManifold_choice
    (hI.union hFfin.isCompact)
    (union_subset C.slimSlabImage_subset_slimBs hFB) hFfin
    (C.slim_regular hεr) (hfront.trans subset_union_right)
  have hKs := hK.1
  have hKF := hK.2.1
  have hKreg := hK.2.2
  have hKc := K₃.isCompact_carrier
  have hKB := K₃.subset_base
  have hspec := C.slimPiece_spec hεr hKc hKB
    (subset_union_right.trans hKs) hKreg
  have hSeq := hspec.1
  have hSc := hspec.2.1
  have hreg := hspec.2.2.1
  have himg := hspec.2.2.2.1
  have hcollar := hspec.2.2.2.2.1
  have hfaces := hspec.2.2.2.2.2.1
  have hDc : IsCompact (K₃.carrier ∩ C.slimC3) := by
    rw [← himg]
    exact hSc.image C.continuous_slimMap
  refine ⟨K₃, hKs, hKF, hDc, hKreg, hSeq, hSc, hreg, himg, ?_, hcollar, hfaces, fun h0 => ?_⟩
  · rintro p ⟨hp, hpM⟩
    rw [hSeq]
    refine ⟨hpM, ?_⟩
    have hw : C.slimMap p ∈ C.toChain.slimSlabImage := ⟨p, hp, rfl⟩
    obtain ⟨hwB, O, -, hwO, hOK⟩ :=
      DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp (hKs (Or.inl hw))
    exact hOK ⟨hwO, hwB⟩
  · refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨i, -⟩ := mem_iUnion.mp (hC3B hp.2).2
    have hi := (Set.Finite.mem_toFinset _).mp i.2
    exact (Set.eq_empty_iff_forall_notMem.mp h0) _ hi

theorem exists_remainder_decomposition
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    ∃ K₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs,
      C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
      Disjoint (K₃.carrier \
          Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
        C.slimFacePoints ∧
      IsCompact (C.slimPiece K₃.carrier) ∧
      closure (interior (C.slimPiece K₃.carrier)) = C.slimPiece K₃.carrier ∧
      (let M₁ : Set X := (interior C.zeroUnion)ᶜ
       let M₂ : Set X := M₁ \ Subtype.val '' interior
         (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set M₁)
       IsCompact M₂ ∧ C.zeroUnion ∪ C.slimPiece K₃.carrier ∪ M₂ = univ ∧
        frontier M₂ = (frontier M₁ \ C.slimPiece K₃.carrier) ∪
          (frontier (C.slimPiece K₃.carrier) \ frontier M₁) ∧
        Disjoint (frontier M₁ \ C.slimPiece K₃.carrier)
          (frontier (C.slimPiece K₃.carrier) \ frontier M₁) ∧
        C.slimPiece K₃.carrier ∩ M₂ =
          frontier (C.slimPiece K₃.carrier) \ frontier M₁ ∧
        Disjoint (interior C.zeroUnion) (interior (C.slimPiece K₃.carrier)) ∧
        Disjoint (interior (C.slimPiece K₃.carrier)) (interior M₂) ∧
        Disjoint (interior C.zeroUnion) (interior M₂)) := by
  obtain ⟨K₃, h04⟩ := C.exists_slim_piece hεr
  have hspec := C.slimPiece_spec hεr K₃.isCompact_carrier
    K₃.subset_base (subset_union_right.trans h04.1) h04.2.2.2.1
  exact ⟨K₃, h04.1, h04.2.1, h04.2.2.2.2.2.1, h04.2.2.2.2.2.2.1,
    hspec.2.2.2.2.2.2⟩

end StageChainWithAdjustmentBound

theorem exists_compact_slim_piece_and_remainder {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    ∃ K₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs,
      C.toChain.slimSlabImage ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
      IsCompact (C.slimPiece K₃.carrier) ∧
      IsCompact ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
        (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)) ∧
      C.zeroUnion ∪ C.slimPiece K₃.carrier ∪
        ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)) =
        univ := by
  obtain ⟨K₃, h05⟩ := C.exists_remainder_decomposition hεr
  exact ⟨K₃, subset_union_left.trans h05.1, h05.2.2.1,
    h05.2.2.2.2.1, h05.2.2.2.2.2.1⟩

end DifferentialGeometry.Geometry.Collapse
