module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSlimFullRow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration.StageChainSlimLoopCircle

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] Collapse.LocalChartAtlas.instMetricN Collapse.LocalChartAtlas.instChartedN
  Collapse.LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : Collapse.LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem _root_.DifferentialGeometry.Geometry.Collapse.StageChainWithAdjustmentBound.slim_loop_preimage_interior
    (C : Collapse.StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hK : 5 ≤ K) (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hSD : C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier) (j : Fin D₃.l) :
    C.slimMap ⁻¹' range (D₃.loop j) ⊆ interior (C.slimPiece K₃.carrier) := by
  obtain ⟨hOo, -⟩ := C.slim_loop_circle hK D₃ j
  refine interior_maximal (fun x hx => ?_) hOo
  rw [hSD]
  refine mem_preimage.mpr ?_
  rw [D₃.carrier_eq]
  exact Or.inr (mem_iUnion.mpr ⟨j, hx⟩)

theorem _root_.DifferentialGeometry.Geometry.Collapse.StageChainWithAdjustmentBound.full_row
    (C : Collapse.StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hK : 5 ≤ K) :
    ∃ K₃ D₃ : SmoothCompactOneDomain C.slimBs,
      D₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
      Disjoint (K₃.carrier \
          Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
        C.slimFacePoints ∧
      D₃.carrier \ Subtype.val '' interior (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
        ((K₃.carrier \
              Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
            Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
          (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
            C.slimFacePoints) ∧
      C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier ∧
      C.slimPiece K₃.carrier =
        (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' K₃.carrier ∧
      IsCompact (C.slimPiece K₃.carrier) ∧
      closure (interior (C.slimPiece K₃.carrier)) = C.slimPiece K₃.carrier ∧
      C.slimMap '' C.slimPiece K₃.carrier = D₃.carrier ∧
      Collapse.slimSlabCover P.toLocalChartAtlas ∩ (interior C.zeroUnion)ᶜ ⊆
        C.slimPiece K₃.carrier ∧
      C.slimPiece K₃.carrier ∩ frontier (interior C.zeroUnion)ᶜ ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' C.slimPiece K₃.carrier :
          Set ↥(interior C.zeroUnion)ᶜ) ∧
      C.slimPiece K₃.carrier ∩ frontier C.zeroUnion =
        C.slimMap ⁻¹' (K₃.carrier ∩ C.slimFacePoints) ∧
      C.slimPiece K₃.carrier ∩ frontier C.zeroUnion =
        ⋃ k ∈ {k : P.zero.finite_centres.toFinset |
            (frontier (Collapse.zspDomain P.toLocalChartFamily P.zero k C.E) ∩
              C.slimPiece K₃.carrier).Nonempty},
          frontier (Collapse.zspDomain P.toLocalChartFamily P.zero k C.E) ∧
      frontier (C.slimPiece K₃.carrier) = C.slimMap ⁻¹' (D₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)) ∧
      (P.slim.centres = ∅ → C.slimPiece K₃.carrier = ∅) ∧
      (∀ k : Fin D₃.m,
        (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion (𝓡 2) ClosureSphere.{0}
            (D₃.arc k 0),
          Nonempty (WholeSurfaceIntervalProduct C.slimSubmersion (D₃.toRegularEmbeddedArc k) F₀)) ∨
        (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion torusModel Torus
            (D₃.arc k 0),
          Nonempty (WholeSurfaceIntervalProduct C.slimSubmersion (D₃.toRegularEmbeddedArc k) F₀))) ∧
      (∀ k : Fin D₃.m, ∀ y ∈ ({D₃.arc k 0, D₃.arc k 1} :
          Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : Collapse.GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))),
        (y ∈ C.slimFacePoints ∧
            y ∈ Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
            C.slimMap ⁻¹' {y} ⊆ C.slimPiece K₃.carrier ∩ frontier C.zeroUnion) ∨
          (y ∈ K₃.carrier \
              Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
            y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ∧
            C.slimMap ⁻¹' {y} ⊆ frontier (C.slimPiece K₃.carrier) ∧
            Disjoint (C.slimMap ⁻¹' {y}) (frontier C.zeroUnion))) ∧
      (∀ j : Fin D₃.l,
        C.slimMap ⁻¹' range (D₃.loop j) ⊆ interior (C.slimPiece K₃.carrier) ∧
        IsOpen (C.slimMap ⁻¹' range (D₃.loop j)) ∧
        IsCompact (C.slimMap ⁻¹' range (D₃.loop j)) ∧
        ∃ p : X → Circle,
          ContMDiffOn 𝓘(ℝ, E3) (𝓡 1) ∞ p (C.slimMap ⁻¹' range (D₃.loop j)) ∧
          (∀ x ∈ C.slimMap ⁻¹' range (D₃.loop j),
            Surjective (mfderiv 𝓘(ℝ, E3) (𝓡 1) p x)) ∧
          (∀ x ∈ C.slimMap ⁻¹' range (D₃.loop j), ∀ t : ℝ,
            p x = Circle.exp (2 * Real.pi * t) ↔ C.slimMap x = D₃.loop j t) ∧
          ((∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion (𝓡 2) ClosureSphere.{0}
              (D₃.loop j 0),
            range F₀.emb = {x | x ∈ C.slimMap ⁻¹' range (D₃.loop j) ∧ p x = 1}) ∨
          (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion torusModel Torus
              (D₃.loop j 0),
            range F₀.emb = {x | x ∈ C.slimMap ⁻¹' range (D₃.loop j) ∧ p x = 1}))) := by
  obtain ⟨K₃, D₃, hD, hKs, hKF, hDreg, hdD⟩ := C.exists_compact_slim_base_and_interior_domain hεr
  obtain ⟨hSD, hSeq, hSc, hreg, himg, hcollar, h4, hfaces, hfp⟩ :=
    C.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg
  refine ⟨K₃, D₃, hD, hKs, hKF, hdD, hSD, hSeq, hSc, hreg, himg,
    ?_, hcollar, h4, hfaces, hfp, ?_, ?_, ?_, ?_⟩
  · exact C.slim_piece_slab K₃ hKs hSeq
  · exact C.slim_piece_empty hεr K₃.carrier
  · intro k
    exact C.slim_arc_product hK (D₃.toRegularEmbeddedArc k)
  · intro k y hy
    exact C.slim_arc_end_kinds K₃ D₃ hKF hSD hdD h4 hfp k hy
  · intro j
    exact ⟨C.slim_loop_preimage_interior hK K₃ D₃ hSD j,
      C.slim_loop_circle hK D₃ j⟩

end Final

end StageChainWithAdjustmentBound

section Consumer

theorem exists_slim_compact_domain_with_arcs_and_loops {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
    {P : Collapse.LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (C : Collapse.StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hK : 5 ≤ K) :
    ∃ K₃ D₃ : SmoothCompactOneDomain C.slimBs,
      D₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      IsCompact (C.slimPiece K₃.carrier) ∧
      C.slimMap '' C.slimPiece K₃.carrier = D₃.carrier ∧
      (∀ k : Fin D₃.m,
        (∃ m : ClosureSphere.{0} × Icc (0 : ℝ) 1 → X,
          ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, E3) ∞ m ∧ Injective m ∧
          (∀ z, Injective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, E3) m z)) ∧
          (∀ z, C.slimMap (m z) = D₃.arc k z.2) ∧
          range m = C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1)) ∨
        (∃ m : Torus × Icc (0 : ℝ) 1 → X,
          ContMDiff (torusModel.prod (𝓡∂ 1)) 𝓘(ℝ, E3) ∞ m ∧ Injective m ∧
          (∀ z, Injective (mfderiv (torusModel.prod (𝓡∂ 1)) 𝓘(ℝ, E3) m z)) ∧
          (∀ z, C.slimMap (m z) = D₃.arc k z.2) ∧
          range m = C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1))) ∧
      (∀ k : Fin D₃.m, ∀ y ∈ ({D₃.arc k 0, D₃.arc k 1} :
          Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : Collapse.GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))),
        C.slimMap ⁻¹' {y} ⊆ frontier (C.slimPiece K₃.carrier)) ∧
      (∀ j : Fin D₃.l, IsOpen (C.slimMap ⁻¹' range (D₃.loop j)) ∧
        IsCompact (C.slimMap ⁻¹' range (D₃.loop j)) ∧
        C.slimMap ⁻¹' range (D₃.loop j) ⊆ interior (C.slimPiece K₃.carrier) ∧
        ∃ p : X → Circle,
          ContMDiffOn 𝓘(ℝ, E3) (𝓡 1) ∞ p (C.slimMap ⁻¹' range (D₃.loop j)) ∧
          ∀ x ∈ C.slimMap ⁻¹' range (D₃.loop j),
            Surjective (mfderiv 𝓘(ℝ, E3) (𝓡 1) p x)) := by
  obtain ⟨K₃, D₃, hD, -, hKF, hdD, hSD, -, hSc, -, himg, -, -, h4, -, hfp, -, harc, hend, hloop⟩ :=
    C.full_row hεr hK
  refine ⟨K₃, D₃, hD, hSc, himg, ?_, ?_, ?_⟩
  · intro k
    rcases harc k with ⟨F₀, ⟨W⟩⟩ | ⟨F₀, ⟨W⟩⟩
    · exact Or.inl ⟨W.map, W.smooth, W.injective, W.fullRank, W.proj_eq, W.range_eq⟩
    · exact Or.inr ⟨W.map, W.smooth, W.injective, W.fullRank, W.proj_eq, W.range_eq⟩
  · intro k y hy
    rcases hend k y hy with ⟨-, -, hz⟩ | ⟨-, -, hfr, -⟩
    · have hyb : y ∈ D₃.carrier \ Subtype.val '' interior
          (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) := by
        rw [D₃.relFrontier_eq]
        exact mem_iUnion.mpr ⟨k, hy⟩
      intro x hx
      rw [hfp]
      have hxy : C.slimMap x = y := hx
      simp only [mem_preimage, hxy]
      exact hyb
    · exact hfr
  · intro j
    obtain ⟨hin, hOo, hOc, p, hp, hsub, -⟩ := hloop j
    exact ⟨hOo, hOc, hin, p, hp, hsub⟩

end Consumer

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration
