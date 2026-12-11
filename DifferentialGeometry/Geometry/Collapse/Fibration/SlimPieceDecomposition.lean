module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSlimPieceFaces
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainZeroBaseDomains
public import DifferentialGeometry.Analysis.Calculus.Derivative.Sign

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

section Generic

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def halfChartRestrict {Bs T A : Set H}
    (d : DifferentialGeometry.Topology.HalfChart Bs T) {Oc : Set H} (hOc : IsOpen Oc)
    (hOcA : Oc ∩ Bs ⊆ A) : DifferentialGeometry.Topology.HalfChart Bs (T ∩ A) :=
  { d with
    V := d.V ∩ (d.W ∩ d.π ⁻¹' Oc)
    O := d.O ∩ Oc
    isOpen_V := d.isOpen_V.inter (d.smooth.continuousOn.isOpen_inter_preimage d.isOpen_W hOc)
    V_subset := fun _ ht => ht.2.1
    isOpen_O := d.isOpen_O.inter hOc
    inter_eq := by
      ext z
      constructor
      · rintro ⟨⟨hzT, -⟩, hzO, hzOc⟩
        have hz : z ∈ T ∩ d.O := ⟨hzT, hzO⟩
        rw [d.inter_eq] at hz
        obtain ⟨t, ⟨htV, ht0⟩, rfl⟩ := hz
        exact ⟨t, ⟨⟨htV, d.V_subset htV, hzOc⟩, ht0⟩, rfl⟩
      · rintro ⟨t, ⟨⟨htV, htW, htOc⟩, ht0⟩, rfl⟩
        have hz : d.π t ∈ T ∩ d.O := by
          rw [d.inter_eq]
          exact ⟨t, ⟨htV, ht0⟩, rfl⟩
        exact ⟨⟨hz.1, hOcA ⟨htOc, d.mem t htW⟩⟩, hz.2, htOc⟩ }

end Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem exists_face_halfChart
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) {Tb : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))}
    {y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hyF : y ∈ C.slimFacePoints)
    (hyT : y ∈ Subtype.val '' interior (Subtype.val ⁻¹' Tb : Set C.slimBs)) :
    ∃ d : DifferentialGeometry.Topology.HalfChart C.slimBs (Tb ∩ C.slimC3),
      y ∈ d.O := by
  obtain ⟨k, q, ⟨hqF, hqU⟩, rfl⟩ := mem_iUnion.mp hyF
  have hfr := (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).2.2.1
  have hqF' : q ∈ zspFace P.toLocalChartFamily P.zero k C.E := hfr ▸ hqF
  obtain ⟨i, hY, hloc, -, hne, h0⟩ := C.slim_face_chart hεr k hqF' hqU
  obtain ⟨N, hN, hqN, hNdom⟩ := C.slim_local_domain hεr k hqF
  obtain ⟨-, OT, hOT, hyOT, hOTT⟩ :=
    DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp hyT
  obtain ⟨G, hG, hGB⟩ := C.slimAtlas.piece_relOpen i
  set t₀ := C.toChain.slimChartCoord i q with ht₀
  have hψq : C.slimParam i t₀ = C.slimMap q := (hloc q hY).2
  have hψs := (C.slimParam_spec i).1
  set U : Set ℝ := C.slimAtlas.dom i ∩ C.slimParam i ⁻¹'
    (G ∩ OT ∩ N ∩ {w | (w (.inr (.inr (.inr (.inl k))))).snd ≠ 0}) with hU
  have hvopen : IsOpen {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) |
      (w (.inr (.inr (.inr (.inl k))))).snd ≠ 0} :=
    isOpen_ne_fun (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inr (.inl k))))).continuous continuous_const
  have hUo : IsOpen U := (C.slimAtlas.continuousOn_param i).isOpen_inter_preimage
    (C.slimAtlas.isOpen_dom i) (((hG.inter hOT).inter hN).inter hvopen)
  have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨-, -, -, -, -, -, O, -, hFO, hOprop, -⟩ := C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k
  have hvq : (C.slimMap q (.inr (.inr (.inr (.inl k))))).snd ≠ 0 := by
    change ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E q)
      (.inr (.inr (.inr (.inl k))))).snd ≠ 0
    rw [gafStageQ_starProjection_zeroTag P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections 2 k]
    have := (hOprop q (hFO hqF')).1
    change (C.E q (.inr (.inr (.inr (.inl k))))).snd ≠ 0
    nlinarith
  have hdom : t₀ ∈ C.slimAtlas.dom i := by
    refine ⟨(hloc q hY).1, ?_⟩
    change C.slimParam i t₀ ∈
      slimRatio P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas
    rw [hψq]
    exact hqU.2
  have hqG : C.slimMap q ∈ G := by
    have : C.slimParam i t₀ ∈ G ∩ C.slimBs := by
      rw [hGB]
      exact ⟨t₀, hdom, rfl⟩
    rw [hψq] at this
    exact this.1
  have ht₀U : t₀ ∈ U := ⟨hdom, by rw [mem_preimage, hψq]; exact ⟨⟨⟨hqG, hyOT⟩, hqN⟩, hvq⟩⟩
  have hsm : ContDiffOn ℝ 1 (fun t => zspBaseFun
      P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k (C.slimParam i t)) U := by
    intro t ht
    have hb := zero_base_function_smooth (.inr (.inr (.inr (.inl k))) :
      GlobalBlockIndex P.toLocalChartFamily P.zero) (C.slimParam i t) ht.2.2
    have hψt : ContDiffAt ℝ ∞ (C.slimParam i) t :=
      hψs.contDiffAt (isOpen_ball.mem_nhds ht.1.1)
    exact ((hb.comp t hψt).of_le (by simp)).contDiffWithinAt
  obtain ⟨σ, δ', hσ, hδ', hIooU, hsign⟩ := exists_sign_halfline hUo ht₀U hsm h0 hne
  have hσ' : σ = 1 ∨ σ = -1 := by
    have : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])
  have hC3B := (C.slim_saturated hεr).2.1
  refine ⟨C.slimAtlas.halfChart i σ t₀ hσ (Ioo (-δ') δ')
    (G ∩ OT ∩ N ∩ C.slimAtlas.coord i ⁻¹' Ioo (t₀ - δ') (t₀ + δ')) isOpen_Ioo ?_ ?_ ?_,
    ⟨⟨⟨hqG, hyOT⟩, hqN⟩, ?_⟩⟩
  · intro t ht
    refine (hIooU ?_).1
    rcases hσ' with rfl | rfl
    · exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    · exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  · exact ((hG.inter hOT).inter hN).inter
      ((C.slimAtlas.coord i).continuous.isOpen_preimage _ isOpen_Ioo)
  · ext z
    constructor
    · rintro ⟨⟨hzT, hzC⟩, ⟨⟨hzG, hzOT⟩, hzN⟩, hzco⟩
      have hzB : z ∈ C.slimBs := hC3B hzC
      have hz : z ∈ G ∩ C.slimBs := ⟨hzG, hzB⟩
      rw [hGB] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      have hco : C.slimAtlas.coord i (C.slimAtlas.param i u) = u :=
        C.slimAtlas.coord_param i u hu
      rw [mem_preimage, hco] at hzco
      have hb := (hNdom _ ⟨hzN, hzB⟩).mp hzC
      refine ⟨σ * (u - t₀), ⟨?_, ?_⟩, ?_⟩
      · rcases hσ' with rfl | rfl
        · exact ⟨by linarith only [hzco.1], by linarith only [hzco.2]⟩
        · exact ⟨by linarith only [hzco.2], by linarith only [hzco.1]⟩
      · have ht : σ * (u - t₀) ∈ Ioo (-δ') δ' := by
          rcases hσ' with rfl | rfl
          · exact ⟨by linarith only [hzco.1], by linarith only [hzco.2]⟩
          · exact ⟨by linarith only [hzco.2], by linarith only [hzco.1]⟩
        refine (hsign _ ht).mp ?_
        have he : t₀ + σ * (σ * (u - t₀)) = u := by linear_combination (u - t₀) * hσ
        rw [he]
        exact hb
      · change C.slimAtlas.param i (t₀ + σ * (σ * (u - t₀))) = C.slimAtlas.param i u
        congr 1
        linear_combination (u - t₀) * hσ
    · rintro ⟨t, ⟨ht, ht0⟩, rfl⟩
      have hs : t₀ + σ * t ∈ Ioo (t₀ - δ') (t₀ + δ') := by
        rcases hσ' with rfl | rfl
        · exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
        · exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
      have hsU := hIooU hs
      have hpB : C.slimAtlas.param i (t₀ + σ * t) ∈ C.slimBs :=
        C.slimAtlas.param_mem hsU.1
      obtain ⟨⟨⟨hpG, hpOT⟩, hpN⟩, -⟩ := hsU.2
      refine ⟨⟨hOTT ⟨hpOT, hpB⟩, (hNdom _ ⟨hpN, hpB⟩).mpr ((hsign t ht).mpr ht0)⟩,
        ⟨⟨hpG, hpOT⟩, hpN⟩, ?_⟩
      rw [mem_preimage, C.slimAtlas.coord_param i _ hsU.1]
      exact hs
  · change C.slimAtlas.coord i (C.slimMap q) ∈ Ioo (t₀ - δ') (t₀ + δ')
    have hc : C.slimAtlas.coord i (C.slimParam i t₀) = t₀ :=
      C.slimAtlas.coord_param i t₀ hdom
    rw [← hψq, hc]
    exact ⟨by linarith only [hδ'], by linarith only [hδ']⟩

theorem exists_compact_slim_base_and_interior_domain
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    ∃ K₃ D₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs,
      D₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
      Disjoint (K₃.carrier \
          Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
        C.slimFacePoints ∧
      D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)) ∧
      D₃.carrier \ Subtype.val '' interior (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
        ((K₃.carrier \
              Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
            Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
          (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
            C.slimFacePoints) := by
  obtain ⟨-, hC3B, -, -, hfront⟩ := C.slim_saturated hεr
  obtain ⟨-, hbd⟩ := C.slim_boundary_eq hεr
  obtain ⟨-, hI, -⟩ := C.toChain.slab_image
  have hFfin := (C.slim_face_points hεr).2
  have hFB : C.slimFacePoints ⊆ C.slimBs := by
    intro w hw
    obtain ⟨k, p, ⟨-, hpU⟩, rfl⟩ := mem_iUnion.mp hw
    exact hpU
  obtain ⟨n, c', a, b', hab, hgen, hcpt, hTB, hcov, hreg⟩ :=
    C.slimAtlas.exists_cover_union_generic (hI.union hFfin.isCompact)
      (union_subset C.slimSlabImage_subset_slimBs hFB) hFfin
      (C.slim_regular hεr) (hfront.trans subset_union_right)
  set Tb := ⋃ r, C.slimAtlas.param (c' r) '' Icc (a r) (b' r) with hTb
  have hch : ∀ y : Tb, ∃ d : DifferentialGeometry.Topology.HalfChart C.slimBs Tb,
      (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∈ d.O := fun y =>
    C.slimAtlas.exists_halfChart_of_cover (fun r => ⟨(hab r).1, (hab r).2.1⟩) hgen y.2
  choose ch hch using hch
  obtain ⟨K₃, hK₃⟩ := DifferentialGeometry.Topology.exists_smoothCompactOneDomain ⟨ch, hch⟩ hcpt
  have hKF : Disjoint (Tb \ Subtype.val '' interior (Subtype.val ⁻¹' Tb : Set C.slimBs))
      C.slimFacePoints := by
    rw [Set.disjoint_left]
    rintro y ⟨hyT, hyI⟩ hyF
    obtain ⟨r, t, ht, rfl⟩ := mem_iUnion.mp hyT
    by_cases hto : t ∈ Ioo (a r) (b' r)
    · exact hyI (C.slimAtlas.image_Ioo_subset_relInterior (hab r).2.1
        (subset_iUnion (fun r => C.slimAtlas.param (c' r) '' Icc (a r) (b' r)) r)
        ⟨t, hto, rfl⟩)
    · have hend : t = a r ∨ t = b' r := by
        by_contra h
        push Not at h
        exact hto ⟨lt_of_le_of_ne ht.1 (Ne.symm h.1), lt_of_le_of_ne ht.2 h.2⟩
      rcases hend with rfl | rfl
      · exact (hab r).2.2.1 hyF
      · exact (hab r).2.2.2 hyF
  have hch' : ∀ y : ↥(Tb ∩ C.slimC3),
      ∃ d : DifferentialGeometry.Topology.HalfChart C.slimBs (Tb ∩ C.slimC3),
        (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∈ d.O := by
    rintro ⟨y, hyT, hyC⟩
    by_cases hyi : y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 :
        Set C.slimBs)
    · obtain ⟨-, Oc, hOc, hyOc, hOcC⟩ :=
        DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp hyi
      obtain ⟨d, hyd⟩ := C.slimAtlas.exists_halfChart_of_cover
        (fun r => ⟨(hab r).1, (hab r).2.1⟩) hgen hyT
      exact ⟨halfChartRestrict d hOc hOcC, hyd, hyOc⟩
    · have hyF : y ∈ C.slimFacePoints := hbd ▸ ⟨hyC, hyi⟩
      exact C.exists_face_halfChart hεr hyF (hcov (Or.inr hyF))
  choose ch' hch' using hch'
  obtain ⟨hSeq, hSc, -, himg, -⟩ := C.slimPiece_spec hεr hcpt hTB
    (subset_union_right.trans hcov) hreg
  have hDc : IsCompact (Tb ∩ C.slimC3) := by
    rw [← himg]
    exact hSc.image C.continuous_slimMap
  obtain ⟨D₃, hD₃⟩ := DifferentialGeometry.Topology.exists_smoothCompactOneDomain
    ⟨ch', hch'⟩ hDc
  obtain ⟨h1, -, -, -⟩ := C.slim_piece_frontier_eq hεr hcpt hTB hKF
  rw [hbd] at h1
  refine ⟨K₃, D₃, by rw [hD₃, hK₃], hK₃ ▸ hcov, hK₃ ▸ hKF, hD₃ ▸ hreg, ?_⟩
  rw [hD₃, hK₃]
  exact h1

theorem closed_slim_component [ConnectedSpace X]
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (D : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs)
    (hDC : D.carrier ⊆ C.slimC3) (j : Fin D.l) :
    C.slimMap ⁻¹' range (D.loop j) = univ := by
  have hfc := C.continuous_slimMap
  obtain ⟨G, hG, hGB⟩ := D.loop_relOpen j
  have hsub : range (D.loop j) ⊆ D.carrier := by
    rw [D.carrier_eq]
    exact subset_union_of_subset_right (subset_iUnion (fun j => range (D.loop j)) j) _
  have hopen : IsOpen (C.slimMap ⁻¹' range (D.loop j)) := by
    have heq : C.slimMap ⁻¹' range (D.loop j) =
        C.slimMap ⁻¹' C.slimBs ∩ C.slimMap ⁻¹' G := by
      rw [← preimage_inter, inter_comm, hGB]
    rw [heq]
    exact C.isOpen_slimSource.inter (hG.preimage hfc)
  have hcpt : IsCompact (range (D.loop j)) := by
    rw [← (D.loop_periodic j).image_Icc one_pos 0]
    exact isCompact_Icc.image (D.loop_smooth j).continuous
  have hclosed : IsClosed (C.slimMap ⁻¹' range (D.loop j)) :=
    hcpt.isClosed.preimage hfc
  have hne : (C.slimMap ⁻¹' range (D.loop j)).Nonempty := by
    obtain ⟨p, -, hp⟩ := hDC (hsub ⟨0, rfl⟩)
    exact ⟨p, ⟨0, hp.symm⟩⟩
  rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with h | h
  · exact absurd h hne.ne_empty
  · exact h

theorem exists_slim_piece_decomposition
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    ∃ K₃ D₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs,
      D₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
      Disjoint (K₃.carrier \
          Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
        C.slimFacePoints ∧
      C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier ∧
      C.slimPiece K₃.carrier =
        (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' K₃.carrier ∧
      IsCompact (C.slimPiece K₃.carrier) ∧
      closure (interior (C.slimPiece K₃.carrier)) = C.slimPiece K₃.carrier ∧
      C.slimMap '' C.slimPiece K₃.carrier = D₃.carrier ∧
      C.slimPiece K₃.carrier ∩ frontier (interior C.zeroUnion)ᶜ ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' C.slimPiece K₃.carrier :
          Set ↥(interior C.zeroUnion)ᶜ) ∧
      C.slimPiece K₃.carrier ∩ frontier C.zeroUnion =
        C.slimMap ⁻¹' (K₃.carrier ∩ C.slimFacePoints) ∧
      frontier (C.slimPiece K₃.carrier) = C.slimMap ⁻¹' (D₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)) ∧
      IsCompact ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
        (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)) ∧
      C.zeroUnion ∪ C.slimPiece K₃.carrier ∪
        ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)) =
        univ := by
  obtain ⟨K₃, D₃, hD, hKs, hKF, hDreg, -⟩ := C.exists_compact_slim_base_and_interior_domain hεr
  obtain ⟨-, hbd⟩ := C.slim_boundary_eq hεr
  have hreg' : K₃.carrier ∩ C.slimC3 ⊆ closure (Subtype.val '' interior
      (Subtype.val ⁻¹' (K₃.carrier ∩ C.slimC3) : Set C.slimBs)) := hD ▸ hDreg
  obtain ⟨hSeq, hSc, hreg, himg, hcollar, -, hM₂, hcov, -⟩ :=
    C.slimPiece_spec hεr K₃.isCompact_carrier K₃.subset_base
      (subset_union_right.trans hKs) hreg'
  obtain ⟨-, -, h3, h4⟩ := C.slim_piece_frontier_eq hεr K₃.isCompact_carrier K₃.subset_base hKF
  rw [hbd] at h4
  refine ⟨K₃, D₃, hD, hKs, hKF, by rw [hD]; rfl, hSeq, hSc, hreg, hD ▸ himg, hcollar, h4, ?_,
    hM₂, hcov⟩
  rw [h3, hD]

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
