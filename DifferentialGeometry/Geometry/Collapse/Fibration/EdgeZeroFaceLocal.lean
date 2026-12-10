module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainCutChoice

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

theorem gafStageTags_two_subset_one :
    gafStageTags L Z 2 ⊆ gafStageTags L Z 1 := by
  intro t ht
  have h3 : t ∈ cgpSlimProjectionTags L Z := ht
  have h3' : cgpInSlimProjectionTags L Z t = true := (Finset.mem_filter.mp h3).2
  change t ∈ cgpEdgeProjectionTags L Z
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
  rcases t with _ | _ | _ | _ | _ <;> simp_all [cgpInEdgeProjectionTags, cgpInSlimProjectionTags]

theorem gafStageQ_two_starProjection_one (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) :
    (gafStageQ L Z 2).starProjection ((gafStageQ L Z 1).starProjection y) =
      (gafStageQ L Z 2).starProjection y := by
  classical
  rw [gafStageQ_starProjection, gafStageQ_starProjection]
  have h := DifferentialGeometry.Geometry.Metric.blockRestrict_comp (V := fun _ : GlobalBlockIndex L Z => ℝ²) (gafStageTags L Z 1)
    (gafStageTags L Z 2)
  rw [Finset.inter_eq_right.mpr (gafStageTags_two_subset_one L Z)] at h
  exact congrArg (fun A => A y) h

section Zero

namespace StageChainWithPlanes

variable {Lmax τ γ vs ζ Λz : ℝ} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

private theorem zero_face_pointwise_local {Y B ι : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace B] [T2Space B] [Finite ι]
    (Zs : ι → Set Y) (hcl : ∀ i, IsClosed (Zs i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Zs i) (Zs j))
    (f : Y → B) (hf : Continuous f) (k : ι) (q : Y) (O : Set Y) (hO : IsOpen O)
    (hFO : frontier (Zs k) ⊆ O) (r : Y → ℝ) (hrc : ContinuousOn r O)
    (hZ : ∀ y ∈ O, y ∈ Zs k ↔ r y ≤ 0)
    (hF : ∀ y ∈ O, r y = 0 → y ∈ frontier (Zs k)) (b : B → ℝ)
    (hfib : ∀ y, f y = f q → y ∈ frontier (Zs k))
    (hbase : ∀ y, b (f y) = r y) :
    ∃ N : Set B, IsOpen N ∧ f q ∈ N ∧
      ∀ y : Y, f y ∈ N → (y ∈ (interior (⋃ i, Zs i))ᶜ ↔ 0 ≤ b (f y)) := by
  have hfrk := (DifferentialGeometry.Topology.frontier_iUnion_of_finite_disjoint_isClosed Zs hcl hdisj).1
  let Vn : Set Y := O ∩ ⋂ l ∈ ({k}ᶜ : Set ι), (Zs l)ᶜ
  have hVo : IsOpen Vn :=
    hO.inter ((toFinite _).isOpen_biInter fun l _ => (hcl l).isOpen_compl)
  have hfibV : ∀ y, f y = f q → y ∈ Vn := by
    intro y hy
    have hyF := hfib y hy
    refine ⟨hFO hyF, mem_iInter₂.mpr fun l hl => ?_⟩
    exact Set.disjoint_left.mp (hdisj k l (Ne.symm (show l ≠ k from hl)))
      ((hcl k).frontier_subset hyF)
  have hGc : IsClosed (f '' Vnᶜ) := (hVo.isClosed_compl.isCompact.image hf).isClosed
  refine ⟨(f '' Vnᶜ)ᶜ, hGc.isOpen_compl, fun ⟨y, hy, hyq⟩ => hy (hfibV y hyq), ?_⟩
  intro y hyN
  have hyV : y ∈ Vn := by
    by_contra hyV
    exact hyN ⟨y, hyV, rfl⟩
  have hopen := hrc.isOpen_inter_preimage hO (isOpen_Iio (a := (0 : ℝ)))
  constructor
  · intro hyM
    by_contra hneg
    have hry : r y < 0 := by
      rw [← hbase y]
      exact lt_of_not_ge hneg
    have hyint : y ∈ interior (Zs k) := by
      rw [mem_interior]
      exact ⟨_, fun z hz => by exact (hZ z hz.1).mpr (le_of_lt hz.2), hopen, hyV.1, hry⟩
    exact hyM (interior_mono (subset_iUnion Zs k) hyint)
  · intro hpos hyi
    have hry : 0 ≤ r y := (hbase y) ▸ hpos
    obtain ⟨l, hl⟩ := mem_iUnion.mp (interior_subset hyi)
    have hlk : l = k := by
      by_contra hlk
      exact (mem_iInter₂.mp hyV.2 l hlk) hl
    have hyZ : r y ≤ 0 := (hZ y hyV.1).mp (hlk ▸ hl)
    exact hfrk k (hF y hyV.1 (le_antisymm hyZ hry)) hyi

theorem zero_face_pointwise_gen (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    {f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)} (hf : Continuous f)
    (k : P.zero.finite_centres.toFinset) {q : X}
    (hfib : ∀ y, f y = f q → y ∈ frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E))
    (hbase : ∀ y, zspBaseFun P k (f y) =
      ((Ĉ.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (Ĉ.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) :
    ∃ N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      f q ∈ N ∧ ∀ y : X, f y ∈ N →
        (y ∈ (interior Ĉ.zeroUnion)ᶜ ↔ 0 ≤ zspBaseFun P k (f y)) := by
  have hclk : ∀ k : P.zero.finite_centres.toFinset,
      IsClosed (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) := fun k =>
    (Ĉ.zeroDomain_isCompact_and_defined hεr k).1.isClosed
  obtain ⟨-, -, hfr, -, -, -, O, hO, hFO, hOprop, -⟩ := Ĉ.zeroDomain_isCompact_and_defined hεr k
  have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have hrc : ContinuousOn (fun z => ((Ĉ.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
      (Ĉ.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) O := fun z hz =>
    ((hOprop z hz).2.1.continuousAt).continuousWithinAt
  have hF : ∀ y ∈ O,
      ((Ĉ.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (Ĉ.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 = 0 →
      y ∈ frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) := by
    intro y hy hr0
    have hv := (hOprop y hy).1
    have hv0 : 0 < (Ĉ.E y (.inr (.inr (.inr (.inl k))))).snd :=
      lt_trans (mul_pos (by norm_num : (0 : ℝ) < 99 / 100) hR) hv
    have hyF : y ∈ zspFace P.toLocalChartFamily P.zero k Ĉ.E := by
      refine ⟨(mul_le_mul_of_nonneg_right
        (by norm_num : (9 : ℝ) / 10 ≤ 99 / 100) hR.le).trans hv.le, ?_⟩
      exact (div_eq_iff hv0.ne').mp (sub_eq_zero.mp hr0)
    exact hfr.symm ▸ hyF
  exact zero_face_pointwise_local
    (fun l : P.zero.finite_centres.toFinset => zspDomain P.toLocalChartFamily P.zero l Ĉ.E)
    hclk (fun l l' hll => Ĉ.disjoint hεr hll) f hf k q O hO
    (fun y hy => hFO (hfr ▸ hy)) _ hrc (fun y hy => (hOprop y hy).2.2) hF
    (zspBaseFun P k) hfib hbase

theorem zero_face_pointwise (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    (st : Fin 3) (k : P.zero.finite_centres.toFinset) {q : X}
    (hq : q ∈ frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E)) :
    ∃ N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection (Ĉ.toChain.E q) ∈ N ∧
      ∀ y : X, (gafStageQ P.toLocalChartFamily P.zero st).starProjection (Ĉ.toChain.E y) ∈ N →
        (y ∈ (interior Ĉ.zeroUnion)ᶜ ↔ 0 ≤ zspBaseFun P k
          ((gafStageQ P.toLocalChartFamily P.zero st).starProjection (Ĉ.toChain.E y))) :=
  Ĉ.zero_face_pointwise_gen hεr
    ((gafStageQ P.toLocalChartFamily P.zero st).starProjection.continuous.comp
      Ĉ.toChain.stage_smooth.2.2.continuous) k
    (fun _ hy => Ĉ.whole_fibre hεr st k hq hy)
    (Ĉ.toChain.zero_base_function st k).1

theorem frontier_zspDomain_subset (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    (k : P.zero.finite_centres.toFinset) :
    frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ⊆ Ĉ.outsideZeroUnionInterior := by
  have hclk : ∀ k : P.zero.finite_centres.toFinset,
      IsClosed (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) := fun k =>
    (Ĉ.zeroDomain_isCompact_and_defined hεr k).1.isClosed
  obtain ⟨hfrk, -⟩ := DifferentialGeometry.Topology.frontier_iUnion_of_finite_disjoint_isClosed
    (fun k : P.zero.finite_centres.toFinset => zspDomain P.toLocalChartFamily P.zero k Ĉ.E)
    hclk (fun k k' hkk => Ĉ.disjoint hεr hkk)
  exact hfrk k

theorem edge_zero_fibre_subset (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    (Kb : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (k : P.zero.finite_centres.toFinset) {q : X}
    (hq : q ∈ frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E))
    (hK : Ĉ.slimMap q ∉ Kb) {y : X}
    (hy : (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (Ĉ.toChain.E y) =
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (Ĉ.toChain.E q)) :
    y ∈ frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧ y ∈ Ĉ.outsideSlimPieceInterior Kb := by
  have hyF : y ∈ frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) :=
    Ĉ.whole_fibre hεr 1 k hq hy
  refine ⟨hyF, Ĉ.frontier_zspDomain_subset hεr k hyF, ?_⟩
  rintro ⟨z, hz, hzy⟩
  have hzs' : z ∈ (Subtype.val ⁻¹' Ĉ.slimPiece Kb : Set Ĉ.outsideZeroUnionInterior) := interior_subset hz
  have hzs : (z : X) ∈ Ĉ.slimPiece Kb := hzs'
  have h3 : Ĉ.slimMap y ∈ Kb := by
    rw [← hzy]
    exact hzs.1
  apply hK
  have : Ĉ.slimMap y = Ĉ.slimMap q := by
    change (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (Ĉ.toChain.E y) =
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (Ĉ.toChain.E q)
    rw [← gafStageQ_two_starProjection_one, hy, gafStageQ_two_starProjection_one]
  rwa [this] at h3

theorem edge_zero_face_carrier_local (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    {Kb : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))}
    (hKc : IsClosed Kb) (k : P.zero.finite_centres.toFinset) {q : X}
    (hq : q ∈ frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E))
    (hK : Ĉ.slimMap q ∉ Kb) :
    ∃ N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (Ĉ.toChain.E q) ∈ N ∧
      ∀ y : X, (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (Ĉ.toChain.E y) ∈ N →
        (y ∈ Ĉ.outsideSlimPieceInterior Kb ↔ 0 ≤ zspBaseFun P k
          ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (Ĉ.toChain.E y))) := by
  obtain ⟨N, hNo, hqN, hN⟩ := Ĉ.zero_face_pointwise hεr 1 k hq
  have hQ3 : ∀ w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection w) =
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection w :=
    gafStageQ_two_starProjection_one P.toLocalChartFamily P.zero
  have hQc : Continuous (gafStageQ P.toLocalChartFamily P.zero 2).starProjection :=
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection.continuous
  refine ⟨N ∩ (gafStageQ P.toLocalChartFamily P.zero 2).starProjection ⁻¹' Kbᶜ,
    hNo.inter (hKc.isOpen_compl.preimage hQc), ⟨hqN, ?_⟩, fun y hy => ?_⟩
  · change (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (Ĉ.toChain.E q)) ∉ Kb
    rw [hQ3]
    exact hK
  · have hyK : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (Ĉ.toChain.E y) ∉ Kb := by
      have h : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
          ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (Ĉ.toChain.E y)) ∉ Kb :=
        hy.2
      rwa [hQ3] at h
    rw [← hN y hy.1]
    constructor
    · exact fun h => h.1
    · intro hM1
      refine ⟨hM1, ?_⟩
      rintro ⟨z, hz, hzy⟩
      have hzs' : z ∈ (Subtype.val ⁻¹' Ĉ.slimPiece Kb : Set Ĉ.outsideZeroUnionInterior) :=
        interior_subset hz
      have hzs : (z : X) ∈ Ĉ.slimPiece Kb := hzs'
      apply hyK
      rw [← hzy]
      exact hzs.1

end StageChainWithPlanes

end Zero

end DifferentialGeometry.Geometry.Collapse
