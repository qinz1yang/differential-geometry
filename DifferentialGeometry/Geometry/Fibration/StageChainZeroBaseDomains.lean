module

public import DifferentialGeometry.Geometry.Fibration.StageChainSlimZeroFaces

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

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_ne_zero_of_eventuallyEq_comp {r : M → ℝ} {g : M → F} {h : F → ℝ} {p : M}
    (hr : r =ᶠ[𝓝 p] h ∘ g) (hg : MDifferentiableAt I 𝓘(ℝ, F) g p)
    (hh : DifferentiableAt ℝ h (g p)) (hne : mfderiv I 𝓘(ℝ, ℝ) r p ≠ 0) :
    fderiv ℝ h (g p) ≠ 0 := by
  intro h0
  have hh' : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) h (g p) 0 := by
    have := hh.hasFDerivAt.hasMFDerivAt
    rw [h0] at this
    exact this
  have hc := (hh'.comp p hg.hasMFDerivAt).congr_of_eventuallyEq hr
  apply hne
  rw [hc.mfderiv]
  ext v
  rfl

end Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

theorem zspDomain_subset_zeroUnion (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (k : P.zero.finite_centres.toFinset) :
    zspDomain P.toLocalChartFamily P.zero k C.E ⊆ C.zeroUnion :=
  subset_iUnion (fun l : P.zero.finite_centres.toFinset =>
    zspDomain P.toLocalChartFamily P.zero l C.E) k

theorem local_domain (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    {f : X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)} (hf : Continuous f)
    {B : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))}
    (honto : ∀ w ∈ B, ∃ p, f p = w) (k : P.zero.finite_centres.toFinset) {q : X}
    (hfib : ∀ y, f y = f q → y ∈ frontier (zspDomain P.toLocalChartFamily P.zero k C.E))
    (hbase : ∀ y, zspBaseFun P k (f y) =
      ((C.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (C.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) :
    ∃ N : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      f q ∈ N ∧ ∀ w ∈ N ∩ B,
        (w ∈ f '' ((interior C.zeroUnion)ᶜ ∩ f ⁻¹' B) ↔ 0 ≤ zspBaseFun P k w) := by
  have hclk : ∀ k : P.zero.finite_centres.toFinset,
      IsClosed (zspDomain P.toLocalChartFamily P.zero k C.E) := fun k =>
    (C.zeroDomain_isCompact_and_defined hεr k).1.isClosed
  obtain ⟨hfrk, -⟩ := frontier_disjoint_iUnion
    (fun k : P.zero.finite_centres.toFinset => zspDomain P.toLocalChartFamily P.zero k C.E)
    hclk (fun k k' hkk => C.disjoint hεr hkk)
  have hfr := (C.zeroDomain_isCompact_and_defined hεr k).2.2.1
  obtain ⟨-, -, -, -, -, -, O, hO, hFO, hOprop, -⟩ := C.zeroDomain_isCompact_and_defined hεr k
  have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨Vn, hVn⟩ : ∃ Vn : Set X, Vn = O ∩ ⋂ l ∈ ({k}ᶜ : Set P.zero.finite_centres.toFinset),
      (zspDomain P.toLocalChartFamily P.zero l C.E)ᶜ := ⟨_, rfl⟩
  have hVo : IsOpen Vn := by
    rw [hVn]
    exact hO.inter ((toFinite _).isOpen_biInter fun l _ =>
      (C.zeroDomain_isCompact_and_defined hεr l).1.isClosed.isOpen_compl)
  have hfibV : ∀ y, f y = f q → y ∈ Vn := by
    intro y hy
    have hyF := hfib y hy
    rw [hVn]
    refine ⟨hFO (hfr ▸ hyF), mem_iInter₂.mpr fun l hl => ?_⟩
    exact Set.disjoint_left.mp (C.disjoint hεr (Ne.symm (show l ≠ k from hl)))
      ((hclk k).frontier_subset hyF)
  have hGc : IsClosed (f '' Vnᶜ) := (hVo.isClosed_compl.isCompact.image hf).isClosed
  refine ⟨(f '' Vnᶜ)ᶜ, hGc.isOpen_compl, fun ⟨y, hy, hyq⟩ => hy (hfibV y hyq), ?_⟩
  rintro w ⟨hwN, hwB⟩
  have hfibw : ∀ y, f y = w → y ∈ Vn := fun y hy => by
    by_contra hyV
    exact hwN ⟨y, hyV, hy⟩
  have hrc : ContinuousOn (fun z => ((C.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
      (C.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) O := fun z hz =>
    ((hOprop z hz).2.1.continuousAt).continuousWithinAt
  have hopen := hrc.isOpen_inter_preimage hO (isOpen_Iio (a := (0 : ℝ)))
  constructor
  · rintro ⟨y, ⟨hyM, -⟩, hyw⟩
    by_contra hneg
    push Not at hneg
    have hyV := hfibw y hyw
    rw [hVn] at hyV
    have hry : ((C.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (C.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 < 0 := by
      rw [← hbase y, hyw]
      exact hneg
    have hyint : y ∈ interior (zspDomain P.toLocalChartFamily P.zero k C.E) := by
      rw [mem_interior]
      exact ⟨_, fun z hz => ((hOprop z hz.1).2.2).mpr (le_of_lt hz.2), hopen, hyV.1, hry⟩
    exact hyM (interior_mono (C.zspDomain_subset_zeroUnion k) hyint)
  · intro hpos
    obtain ⟨y, hyw⟩ := honto w hwB
    have hyV := hfibw y hyw
    rw [hVn] at hyV
    have hry : 0 ≤ ((C.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (C.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 := by
      rw [← hbase y, hyw]
      exact hpos
    refine ⟨y, ⟨fun hyi => ?_, by rw [mem_preimage, hyw]; exact hwB⟩, hyw⟩
    obtain ⟨l, hl⟩ := mem_iUnion.mp (interior_subset hyi)
    have hlk : l = k := by
      by_contra hlk
      exact (mem_iInter₂.mp hyV.2 l hlk) hl
    rw [hlk] at hl
    have hyZ := ((hOprop y hyV.1).2.2).mp hl
    have hr0 : ((C.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (C.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 = 0 := le_antisymm hyZ hry
    have hv := (hOprop y hyV.1).1
    have hv0 : 0 < (C.E y (.inr (.inr (.inr (.inl k))))).snd := by nlinarith
    have hyF : y ∈ zspFace P.toLocalChartFamily P.zero k C.E := by
      refine ⟨by nlinarith, ?_⟩
      rw [sub_eq_zero, div_eq_iff hv0.ne'] at hr0
      exact hr0
    exact hfrk k (hfr ▸ hyF) hyi

def circleParam (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    ℝ² → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  Classical.choose (C.toChain.finalBase_circle_chart C.rough i)

theorem circle_param_coord (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) {y : X}
    (hy : y ∈ circleChartDomain P.toLocalChartAtlas i) :
    C.toChain.circleChartCoord i y ∈ ball (0 : ℝ²) (11 / 2 * 1) ∧
      C.circleParam i (C.toChain.circleChartCoord i y) =
        (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E y) := by
  obtain ⟨-, -, hout⟩ := Classical.choose_spec (C.toChain.finalBase_circle_chart C.rough i)
  have hV := C.toChain.circle_mem_patch_of_domain5 i hy.1 hy.2
  have hff := C.toChain.factor 0 y
  have hW : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E y) ∈
      C.toChain.finalBase 0 ∩ markedCondition (gafCircleVector P.toLocalChartAtlas i)
        (gafCircleMarker P.toLocalChartAtlas i) (ρ i.1) 1 := by
    rw [hff]
    refine ⟨⟨_, mem_iUnion.mpr ⟨i, hV⟩, rfl⟩, ?_, ?_⟩
    · rw [(C.toChain.theta_retains_circle i _).2]
      exact hV.2.1
    · rw [(C.toChain.theta_retains_circle i _).1]
      exact hV.2.2
  exact hout _ hW

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {cadj : ℝ}

theorem slim_local_domain (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (k : P.zero.finite_centres.toFinset) {q : X}
    (hq : q ∈ frontier (zspDomain P.toLocalChartFamily P.zero k C.E)) :
    ∃ N : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      C.slimMap q ∈ N ∧
      ∀ w ∈ N ∩ C.slimBs, (w ∈ C.slimC3 ↔ 0 ≤ zspBaseFun P k w) :=
  C.toStageChainWithPlanes.local_domain hεr C.continuous_slimMap
    (fun w hw => C.toStageChainWithPlanes.slim_onto w hw.1) k
    (fun _ hy => C.toStageChainWithPlanes.whole_fibre hεr 2 k hq hy)
    (C.baseFun_slimMap k)

theorem circle_local_domain (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (k : P.zero.finite_centres.toFinset) {q : X}
    (hq : q ∈ frontier (zspDomain P.toLocalChartFamily P.zero k C.E)) :
    ∃ N : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E q) ∈ N ∧
      ∀ w ∈ N ∩ (C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas),
        (w ∈ (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
            (C.toChain.E p)) '' ((interior C.zeroUnion)ᶜ ∩
              (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
                (C.toChain.E p)) ⁻¹'
                  (C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas)) ↔
          0 ≤ zspBaseFun P k w) :=
  C.toStageChainWithPlanes.local_domain hεr
    ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection.continuous.comp
      C.toChain.stage_smooth.2.2.continuous)
    (fun w hw => C.toStageChainWithPlanes.circle_onto w hw.1) k
    (fun _ hy => C.toStageChainWithPlanes.whole_fibre hεr 0 k hq hy)
    (C.toChain.zero_base_function 0 k).1

theorem circle_face_chart (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (k : P.zero.finite_centres.toFinset) {q : X}
    (hqF : q ∈ zspFace P.toLocalChartFamily P.zero k C.E)
    (hqR : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E q) ∈
      circleRatio P.toLocalChartAtlas) :
    ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      q ∈ circleChartDomain P.toLocalChartAtlas i ∧
      (∀ y ∈ circleChartDomain P.toLocalChartAtlas i,
        C.toChain.circleChartCoord i y ∈ ball (0 : ℝ²) (11 / 2 * 1) ∧
        C.circleParam i (C.toChain.circleChartCoord i y) =
          (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E y)) ∧
      DifferentiableAt ℝ (fun t => zspBaseFun P k (C.circleParam i t))
        (C.toChain.circleChartCoord i q) ∧
      fderiv ℝ (fun t => zspBaseFun P k (C.circleParam i t))
        (C.toChain.circleChartCoord i q) ≠ 0 ∧
      zspBaseFun P k (C.circleParam i (C.toChain.circleChartCoord i q)) = 0 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hqR
  have hπ : ∀ y, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection y = y :=
    gafStageQ_zero_starProjection P.toLocalChartAtlas
  have h1 : (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero q +
      (1 : ℝ) • C.toChain.E q = C.toChain.E q := by
    rw [sub_self, zero_smul, zero_add, one_smul]
  have hm := hi.1
  have hr := hi.2
  rw [hπ] at hm hr
  obtain ⟨hqb, hqη, -⟩ := C.toChain.circle C.c_two_lt i q 1 ⟨zero_le_one, le_rfl⟩
    (by rw [h1]; exact hm) (by rw [h1]; exact hr.le)
  have hY : q ∈ circleChartDomain P.toLocalChartAtlas i := ⟨hqb, by linarith⟩
  have hloc := fun y (hy : y ∈ circleChartDomain P.toLocalChartAtlas i) =>
    C.toStageChainWithPlanes.circle_param_coord i hy
  obtain ⟨-, -, -, -, -, -, O, hO, hFO, hOprop, hdne⟩ := C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k
  have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have hvq : 0 < (C.E q (.inr (.inr (.inr (.inl k))))).snd := by
    have := (hOprop q (hFO hqF)).1
    nlinarith
  have hbase : ∀ y, zspBaseFun P k
      ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E y)) =
      ((C.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (C.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 :=
    (C.toChain.zero_base_function 0 k).1
  have hfq := (hloc q hY).2
  have hzero : zspBaseFun P k
      ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E q)) = 0 := by
    rw [hbase q, hqF.2, mul_div_assoc, div_self hvq.ne', mul_one, sub_self]
  have hbk : ContDiffAt ℝ ∞ (zspBaseFun P k)
      ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E q)) := by
    refine zero_base_function_smooth _ _ ?_
    rw [gafStageQ_starProjection_zeroTag P 0 k]
    exact hvq.ne'
  have hψ : DifferentiableAt ℝ (C.circleParam i) (C.toChain.circleChartCoord i q) :=
    (((Classical.choose_spec (C.toChain.finalBase_circle_chart C.rough i)).1).contDiffAt
      (isOpen_ball.mem_nhds (hloc q hY).1)).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (fun t => zspBaseFun P k (C.circleParam i t))
      (C.toChain.circleChartCoord i q) := by
    have hb' : DifferentiableAt ℝ (zspBaseFun P k)
        (C.circleParam i (C.toChain.circleChartCoord i q)) := by
      rw [hfq]
      exact hbk.differentiableAt (by simp)
    exact hb'.comp _ hψ
  have heq : (fun y => ((C.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
      (C.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) =ᶠ[𝓝 q]
      (fun t => zspBaseFun P k (C.circleParam i t)) ∘
        C.toChain.circleChartCoord i := by
    filter_upwards [(isOpen_circleChartDomain P.toLocalChartAtlas i).mem_nhds hY] with y hy
    exact ((congrArg (zspBaseFun P k) (hloc y hy).2).trans (hbase y)).symm
  have hg : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (C.toChain.circleChartCoord i) q :=
    (((((ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inl i)).comp (gafStageQ P.toLocalChartFamily P.zero 0).starProjection).contDiff
        |>.comp_contMDiff C.toChain.stage_smooth.2.2) q).mdifferentiableAt (by simp)
  refine ⟨i, hY, hloc, hh, fderiv_ne_zero_of_eventuallyEq_comp heq hg hh (hdne q hqF), ?_⟩
  rw [hfq]
  exact hzero

end StageChainWithAdjustmentBound

theorem base_domains {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (k : P.zero.finite_centres.toFinset) {q : X}
    (hq : q ∈ frontier (zspDomain P.toLocalChartFamily P.zero k C.E)) :
    (∃ N : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      C.slimMap q ∈ N ∧ ∀ w ∈ N ∩ C.slimBs,
        (w ∈ C.slimC3 ↔
          0 ≤ zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k w)) ∧
    ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E q) ∈
        circleRatio P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas →
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
        q ∈ circleChartDomain
          P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas i ∧
        fderiv ℝ (fun t => zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
          (C.circleParam i t)) (C.toChain.circleChartCoord i q) ≠ 0) := by
  have hfr := (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).2.2.1
  refine ⟨C.slim_local_domain hεr k hq, fun hR => ?_⟩
  obtain ⟨i, hY, -, -, hne, -⟩ := C.circle_face_chart hεr k (hfr ▸ hq) hR
  exact ⟨i, hY, hne⟩

end DifferentialGeometry.Geometry.Collapse
