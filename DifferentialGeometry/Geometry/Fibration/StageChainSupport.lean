module

public import DifferentialGeometry.Geometry.Fibration.StageChainLater
public import DifferentialGeometry.Geometry.Fibration.ZeroDomainIsotopy
public import DifferentialGeometry.Topology.Homeomorph.LevelIsotopy
public import DifferentialGeometry.Geometry.Fibration.StageChainWitness

@[expose] public section

section StageChainCentresEmptySource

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

theorem domain5_eq_empty_of_centres_empty (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K
    σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V) {st : Fin 3} (h : gafStageCentres P st = ∅) :
    gafStageDomain5 P st = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  fin_cases st
  · obtain ⟨j, -⟩ := hp
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    have h' : P.circle.centres = ∅ := h
    exact Set.eq_empty_iff_forall_notMem.mp h' _ hj
  · obtain ⟨j, -⟩ := hp
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    have h' : P.edge.centres = ∅ := h
    exact Set.eq_empty_iff_forall_notMem.mp h' _ hj
  · obtain ⟨j, -⟩ := hp
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    have h' : P.slim.centres = ∅ := h
    exact Set.eq_empty_iff_forall_notMem.mp h' _ hj

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem stageCutoff_eq_zero_of_centres_empty (C : StageChain P Kj Ξ Γ S eg c cw)
    {st : Fin 3} (h : gafStageCentres P st = ∅) (p : X) :
    gafStageCutoff P st (C.stageIn st p) = 0 := by
  by_contra hne
  have hx := (C.stage_input_mem_omega hne).1
  rw [gafCloud_eq_empty P h] at hx
  exact hx

theorem stageOut_eq_stageIn_of_centres_empty (C : StageChain P Kj Ξ Γ S eg c cw)
    {st : Fin 3} (h : gafStageCentres P st = ∅) : C.stageOut st = C.stageIn st := by
  funext p
  rw [C.stageOut_eq_adjust st p, adjustmentMap_apply,
    C.stageCutoff_eq_zero_of_centres_empty h p, zero_smul, add_zero]

theorem stageMap_of_centres_empty (C : StageChain P Kj Ξ Γ S eg c cw) {st : Fin 3}
    (h : gafStageCentres P st = ∅) (p : X) :
    C.stageMap st p =
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.stageIn st p) := by
  unfold stageMap
  rw [C.stageOut_eq_stageIn_of_centres_empty h]

theorem zeroSet_subset_tube (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ (C.slot st).zeroSet) :
    ∃ y ∈ gafCloud P.toLocalChartFamily P.zero st,
      w ∈ ball y (20 * (Ξ st)⁻¹ * (S st * ρ (C.sel st y))) := by
  cases hO : C.slot st with
  | active O =>
    rw [hO, StageSlot.zeroSet_active] at hw
    obtain ⟨y, hy, hwy⟩ := exists_selected_mem_ball O hw
    exact ⟨y, O.I_subset hy, hwy⟩
  | inactive h =>
    rw [hO] at hw
    exact absurd hw (Set.notMem_empty w)

theorem zeroSet_eq_empty_of_centres_empty (C : StageChain P Kj Ξ Γ S eg c cw) {st : Fin 3}
    (h : gafStageCentres P st = ∅) : (C.slot st).zeroSet = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
  obtain ⟨y, hy, -⟩ := C.zeroSet_subset_tube st hw
  rw [gafCloud_eq_empty P h] at hy
  exact hy

theorem markedPatch_eq_empty_of_centres_empty (C : StageChain P Kj Ξ Γ S eg c cw)
    {st : Fin 3} (h : gafStageCentres P st = ∅) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (u : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] E)
    (v : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) (R ℓ : ℝ) :
    markedPatch (C.slot st).zeroSet u v R ℓ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
  have hw' : w ∈ (C.slot st).zeroSet := hw.1
  rw [C.zeroSet_eq_empty_of_centres_empty h] at hw'
  exact hw'

theorem markedBase_eq_empty_of_centres_empty (C : StageChain P Kj Ξ Γ S eg c cw)
    {st : Fin 3} (h : gafStageCentres P st = ∅) : C.markedBase st = ∅ := by
  refine Set.eq_empty_of_subset_empty ?_
  have hsub : C.markedBase st ⊆ (C.slot st).zeroSet := by
    fin_cases st
    · change (⋃ j, C.circlePatch j) ⊆ (C.slot 0).zeroSet
      exact Set.iUnion_subset fun j w hw => hw.1
    · change (⋃ j, C.edgePatch j) ⊆ (C.slot 1).zeroSet
      exact Set.iUnion_subset fun j w hw => hw.1
    · change (⋃ j, C.slimPatch j) ⊆ (C.slot 2).zeroSet
      exact Set.iUnion_subset fun j w hw => hw.1
  exact hsub.trans (C.zeroSet_eq_empty_of_centres_empty h).le

theorem finalBase_eq_empty_of_centres_empty (C : StageChain P Kj Ξ Γ S eg c cw)
    {st : Fin 3} (h : gafStageCentres P st = ∅) : C.finalBase st = ∅ := by
  unfold finalBase
  rw [C.markedBase_eq_empty_of_centres_empty h, Set.image_empty]

theorem rfDomain_eq_empty_of_centres_empty (C : StageChain P Kj Ξ Γ S eg c cw)
    {st : Fin 3} (h : gafStageCentres P st = ∅) :
    gafStagePlateau P st ∩ C.stageMap st ⁻¹' C.markedBase st = ∅ := by
  rw [plateau_eq_empty_of_inactive h, Set.empty_inter]

end StageChain

end DifferentialGeometry.Geometry.Collapse
end
end StageChainCentresEmptySource

section ZeroDomainIsotopySupportedSource

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

def zspIsoFamily (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) : ℝ × X → ℝ :=
  fun q => zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q.2) +
    Real.smoothTransition q.1 *
      (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q.2) *
        (zeroBlockRadialFunctional L Z k (f q.2) + 2 / 5 -
          (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q.2)) - 2 / 5

theorem supported_isotopy_kernel
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ f)
    (hF : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ (cgpGlobalMap L Z))
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        cgpGlobalMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)
    {Hd : ℝ} (hHd : Hd < 1 / 100) (hder : ∀ p (W : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) f p W - mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p W‖ ≤
        Hd * Real.sqrt (g.inner p W W))
    (hεr : εr < 1 / 2) (he : e < 1 / 40) :
    ∃ (K' : Set X) (Φ : ℝ → X ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ X),
      IsCompact K' ∧
      (∀ x ∈ K', 39 / 100 < (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ∧
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x < 41 / 100) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞ (fun q : ℝ × X => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ t x, x ∉ K' → Φ t x = x) ∧
      Φ 1 '' {z | (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
        zspDomain L Z k f ∧
      Φ 1 '' {z | (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z = 2 / 5} =
        zspFace L Z k f := by
  obtain ⟨hηc, -, -, -, -⟩ := zsp_radial_facts Z k
  obtain ⟨hsub, hlev1⟩ := zsp_sublevel_eq L Z k f hδ₀ hZE he
  have hh0 := contMDiff_zspH0 Z k
  have hk := contMDiff_zspK L Z k f hf
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, ℝ) ∞ (zspIsoFamily L Z k f) :=
    ((hh0.comp contMDiff_snd).add
      ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
        (hk.comp contMDiff_snd))).sub contMDiff_const
  have hB : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, ℝ) ∞ (fun _ : ℝ × X => (1 : ℝ)) :=
    contMDiff_const
  have hτ : ∀ t : ℝ, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    fun t => ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hlevq : ∀ q : ℝ × X, zspIsoFamily L Z k f q = 0 →
      zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q.2) +
        Real.smoothTransition q.1 *
          (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q.2) *
            (zeroBlockRadialFunctional L Z k (f q.2) + 2 / 5 -
              (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q.2)) = 2 / 5 := by
    intro q hq
    unfold zspIsoFamily at hq
    linarith
  have hloc : ∀ q : ℝ × X, zspIsoFamily L Z k f q = 0 →
      |(Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial q.2 - 2 / 5| < 1 / 500 := by
    intro q hq
    refine zsp_level_location (hτ q.1) (fun h1 h2 => ?_) (hlevq q hq)
    have hqc := zsp_q_close L Z k f hZE (p := q.2) ⟨by linarith, by linarith⟩
    linarith
  have htrans : ∀ q : ℝ × X, zspIsoFamily L Z k f q = 0 →
      0 ≤ (fun _ : ℝ × X => (1 : ℝ)) q →
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => zspIsoFamily L Z k f (q.1, y)) q.2) := by
    rintro q hq -
    have hsurj := zsp_level_transversal L Z k f hf hF hδ₀ hZE hHd hder hεr (hτ q.1)
      (hlevq q hq)
    have hd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z =>
        zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
          Real.smoothTransition q.1 *
            (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
              (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
                (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))) q.2 :=
      ((hh0.add (contMDiff_const.mul hk)) q.2).mdifferentiableAt (by simp)
    have hm := (hd.hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓘(ℝ, E3)) (I' := 𝓘(ℝ, ℝ))
      (2 / 5 : ℝ) q.2)).mfderiv
    have heq : (fun y => zspIsoFamily L Z k f (q.1, y)) = (fun z =>
        zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
          Real.smoothTransition q.1 *
            (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
              (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
                (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))) -
        fun _ => (2 / 5 : ℝ) := rfl
    rw [heq, hm]
    intro y
    obtain ⟨v, hv⟩ := hsurj y
    refine ⟨v, ?_⟩
    exact (sub_zero _).trans hv
  have hS : IsCompact ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial ⁻¹'
      Icc (398 / 1000 : ℝ) (402 / 1000)) := (isClosed_Icc.preimage hηc).isCompact
  have hN : IsOpen ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial ⁻¹'
      Ioo (39 / 100 : ℝ) (41 / 100)) := isOpen_Ioo.preimage hηc
  have hSN : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial ⁻¹'
      Icc (398 / 1000 : ℝ) (402 / 1000) ⊆
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial ⁻¹'
        Ioo (39 / 100 : ℝ) (41 / 100) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hWS : ∀ q : ℝ × X, zspIsoFamily L Z k f q = 0 →
      0 ≤ (fun _ : ℝ × X => (1 : ℝ)) q →
      q.2 ∈ (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial ⁻¹'
        Icc (398 / 1000 : ℝ) (402 / 1000) := by
    rintro q hq -
    obtain ⟨h1, h2⟩ := abs_lt.mp (hloc q hq)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨K', Φ₂, hK', hK'N, hΦs, hΦ0, hΦid, hΦW, -⟩ :=
    DifferentialGeometry.Analysis.ODE.exists_isotopy_regularSublevel_smooth hΨ hB htrans
      (fun q _ h1 => absurd h1 one_ne_zero) hS hWS hN hSN
  have hΦc : Continuous fun q : ℝ × X => Φ₂ 0 q.1 q.2 :=
    (hΦs.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)).continuous
  have hΦ0' : ∀ x, Φ₂ 0 0 x = x := fun x => by rw [hΦ0]; rfl
  have hlevt : ∀ t, Φ₂ 0 t '' {x | zspIsoFamily L Z k f (0, x) = 0} =
      {x | zspIsoFamily L Z k f (t, x) = 0} := by
    intro t
    have h := hΦW 0 t
    simp only [zero_le_one, and_true] at h
    exact h
  have hsubt := (DifferentialGeometry.Topology.level_sign_and_image_sublevel_of_isotopy
    (M := X) (P := ℝ) (p₀ := (0 : ℝ)) (Ψ := zspIsoFamily L Z k f) hΨ.continuous
    (fun x => hΦc.comp (continuous_id.prodMk continuous_const))
    hΦ0' (fun t => (Φ₂ 0 t).injective) (fun t => (Φ₂ 0 t).surjective)
    hlevt (1 : ℝ)).2
  have hs0 : ∀ x, zspIsoFamily L Z k f (0, x) =
      zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x) - 2 / 5 := by
    intro x
    simp only [zspIsoFamily, Real.smoothTransition.zero, zero_mul, add_zero]
  have hs1 : ∀ x, zspIsoFamily L Z k f (1, x) =
      zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x) +
        zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x) *
          (zeroBlockRadialFunctional L Z k (f x) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x) - 2 / 5 := by
    intro x
    simp only [zspIsoFamily, Real.smoothTransition.one, one_mul]
  refine ⟨K', fun t => Φ₂ 0 t, hK', fun x hx => hK'N hx,
    hΦs.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd),
    hΦ0', fun t x hx => hΦid 0 t x hx, ?_, ?_⟩
  · rw [← hsub]
    have h1 : {z | (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
        {x | zspIsoFamily L Z k f (0, x) ≤ 0} := by
      ext x
      simp only [mem_ofPred_eq, hs0, sub_nonpos]
      exact standardSmoothRamp_le_iff.symm
    have h2 : {z | zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) ≤ 2 / 5} =
        {x | zspIsoFamily L Z k f (1, x) ≤ 0} := by
      ext x
      simp only [mem_ofPred_eq, hs1, sub_nonpos]
    rw [h1, h2]
    exact hsubt
  · rw [← hlev1]
    have h1 : {z | (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z = 2 / 5} =
        {x | zspIsoFamily L Z k f (0, x) = 0} := by
      ext x
      simp only [mem_ofPred_eq, hs0, sub_eq_zero]
      exact standardSmoothRamp_eq_iff.symm
    have h2 : {z | zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) = 2 / 5} =
        {x | zspIsoFamily L Z k f (1, x) = 0} := by
      ext x
      simp only [mem_ofPred_eq, hs1, sub_eq_zero]
    rw [h1, h2]
    exact hlevt 1

end DifferentialGeometry.Geometry.Collapse
end
end ZeroDomainIsotopySupportedSource

section SupportScaleComparisonSource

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a}

theorem cgpMarkerDomain_le
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΔ : 1 ≤ Δ)
    (a : RetainedMarkerIndex L) : cgpMarkerDomain L a ≤ 1000000 * Δ := by
  rcases a with j | j | j
  · change (200 : ℝ) ≤ 1000000 * Δ
    linarith
  · exact le_rfl
  · change 100 * Δ ≤ 1000000 * Δ
    linarith

theorem cgpMarker_domain_scale
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΔ : 1 ≤ Δ)
    (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (a : RetainedMarkerIndex L) :
    ∀ q ∈ closedBall (cgpMarkerCentre L a) (cgpMarkerDomain L a * ρ (cgpMarkerCentre L a)),
      3 * ρ (cgpMarkerCentre L a) / 4 ≤ ρ q ∧ ρ q ≤ 5 * ρ (cgpMarkerCentre L a) / 4 := by
  intro q hq
  have hsmall' : ((Real.toNNReal Λ : NNReal) : ℝ) * cgpMarkerDomain L a ≤ 1 / 4 := by
    rw [Real.coe_toNNReal _ hΛ]
    exact (mul_le_mul_of_nonneg_left (cgpMarkerDomain_le L hΔ a) hΛ).trans hsmall
  exact scale_bounds_on_closedBall L.lipschitz_scale (hρ _) hsmall' hq

theorem tsupport_cgpMarkerCutoff_subset
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc) (hΔ : 0 < Δ)
    (a : RetainedMarkerIndex L) :
    tsupport (cgpMarkerCutoff L a) ⊆
      closedBall (cgpMarkerCentre L a) (cgpMarkerDomain L a * ρ (cgpMarkerCentre L a)) := by
  refine (closure_mono fun p hp => cgpMarkerCutoff_ne_zero L hΔ a p hp).trans ?_
  exact closure_ball_subset_closedBall

theorem gafCloudEnlarged_two_preimages
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (st : Fin 3) :
    ∀ x ∈ gafCloudEnlarged L Z st, ∀ q q' : X,
      cgpProjMap L Z (gafStageTags L Z st) q = x → cgpProjMap L Z (gafStageTags L Z st) q' = x →
      3 / 5 * ρ q ≤ ρ q' ∧ ρ q' ≤ 5 / 3 * ρ q := by
  classical
  intro x hx q q' hq hq'
  have : Nonempty X := ⟨q⟩
  let sel : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → X := fun y =>
    if y = x then q else Classical.epsilon (fun p => cgpProjMap L Z (gafStageTags L Z st) p = y)
  have hsel : ∀ y ∈ gafCloudEnlarged L Z st, cgpProjMap L Z (gafStageTags L Z st) (sel y) = y := by
    intro y hy
    by_cases hyx : y = x
    · simp only [sel, hyx, ↓reduceIte]
      exact hq
    · simp only [sel, hyx, ↓reduceIte]
      obtain ⟨p, -, hp⟩ := hy
      exact Classical.epsilon_spec (p := fun p => cgpProjMap L Z (gafStageTags L Z st) p = y)
        ⟨p, hp⟩
  have hselx : sel x = q := by simp only [sel, ↓reduceIte]
  have h := gafCloudEnlarged_preimage_ratio L Z hΔ hΛ hsmall st sel hsel x hx q'
    (by rw [gafStageQ_starProjection_globalMap]; exact hq')
  rw [hselx] at h
  have hq0 := hρ q
  have hq'0 := hρ q'
  constructor <;> nlinarith [h.1, h.2]

theorem support_scale_comparison
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) :
    (∀ a : RetainedMarkerIndex P.toLocalChartFamily,
      ∀ q ∈ closedBall (cgpMarkerCentre P.toLocalChartFamily a)
        (cgpMarkerDomain P.toLocalChartFamily a * ρ (cgpMarkerCentre P.toLocalChartFamily a)),
      3 * ρ (cgpMarkerCentre P.toLocalChartFamily a) / 4 ≤ ρ q ∧
        ρ q ≤ 5 * ρ (cgpMarkerCentre P.toLocalChartFamily a) / 4) ∧
    (∀ a : RetainedMarkerIndex P.toLocalChartFamily,
      tsupport (cgpMarkerCutoff P.toLocalChartFamily a) ⊆
        closedBall (cgpMarkerCentre P.toLocalChartFamily a)
          (cgpMarkerDomain P.toLocalChartFamily a * ρ (cgpMarkerCentre P.toLocalChartFamily a))) ∧
    (∀ a p, 0 < cgpMarker P.toLocalChartFamily P.zero a
        (cgpGlobalMap P.toLocalChartFamily P.zero p) →
      3 * ρ (cgpMarkerCentre P.toLocalChartFamily a) / 4 ≤ ρ p ∧
        ρ p ≤ 5 * ρ (cgpMarkerCentre P.toLocalChartFamily a) / 4) ∧
    (∀ p ∈ cgpRetainedCloud P.toLocalChartFamily, ∃ a,
      cgpMarker P.toLocalChartFamily P.zero a (cgpGlobalMap P.toLocalChartFamily P.zero p) =
        ρ (cgpMarkerCentre P.toLocalChartFamily a)) ∧
    (∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
      ∃ a : RetainedMarkerIndex P.toLocalChartFamily,
        blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) x =
          ρ (cgpMarkerCentre P.toLocalChartFamily a)) ∧
    (∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st, ∀ q q' : X,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st) q = x →
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st) q' =
        x →
      3 / 5 * ρ q ≤ ρ q' ∧ ρ q' ≤ 5 / 3 * ρ q) ∧
    (∀ sg : ℝ, 0 ≤ sg → sg ≤ 1 / 2 → ∀ p ∈ cgpRetainedCloud P.toLocalChartFamily,
      ∀ q ∈ cgpRetainedCloud P.toLocalChartFamily,
      |sg * ρ q - sg * ρ p| ≤ 2 * (dist (cgpGlobalMap P.toLocalChartFamily P.zero p)
        (cgpGlobalMap P.toLocalChartFamily P.zero q) + sg * ρ p)) ∧
    (∀ (st : Fin 3) (sel : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X),
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
        cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
          (sel x) = x) →
      ∀ sg L' : ℝ, 0 ≤ sg → 0 ≤ L' → L' * sg ≤ 1 / 5 →
      ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
      ∀ y ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
        dist y x ≤ L' * max (sg * ρ (sel y)) (sg * ρ (sel x)) →
        sg * ρ (sel x) / (5 / 3) ≤ sg * ρ (sel y) ∧ sg * ρ (sel y) ≤ (5 / 3) * (sg * ρ (sel x)))
      ∧
    ∀ p q : X, |ρ p - ρ q| ≤ dist (cgpGlobalMap P.toLocalChartFamily P.zero p)
      (cgpGlobalMap P.toLocalChartFamily P.zero q) := by
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨hAS, hfull, hrad⟩ := retained_cloud_marker_radius_bounds P.toLocalChartFamily P.zero hΔ hσs hσs1 hΛ hsmall
  have h07 := retained_cloud_radius_comparison P.toLocalChartFamily P.zero hΔ hσs hσs1 hΛ hsmall (L' := 0) (sg := 0)
    le_rfl le_rfl (by norm_num)
  refine ⟨fun a => cgpMarker_domain_scale P.toLocalChartFamily hΔ hΛ hsmall a,
    fun a => tsupport_cgpMarkerCutoff_subset P.toLocalChartFamily hΔ0 a, hAS, hfull,
    fun st => ?_, fun st => gafCloudEnlarged_two_preimages P.toLocalChartFamily P.zero hΔ hΛ
      hsmall st, hrad,
    fun st sel hsel sg L' hsg hL' hLsg => gafCloud_mcb P.toLocalChartFamily P.zero hΔ hΛ hsmall
      st sel hsel hsg hL' hLsg, h07.2.2.1⟩
  fin_cases st
  · exact gafCloudEnlarged_fullMarker_zero P
  · exact gafCloudEnlarged_fullMarker_one P.toLocalChartFamily P.zero hΔ hΛ hsmall
  · exact gafCloudEnlarged_fullMarker_two P.toLocalChartFamily P.zero hΔ hΛ hsmall

end DifferentialGeometry.Geometry.Collapse
end
end SupportScaleComparisonSource
