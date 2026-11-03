module

public import DifferentialGeometry.Geometry.Fibration.StageChain
public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarBallExterior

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

namespace StageSlot

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {st : Fin 3} {Kj : ℕ} {sel : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X}
  {plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
    Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))}
  {Ξ sg cw : ℝ}

def zeroSet : StageSlot P st Kj sel plane Ξ sg cw →
    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
  | .active O => O.zeroSet
  | .inactive _ => ∅

theorem zeroSet_active (O : CloudManifold (gafStageDim st) Kj Ξ cw
    (gafCloud P.toLocalChartFamily P.zero st) (gafCloudEnlarged P.toLocalChartFamily P.zero st)
    (fun x => sg * ρ (sel x)) plane) :
    (StageSlot.active O : StageSlot P st Kj sel plane Ξ sg cw).zeroSet = O.zeroSet := rfl

end StageSlot

def gafStageCutoff (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V) (st : Fin 3) :
    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ :=
  ![markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
      (gafCircleMarker P),
    gafStageTwoCutoff P.toLocalChartFamily P.zero, gafStageThreeCutoff P.toLocalChartFamily P.zero]
    st

def gafStagePlateau (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V) (st : Fin 3) : Set X :=
  ![{p | ∃ j : P.toLocalChartFamily.circle.finite_centres.toFinset,
        p ∈ ball j.1 (200 * ρ j.1) ∧ ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6},
    {p | ∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 6 * Δ ∧ cgpHeight P.toLocalChartFamily p < 6 * Δ},
    {p | ∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)}]
    st

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

def stageIn (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) :
    X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  ![cgpGlobalMap P.toLocalChartFamily P.zero, C.g₁, C.g₂] st

def stageOut (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) :
    X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  ![C.g₁, C.g₂, C.E] st

def stageMap (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) :
    X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.stageOut st p)

theorem stageOut_eq_adjust (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) (p : X) :
    C.stageOut st p = adjustmentMap (gafStageQ P.toLocalChartFamily P.zero st)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero st).starProjection ((C.slot st).map y))
      (gafStageCutoff P st) (C.stageIn st p) := by
  fin_cases st <;> rfl

theorem cutoff_eq_one_of_plateau (C : StageChain P Kj Ξ Γ S eg c cw) {st : Fin 3} {p : X}
    (hp : p ∈ gafStagePlateau P st) : gafStageCutoff P st (C.stageIn st p) = 1 := by
  have cb := C.cutoff_bindings
  fin_cases st
  · exact cb.1.2.2.1 p hp
  · exact cb.2.1.2.2.1 p hp
  · exact cb.2.2.2.2.1 p hp

theorem stage_input_mem_omega (C : StageChain P Kj Ξ Γ S eg c cw) {st : Fin 3} {p : X}
    (hp : gafStageCutoff P st (C.stageIn st p) ≠ 0) :
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st ∧
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.stageIn st p) ∈
        ball ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p))
          (S st * ρ (C.sel st ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p)))) ∧
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.stageIn st p) ∈
        cloudDomain (gafCloud P.toLocalChartFamily P.zero st) (fun x => S st * ρ (C.sel st x)) := by
  have hsupp : C.stageIn st p ∈ tsupport (gafStageCutoff P st) :=
    subset_tsupport _ (Function.mem_support.mpr hp)
  have key : (gafStageQ P.toLocalChartFamily P.zero st).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero st ∧
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.stageIn st p) ∈
        ball ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p))
          (S st * ρ (C.sel st ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p)))) := by
    have tube := C.stage_input_mem_tube p
    fin_cases st
    · exact tube.1 hsupp
    · exact tube.2.1 hsupp
    · exact tube.2.2 hsupp
  exact ⟨key.1, key.2, mem_cloudDomain_of_mem key.1 key.2⟩

theorem cloud_subset_stageQ (st : Fin 3) :
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, x ∈ gafStageQ P.toLocalChartFamily P.zero st := by
  rintro x ⟨q, -, rfl⟩
  rw [← gafStageQ_starProjection_globalMap]
  exact Submodule.starProjection_apply_mem _ _

theorem plane_le_stageQ (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) :
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
      C.plane st x ≤ gafStageQ P.toLocalChartFamily P.zero st := by
  intro x hx
  fin_cases st
  · exact (C.test0.1 x hx).2
  · exact (C.test1.1 x hx).2
  · exact (C.test2.1 x hx).2

theorem starProjection_adjust_of_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Q : Submodule ℝ H) [Q.HasOrthogonalProjection] (a : H → H)
    (ψ : H → ℝ) {y : H} (hψ : ψ y = 1) :
    Q.starProjection (adjustmentMap Q (fun z => Q.starProjection (a z)) ψ y) =
      Q.starProjection (a (Q.starProjection y)) := by
  rw [adjustmentMap_apply, hψ, one_smul, map_add, map_sub,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem Q _),
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem Q _)]
  abel

theorem plat (C : StageChain P Kj Ξ Γ S eg c cw) {st : Fin 3}
    {O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st) (gafCloud P.toLocalChartFamily P.zero st)
      (gafCloudEnlarged P.toLocalChartFamily P.zero st) (fun x => S st * ρ (C.sel st x))
      (C.plane st)}
    (hO : C.slot st = .active O) {p : X} (hp : p ∈ gafStagePlateau P st) :
    ∃ hz : (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.stageIn st p) ∈
        cloudDomain (gafCloud P.toLocalChartFamily P.zero st) (fun x => S st * ρ (C.sel st x)),
      C.stageMap st p = (O.p ⟨_, hz⟩ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily
        P.zero => ℝ²)) ∧ C.stageMap st p ∈ O.zeroSet := by
  have h1 := C.cutoff_eq_one_of_plateau hp
  have hz := (C.stage_input_mem_omega (st := st) (p := p) (by rw [h1]; exact one_ne_zero)).2.2
  refine ⟨hz, ?_⟩
  have hval : C.stageMap st p = (O.p ⟨_, hz⟩ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily
      P.zero => ℝ²)) := by
    rw [stageMap, C.stageOut_eq_adjust st p,
      starProjection_adjust_of_one _ (C.slot st).map _ h1, hO]
    exact O.projected_nearest_eq_native _ (cloud_subset_stageQ st) (C.plane_le_stageQ st)
      _ hz
  refine ⟨hval, ?_⟩
  rw [hval]
  exact (O.p ⟨_, hz⟩).2

theorem plat_mem_zeroSet (C : StageChain P Kj Ξ Γ S eg c cw) {st : Fin 3} {p : X}
    (hp : p ∈ gafStagePlateau P st) : C.stageMap st p ∈ (C.slot st).zeroSet := by
  cases hO : C.slot st with
  | active O =>
    exact (C.plat hO hp).2.2
  | inactive h =>
    exfalso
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

theorem stageMap_contMDiff (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (C.stageMap st) := by
  have hout : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero =>
      ℝ²)) ∞ (C.stageOut st) := by
    have hs := C.stage_smooth
    exact Topology.PiecewiseLinear.forall_three_of_zero_one_two (Q := fun i =>
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
        (C.stageOut i)) hs.1 hs.2.1 hs.2.2 st
  exact (gafStageQ P.toLocalChartFamily P.zero st).starProjection.contDiff.contMDiff.comp hout

theorem plateau_eq_empty_of_inactive {st : Fin 3} (h : gafStageCentres P st = ∅) :
    gafStagePlateau P st = ∅ := by
  refine Topology.PiecewiseLinear.forall_three_of_zero_one_two (Q := fun i =>
    gafStageCentres P i = ∅ → gafStagePlateau P i = ∅) ?_ ?_ ?_ st h
  · intro h
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨j, -⟩ := hp
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    have h' : P.circle.centres = ∅ := h
    exact Set.eq_empty_iff_forall_notMem.mp h' _ hj
  · intro h
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨j, -⟩ := hp
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    have h' : P.edge.centres = ∅ := h
    exact Set.eq_empty_iff_forall_notMem.mp h' _ hj
  · intro h
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨j, -⟩ := hp
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    have h' : P.slim.centres = ∅ := h
    exact Set.eq_empty_iff_forall_notMem.mp h' _ hj

theorem stageOut_eq_stageIn_of_inactive (C : StageChain P Kj Ξ Γ S eg c cw) {st : Fin 3}
    {h : gafStageCentres P st = ∅} (hO : C.slot st = .inactive h) (p : X) :
    C.stageOut st p = C.stageIn st p := by
  have hid := C.inactive_stage_id
  exact Topology.PiecewiseLinear.forall_three_of_zero_one_two (Q := fun i =>
    ∀ h : gafStageCentres P i = ∅, C.slot i = .inactive h →
      C.stageOut i p = C.stageIn i p)
    (fun h hO => congrFun (hid.1 h hO) _)
    (fun h hO => congrFun (hid.2.1 h hO) _)
    (fun h hO => congrFun (hid.2.2 h hO) _) st h hO

end StageChain

end DifferentialGeometry.Geometry.Collapse
