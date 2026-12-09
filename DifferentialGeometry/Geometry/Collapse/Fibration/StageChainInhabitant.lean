module

public import DifferentialGeometry.Geometry.Collapse.DihedralLocalChartFamily
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyPEmpty
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainCentresEmpty
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainRow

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

attribute [local instance] dihedralTinyMetricSpace

section Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

theorem gafCloudEnlarged_eq_empty (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s
    b' s' ε γc βc Lmax τ γ δ εr e T V)
    {st : Fin 3} (h : gafStageCentres P st = ∅) :
    gafCloudEnlarged P.toLocalChartFamily P.zero st = ∅ := by
  have hcore : gafStageEnlargement P.toLocalChartFamily P.zero st = ∅ := by
    fin_cases st
    · refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨j, -⟩ := hp
      have hj := (Set.Finite.mem_toFinset _).mp j.2
      simp only [gafStageCentres] at h
      simp_all
    · refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨j, -⟩ := hp
      have hj := (Set.Finite.mem_toFinset _).mp j.2
      simp only [gafStageCentres] at h
      simp_all
    · refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨j, -⟩ := hp
      have hj := (Set.Finite.mem_toFinset _).mp j.2
      simp only [gafStageCentres] at h
      simp_all
  simp [gafCloudEnlarged, hcore]

theorem isEmpty_chain_of_isEmpty [IsEmpty X]
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (Kj : ℕ) (Ξ Γ S eg c cw : Fin 3 → ℝ) : IsEmpty (StageChain P Kj Ξ Γ S eg c cw) :=
  ⟨fun C => IsEmpty.false (C.sel 0 0)⟩

end Generic

section PEmpty

local instance metricSpacePEmpty : MetricSpace PEmpty.{1} :=
  (MetricSpace.induced (PEmpty.elim : PEmpty.{1} → ℝ) (fun x => x.elim)
    inferInstance).replaceTopology (by ext s; simp only [Set.eq_empty_of_isEmpty s, isOpen_empty])

local instance chartedSpacePEmpty : ChartedSpace E3 PEmpty.{1} :=
  ChartedSpace.empty E3 PEmpty.{1}

theorem isEmpty_chain_pempty {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
    (P : LocalChartAtlas PEmpty.{1} metricPEmpty (fun a => a.elim) (fun a => a.elim)
      (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (Kj : ℕ) (Ξ Γ S eg c cw : Fin 3 → ℝ) : IsEmpty (StageChain P Kj Ξ Γ S eg c cw) :=
  isEmpty_chain_of_isEmpty P Kj Ξ Γ S eg c cw

end PEmpty

abbrev dihedralTinyZeroCurvatureEdgeFamily :
    LocalChartFamilyWithZeroCurvatureAndEdgeSections dihedralZeroSource dihedralTinyMetric dihedralTiny_hmetric
      dihedralTinyRho dihedralTinyRho_pos 0 (fun _ => 0) 1 0 0 0 0 0 0 0 0 0 0 0
      (4 * (10 + 2 * (2000000 * 1) + 1 / 3)) 0 0 (1 / 2) 0 (1 / 100) 1600000000 1600000000 0 0 0 :=
  dihedralChartFamilyWithZeroCurvatureAndEdgeSections (fun _ _ _ => by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl

abbrev dihedralTinyStdBase :
    LocalChartAtlas dihedralZeroSource dihedralTinyMetric dihedralTiny_hmetric
      dihedralTinyRho dihedralTinyRho_pos 0 (fun _ => 0) 1 0 0 0 0 0 0 0 0 0 0 0
      (4 * (10 + 2 * (2000000 * 1) + 1 / 3)) 0 0 (1 / 2) 0 (1 / 100) 1600000000 1600000000 :=
  dihedralTinyZeroCurvatureEdgeFamily.toLocalChartAtlas

theorem dihedralTinyStd_stageCentres (st : Fin 3) :
    gafStageCentres dihedralTinyStdBase st = ∅ := by
  fin_cases st <;> rfl

theorem dihedralTinyStd_cloud (st : Fin 3) :
    gafCloud dihedralTinyStdBase.toLocalChartFamily dihedralTinyStdBase.zero st = ∅ :=
  gafCloud_eq_empty dihedralTinyStdBase (dihedralTinyStd_stageCentres st)

theorem dihedralTinyStd_cloudEnlarged (st : Fin 3) :
    gafCloudEnlarged dihedralTinyStdBase.toLocalChartFamily dihedralTinyStdBase.zero st =
      ∅ :=
  gafCloudEnlarged_eq_empty dihedralTinyStdBase (dihedralTinyStd_stageCentres st)

theorem dihedralTinyStd_std :
    (0 : ℝ) ≤ 0 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 / 100 ∧ (0 : ℝ) ≤ 1 / 100 ∧
      1000000 * (1 : ℝ) * 0 < 1 / 100000 ∧
      4 * (10 + 2 * (2000000 * (1 : ℝ)) + 1 / 3) ≤ 4 * (10 + 2 * (2000000 * 1) + 1 / 3) ∧
      (1 / 100 : ℝ) < 1 / 40 ∧ 1600 * (1000000 * (1 : ℝ)) ≤ 1600000000 ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 / 100 ∧ (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by
  norm_num

theorem exists_inactive_chain (Kj : ℕ) (cw : Fin 3 → ℝ) :
    ∃ (Ξ Γ S eg c : Fin 3 → ℝ) (C : StageChain dihedralTinyStdBase Kj Ξ Γ S eg c cw),
      (∀ st, ∃ h, C.slot st = .inactive h) ∧
      C.E = cgpGlobalMap dihedralTinyStdBase.toLocalChartFamily dihedralTinyStdBase.zero ∧
      ∀ p, C.scale p = dihedralTinyRho p := by
  obtain ⟨-, Ξ, c, Γ, S, eg, -, -, -, -, -, -, -, hnum⟩ := chain_choice Kj one_pos
  have hc : ∀ st x, x ∉ gafCloud dihedralTinyStdBase.toLocalChartFamily
      dihedralTinyStdBase.zero st := fun st x => by
    rw [dihedralTinyStd_cloud st]; exact notMem_empty x
  let C : StageChain dihedralTinyStdBase Kj (fun j => Ξ j (Γ j)) Γ S eg c cw :=
    {
      sel := fun _ _ => dihedralTinyBase
      plane := fun _ _ => ⊥
      conditions := {
        std := dihedralTinyStd_std
        numbers := hnum
        hsel := fun st x hx => by
          rw [dihedralTinyStd_cloudEnlarged st] at hx
          exact absurd hx (notMem_empty x)
        test0 := ⟨fun x hx => absurd hx (hc 0 x), fun _ _ x hx => absurd hx (hc 0 x),
          fun x hx => absurd hx (hc 0 x), fun x hx => absurd hx (hc 0 x),
          fun x hx => absurd hx (hc 0 x)⟩
        test1 := ⟨fun x hx => absurd hx (hc 1 x), fun _ _ x hx => absurd hx (hc 1 x),
          fun x hx => absurd hx (hc 1 x), fun x hx => absurd hx (hc 1 x)⟩
        test2 := ⟨fun x hx => absurd hx (hc 2 x), fun _ _ x hx => absurd hx (hc 2 x),
          fun x hx => absurd hx (hc 2 x), fun x hx => absurd hx (hc 2 x)⟩
      }
      slot := fun st => .inactive (dihedralTinyStd_stageCentres st) }
  have hid := C.inactive_stage_id
  have hE : C.E = cgpGlobalMap dihedralTinyStdBase.toLocalChartFamily
      dihedralTinyStdBase.zero := by
    rw [StageChain.E, StageChain.g₂, StageChain.g₁, hid.1 _ rfl, hid.2.1 _ rfl, hid.2.2 _ rfl]
    rfl
  refine ⟨fun j => Ξ j (Γ j), Γ, S, eg, c, C, fun st => ⟨_, rfl⟩, hE, fun p => ?_⟩
  rw [StageChain.scale, hE]
  exact gafScaleMarker_globalMap _ _ p

theorem exists_stage_output_dihedralTiny (st : Fin 3) (Kj : ℕ) {Ξ : ℝ} (hΞ : 0 < Ξ)
    (hΞ1 : Ξ ≤ 1 / 10) :
    ∃ cw : ℝ, 0 ≤ cw ∧ ∀ (sel : BlockSpace (fun _ : GlobalBlockIndex
        dihedralTinyStdBase.toLocalChartFamily dihedralTinyStdBase.zero => ℝ²) →
          dihedralZeroSource)
      (plane : BlockSpace (fun _ : GlobalBlockIndex dihedralTinyStdBase.toLocalChartFamily
        dihedralTinyStdBase.zero => ℝ²) → Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex
          dihedralTinyStdBase.toLocalChartFamily dihedralTinyStdBase.zero => ℝ²)))
      (sg : ℝ),
      Nonempty (CloudManifold (gafStageDim st) Kj Ξ cw
        (gafCloud dihedralTinyStdBase.toLocalChartFamily dihedralTinyStdBase.zero st)
        (gafCloudEnlarged dihedralTinyStdBase.toLocalChartFamily dihedralTinyStdBase.zero
          st) (fun x => sg * dihedralTinyRho (sel x)) plane) := by
  obtain ⟨cw, hcw, δ₀, hδ₀, hout⟩ := exists_cloudManifold (gafStageDim st) Kj 1 Ξ le_rfl hΞ
    hΞ1
  refine ⟨cw, hcw, fun sel plane sg => ?_⟩
  have hS := dihedralTinyStd_cloud st
  have hT := dihedralTinyStd_cloudEnlarged st
  refine hout _ _ _ (by rw [hS]; exact empty_subset _) (by rw [hS]; exact totallyBounded_empty)
    (fun x => sg * dihedralTinyRho (sel x)) plane
    (fun x hx => absurd hx (by rw [hS]; exact notMem_empty x)) 1 1 δ₀ one_pos
    (fun x hx => absurd hx (by rw [hS]; exact notMem_empty x))
    (fun x hx => absurd hx (by rw [hS]; exact notMem_empty x)) hδ₀ le_rfl
    (fun x hx => absurd hx (by rw [hT]; exact notMem_empty x))
    (fun x hx => absurd hx (by rw [hS]; exact notMem_empty x))

theorem exists_active_chain (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (C : StageChain dihedralTinyStdBase Kj Ξ Γ S eg c cw),
      (∀ st, ∃ O, C.slot st = .active O) ∧
      C.E = cgpGlobalMap dihedralTinyStdBase.toLocalChartFamily dihedralTinyStdBase.zero ∧
      ∀ p, C.scale p = dihedralTinyRho p := by
  obtain ⟨-, Ξ, c, Γ, S, eg, -, -, -, -, -, -, -, hnum⟩ := chain_choice Kj one_pos
  obtain ⟨hpos, hv₁, hc₀, hd₁, -, -, hv₂, hc₁, hd₂, -, -, -, -, -⟩ := id hnum
  have hC := gafCutoffConstant_nonneg
  have hD := one_le_gafDerivativeBound
  obtain ⟨hΞ₀, hS₀, -, he₀⟩ := hpos 0
  obtain ⟨hΞ₁, hS₁, -, he₁⟩ := hpos 1
  obtain ⟨hΞ₂, hS₂, -, he₂⟩ := hpos 2
  have hcp₀ : 0 < c 0 := lt_of_le_of_lt (by positivity) hv₁
  have hcp₁ : 0 < c 1 := lt_of_le_of_lt (by positivity) hv₂
  have hΞle : ∀ j, Ξ j (Γ j) ≤ 1 / 10 := by
    intro j
    fin_cases j
    · have h1 : 0 ≤ 5 / 3 * Ξ 0 (Γ 0) * S 0 * gafCutoffConstant * gafDerivativeBound := by
        positivity
      have h2 : Ξ 0 (Γ 0) ≤ Ξ 0 (Γ 0) * gafDerivativeBound := le_mul_of_one_le_right hΞ₀.le hD
      change Ξ 0 (Γ 0) ≤ 1 / 10
      linarith
    · have h1 : 0 ≤ (5 / 3 * Ξ 1 (Γ 1) * S 1 + (1 + Ξ 1 (Γ 1)) * c 0) * gafCutoffConstant *
          (gafDerivativeBound + c 0) := by positivity
      have h2 : Ξ 1 (Γ 1) ≤ Ξ 1 (Γ 1) * (gafDerivativeBound + c 0) :=
        le_mul_of_one_le_right hΞ₁.le (by linarith)
      change Ξ 1 (Γ 1) ≤ 1 / 10
      linarith
    · have h1 : 0 ≤ (5 / 3 * Ξ 2 (Γ 2) * S 2 + (1 + Ξ 2 (Γ 2)) * c 1) * gafCutoffConstant *
          (gafDerivativeBound + c 1) := by positivity
      have h2 : Ξ 2 (Γ 2) ≤ Ξ 2 (Γ 2) * (gafDerivativeBound + c 1) :=
        le_mul_of_one_le_right hΞ₂.le (by linarith)
      change Ξ 2 (Γ 2) ≤ 1 / 10
      linarith
  choose cw hcw hout using fun j : Fin 3 =>
    exists_stage_output_dihedralTiny j Kj ((hpos j).1) (hΞle j)
  have hc : ∀ st x, x ∉ gafCloud dihedralTinyStdBase.toLocalChartFamily
      dihedralTinyStdBase.zero st := fun st x => by
    rw [dihedralTinyStd_cloud st]; exact notMem_empty x
  let C : StageChain dihedralTinyStdBase Kj (fun j => Ξ j (Γ j)) Γ S eg c cw :=
    {
      sel := fun _ _ => dihedralTinyBase
      plane := fun _ _ => ⊥
      conditions := {
        std := dihedralTinyStd_std
        numbers := hnum
        hsel := fun st x hx => by
          rw [dihedralTinyStd_cloudEnlarged st] at hx
          exact absurd hx (notMem_empty x)
        test0 := ⟨fun x hx => absurd hx (hc 0 x), fun _ _ x hx => absurd hx (hc 0 x),
          fun x hx => absurd hx (hc 0 x), fun x hx => absurd hx (hc 0 x),
          fun x hx => absurd hx (hc 0 x)⟩
        test1 := ⟨fun x hx => absurd hx (hc 1 x), fun _ _ x hx => absurd hx (hc 1 x),
          fun x hx => absurd hx (hc 1 x), fun x hx => absurd hx (hc 1 x)⟩
        test2 := ⟨fun x hx => absurd hx (hc 2 x), fun _ _ x hx => absurd hx (hc 2 x),
          fun x hx => absurd hx (hc 2 x), fun x hx => absurd hx (hc 2 x)⟩
      }
      slot := fun st => .active (hout st (fun _ => dihedralTinyBase) (fun _ => ⊥) (S st)).some }
  have hid := C.empty_family_stage_id
  have hE : C.E = cgpGlobalMap dihedralTinyStdBase.toLocalChartFamily
      dihedralTinyStdBase.zero := by
    rw [StageChain.E, StageChain.g₂, StageChain.g₁, hid.1 rfl, hid.2.1 rfl, hid.2.2 rfl]
    rfl
  refine ⟨fun j => Ξ j (Γ j), Γ, S, eg, c, cw, C, fun st => ⟨_, rfl⟩, hE, fun p => ?_⟩
  rw [StageChain.scale, hE]
  exact gafScaleMarker_globalMap _ _ p

theorem core_dihedralTiny (Kj : ℕ) (cw : Fin 3 → ℝ) :
    ∃ (Ξ Γ S eg c : Fin 3 → ℝ) (C : StageChain dihedralTinyStdBase Kj Ξ Γ S eg c cw),
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex dihedralTinyStdBase.toLocalChartFamily
        dihedralTinyStdBase.zero => ℝ²)) ∞ C.E ∧
      (∀ p, ‖C.E p - cgpGlobalMap dihedralTinyStdBase.toLocalChartFamily
        dihedralTinyStdBase.zero p‖ < c 2 * dihedralTinyRho p) ∧
      (∃ Hd : ℝ, Hd < c 2 ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.E p w -
        mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap dihedralTinyStdBase.toLocalChartFamily
          dihedralTinyStdBase.zero) p w‖ ≤
            Hd * Real.sqrt (dihedralTinyMetric.inner p w w)) ∧
      ∀ p, 0 < C.scale p := by
  obtain ⟨Ξ, Γ, S, eg, c, C, -, -, -⟩ := exists_inactive_chain Kj cw
  exact ⟨Ξ, Γ, S, eg, c, C, C.stage_smooth.2.2, C.stage_error_lt.2.2, C.stage_derivative_lt.2.2,
    fun p => (C.scale_pos p).2⟩

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

namespace StageChain

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem E_eq_globalMap_of_centres_empty (C : StageChain P Kj Ξ Γ S eg c cw)
    (h : ∀ st, gafStageCentres P st = ∅) : C.E = cgpGlobalMap P.toLocalChartFamily P.zero := by
  have h0 := C.stageOut_eq_stageIn_of_centres_empty (h 0)
  have h1 := C.stageOut_eq_stageIn_of_centres_empty (h 1)
  have h2 := C.stageOut_eq_stageIn_of_centres_empty (h 2)
  change C.g₁ = cgpGlobalMap P.toLocalChartFamily P.zero at h0
  change C.g₂ = C.g₁ at h1
  change C.E = C.g₂ at h2
  rw [h2, h1, h0]

end StageChain

attribute [local instance] dihedralTinyMetricSpace

theorem dihedralTiny_active_empty_stages (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (C : StageChain dihedralTinyStdBase Kj Ξ Γ S eg c cw),
      (∀ st, ∃ O, C.slot st = StageSlot.active O) ∧
      (∀ st, C.stageOut st = C.stageIn st) ∧
      (∀ st, (C.slot st).zeroSet = ∅) ∧
      (∀ st, C.markedBase st = ∅) ∧ (∀ st, C.finalBase st = ∅) ∧
      (∀ st, gafStagePlateau dihedralTinyStdBase st = ∅) ∧
      (∀ st, gafStageDomain5 dihedralTinyStdBase st = ∅) ∧
      C.E = cgpGlobalMap dihedralTinyStdBase.toLocalChartFamily
        dihedralTinyStdBase.zero := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, C, hact, -, -⟩ := exists_active_chain Kj
  exact ⟨Ξ, Γ, S, eg, c, cw, C, hact,
    fun st => C.stageOut_eq_stageIn_of_centres_empty (dihedralTinyStd_stageCentres st),
    fun st => C.zeroSet_eq_empty_of_centres_empty (dihedralTinyStd_stageCentres st),
    fun st => C.markedBase_eq_empty_of_centres_empty (dihedralTinyStd_stageCentres st),
    fun st => C.finalBase_eq_empty_of_centres_empty (dihedralTinyStd_stageCentres st),
    fun st => StageChain.plateau_eq_empty_of_inactive (dihedralTinyStd_stageCentres st),
    fun st => domain5_eq_empty_of_centres_empty _ (dihedralTinyStd_stageCentres st),
    C.E_eq_globalMap_of_centres_empty dihedralTinyStd_stageCentres⟩

end DifferentialGeometry.Geometry.Collapse
