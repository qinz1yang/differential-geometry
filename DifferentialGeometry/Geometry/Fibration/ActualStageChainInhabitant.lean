import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsDihedralInhabitant
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsInhabitants
import DifferentialGeometry.Geometry.Fibration.ActualStageChainRow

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

attribute [local instance] dihedralTinyMetricSpace_CHI

section Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

theorem gafCloudEnlarged_eq_empty_CHI (P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s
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

theorem isEmpty_gaf02Chain_of_isEmpty_CHI [IsEmpty X]
    (P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (Kj : ℕ) (Ξ Γ S eg c cw : Fin 3 → ℝ) : IsEmpty (Gaf02Chain P Kj Ξ Γ S eg c cw) :=
  ⟨fun C => IsEmpty.false (C.sel 0 0)⟩

end Generic

section PEmpty

attribute [local instance] nezero_finrank_euclideanThree_LC87

local instance metricSpacePEmpty_CHI : MetricSpace PEmpty.{1} :=
  (MetricSpace.induced (PEmpty.elim : PEmpty.{1} → ℝ) (fun x => x.elim)
    inferInstance).replaceTopology (by ext s; simp only [Set.eq_empty_of_isEmpty s, isOpen_empty])

local instance chartedSpacePEmpty_CHI : ChartedSpace E3 PEmpty.{1} :=
  ChartedSpace.empty E3 PEmpty.{1}

theorem isEmpty_gaf02Chain_pempty_CHI {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
    (P : LocalChartPackets PEmpty.{1} metricPEmpty_FAM (fun a => a.elim) (fun a => a.elim)
      (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (Kj : ℕ) (Ξ Γ S eg c cw : Fin 3 → ℝ) : IsEmpty (Gaf02Chain P Kj Ξ Γ S eg c cw) :=
  isEmpty_gaf02Chain_of_isEmpty_CHI P Kj Ξ Γ S eg c cw

end PEmpty

abbrev dihedralTinyStdPackets_CHI :
    LocalChartPacketsC14 dihedralZeroSource dihedralTinyMetric_CHI dihedralTiny_hmetric_CHI
      dihedralTinyRho_CHI dihedralTinyRho_pos_CHI 0 (fun _ => 0) 1 0 0 0 0 0 0 0 0 0 0 0
      (4 * (10 + 2 * (2000000 * 1) + 1 / 3)) 0 0 (1 / 2) 0 (1 / 100) 1600000000 1600000000 0 0 0 :=
  dihedralTinyPackets_CHI (fun _ _ _ => by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl

abbrev dihedralTinyStdBase_CHI :
    LocalChartPackets dihedralZeroSource dihedralTinyMetric_CHI dihedralTiny_hmetric_CHI
      dihedralTinyRho_CHI dihedralTinyRho_pos_CHI 0 (fun _ => 0) 1 0 0 0 0 0 0 0 0 0 0 0
      (4 * (10 + 2 * (2000000 * 1) + 1 / 3)) 0 0 (1 / 2) 0 (1 / 100) 1600000000 1600000000 :=
  dihedralTinyStdPackets_CHI.toLocalChartPackets

theorem dihedralTinyStd_stageCentres_CHI (st : Fin 3) :
    gafStageCentres dihedralTinyStdBase_CHI st = ∅ := by
  fin_cases st <;> rfl

theorem dihedralTinyStd_cloud_CHI (st : Fin 3) :
    gafCloud dihedralTinyStdBase_CHI.toLocalChartFamily dihedralTinyStdBase_CHI.zero st = ∅ :=
  gafCloud_eq_empty_GAF8 dihedralTinyStdBase_CHI (dihedralTinyStd_stageCentres_CHI st)

theorem dihedralTinyStd_cloudEnlarged_CHI (st : Fin 3) :
    gafCloudEnlarged dihedralTinyStdBase_CHI.toLocalChartFamily dihedralTinyStdBase_CHI.zero st =
      ∅ :=
  gafCloudEnlarged_eq_empty_CHI dihedralTinyStdBase_CHI (dihedralTinyStd_stageCentres_CHI st)

theorem dihedralTinyStd_std_CHI :
    (0 : ℝ) ≤ 0 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 / 100 ∧ (0 : ℝ) ≤ 1 / 100 ∧
      1000000 * (1 : ℝ) * 0 < 1 / 100000 ∧
      4 * (10 + 2 * (2000000 * (1 : ℝ)) + 1 / 3) ≤ 4 * (10 + 2 * (2000000 * 1) + 1 / 3) ∧
      (1 / 100 : ℝ) < 1 / 40 ∧ 1600 * (1000000 * (1 : ℝ)) ≤ 1600000000 ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 / 100 ∧ (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by
  norm_num

theorem exists_gaf02Chain_inactive_CHI (Kj : ℕ) (cw : Fin 3 → ℝ) :
    ∃ (Ξ Γ S eg c : Fin 3 → ℝ) (C : Gaf02Chain dihedralTinyStdBase_CHI Kj Ξ Γ S eg c cw),
      (∀ st, ∃ h, C.slot st = .inactive h) ∧
      C.E = cgpGlobalMap dihedralTinyStdBase_CHI.toLocalChartFamily dihedralTinyStdBase_CHI.zero ∧
      ∀ p, C.scale p = dihedralTinyRho_CHI p := by
  obtain ⟨-, Ξ, c, Γ, S, eg, -, -, -, -, -, -, -, hnum⟩ := gaf02_chain_choice_GAF8 Kj one_pos
  have hc : ∀ st x, x ∉ gafCloud dihedralTinyStdBase_CHI.toLocalChartFamily
      dihedralTinyStdBase_CHI.zero st := fun st x => by
    rw [dihedralTinyStd_cloud_CHI st]; exact notMem_empty x
  let C : Gaf02Chain dihedralTinyStdBase_CHI Kj (fun j => Ξ j (Γ j)) Γ S eg c cw :=
    { std := dihedralTinyStd_std_CHI
      numbers := hnum
      sel := fun _ _ => dihedralTinyBase_CHI
      hsel := fun st x hx => by
        rw [dihedralTinyStd_cloudEnlarged_CHI st] at hx
        exact absurd hx (notMem_empty x)
      plane := fun _ _ => ⊥
      test0 := ⟨fun x hx => absurd hx (hc 0 x), fun _ _ x hx => absurd hx (hc 0 x),
        fun x hx => absurd hx (hc 0 x), fun x hx => absurd hx (hc 0 x),
        fun x hx => absurd hx (hc 0 x)⟩
      test1 := ⟨fun x hx => absurd hx (hc 1 x), fun _ _ x hx => absurd hx (hc 1 x),
        fun x hx => absurd hx (hc 1 x), fun x hx => absurd hx (hc 1 x)⟩
      test2 := ⟨fun x hx => absurd hx (hc 2 x), fun _ _ x hx => absurd hx (hc 2 x),
        fun x hx => absurd hx (hc 2 x), fun x hx => absurd hx (hc 2 x)⟩
      slot := fun st => .inactive (dihedralTinyStd_stageCentres_CHI st) }
  have hid := C.inactive_stage_id
  have hE : C.E = cgpGlobalMap dihedralTinyStdBase_CHI.toLocalChartFamily
      dihedralTinyStdBase_CHI.zero := by
    rw [Gaf02Chain.E, Gaf02Chain.g₂, Gaf02Chain.g₁, hid.1 _ rfl, hid.2.1 _ rfl, hid.2.2 _ rfl]
    rfl
  refine ⟨fun j => Ξ j (Γ j), Γ, S, eg, c, C, fun st => ⟨_, rfl⟩, hE, fun p => ?_⟩
  rw [Gaf02Chain.scale, hE]
  exact gafScaleMarker_globalMap_GAF2 _ _ p

theorem exists_cfs15StageOutput_dihedralTiny_CHI (st : Fin 3) (Kj : ℕ) {Ξ : ℝ} (hΞ : 0 < Ξ)
    (hΞ1 : Ξ ≤ 1 / 10) :
    ∃ cw : ℝ, 0 ≤ cw ∧ ∀ (sel : BlockSpace (fun _ : CGPTag
        dihedralTinyStdBase_CHI.toLocalChartFamily dihedralTinyStdBase_CHI.zero => ℝ²) →
          dihedralZeroSource)
      (plane : BlockSpace (fun _ : CGPTag dihedralTinyStdBase_CHI.toLocalChartFamily
        dihedralTinyStdBase_CHI.zero => ℝ²) → Submodule ℝ (BlockSpace (fun _ : CGPTag
          dihedralTinyStdBase_CHI.toLocalChartFamily dihedralTinyStdBase_CHI.zero => ℝ²)))
      (sg : ℝ),
      Nonempty (Cfs15StageOutput (gafStageDim st) Kj Ξ cw
        (gafCloud dihedralTinyStdBase_CHI.toLocalChartFamily dihedralTinyStdBase_CHI.zero st)
        (gafCloudEnlarged dihedralTinyStdBase_CHI.toLocalChartFamily dihedralTinyStdBase_CHI.zero
          st) (fun x => sg * dihedralTinyRho_CHI (sel x)) plane) := by
  obtain ⟨cw, hcw, δ₀, hδ₀, hout⟩ := exists_cfs15StageOutput_C15 (gafStageDim st) Kj 1 Ξ le_rfl hΞ
    hΞ1
  refine ⟨cw, hcw, fun sel plane sg => ?_⟩
  have hS := dihedralTinyStd_cloud_CHI st
  have hT := dihedralTinyStd_cloudEnlarged_CHI st
  refine hout _ _ _ (by rw [hS]; exact empty_subset _) (by rw [hS]; exact totallyBounded_empty)
    (fun x => sg * dihedralTinyRho_CHI (sel x)) plane
    (fun x hx => absurd hx (by rw [hS]; exact notMem_empty x)) 1 1 δ₀ one_pos
    (fun x hx => absurd hx (by rw [hS]; exact notMem_empty x))
    (fun x hx => absurd hx (by rw [hS]; exact notMem_empty x)) hδ₀ le_rfl
    (fun x hx => absurd hx (by rw [hT]; exact notMem_empty x))
    (fun x hx => absurd hx (by rw [hS]; exact notMem_empty x))

theorem exists_gaf02Chain_active_CHI (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (C : Gaf02Chain dihedralTinyStdBase_CHI Kj Ξ Γ S eg c cw),
      (∀ st, ∃ O, C.slot st = .active O) ∧
      C.E = cgpGlobalMap dihedralTinyStdBase_CHI.toLocalChartFamily dihedralTinyStdBase_CHI.zero ∧
      ∀ p, C.scale p = dihedralTinyRho_CHI p := by
  obtain ⟨-, Ξ, c, Γ, S, eg, -, -, -, -, -, -, -, hnum⟩ := gaf02_chain_choice_GAF8 Kj one_pos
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
    exists_cfs15StageOutput_dihedralTiny_CHI j Kj ((hpos j).1) (hΞle j)
  have hc : ∀ st x, x ∉ gafCloud dihedralTinyStdBase_CHI.toLocalChartFamily
      dihedralTinyStdBase_CHI.zero st := fun st x => by
    rw [dihedralTinyStd_cloud_CHI st]; exact notMem_empty x
  let C : Gaf02Chain dihedralTinyStdBase_CHI Kj (fun j => Ξ j (Γ j)) Γ S eg c cw :=
    { std := dihedralTinyStd_std_CHI
      numbers := hnum
      sel := fun _ _ => dihedralTinyBase_CHI
      hsel := fun st x hx => by
        rw [dihedralTinyStd_cloudEnlarged_CHI st] at hx
        exact absurd hx (notMem_empty x)
      plane := fun _ _ => ⊥
      test0 := ⟨fun x hx => absurd hx (hc 0 x), fun _ _ x hx => absurd hx (hc 0 x),
        fun x hx => absurd hx (hc 0 x), fun x hx => absurd hx (hc 0 x),
        fun x hx => absurd hx (hc 0 x)⟩
      test1 := ⟨fun x hx => absurd hx (hc 1 x), fun _ _ x hx => absurd hx (hc 1 x),
        fun x hx => absurd hx (hc 1 x), fun x hx => absurd hx (hc 1 x)⟩
      test2 := ⟨fun x hx => absurd hx (hc 2 x), fun _ _ x hx => absurd hx (hc 2 x),
        fun x hx => absurd hx (hc 2 x), fun x hx => absurd hx (hc 2 x)⟩
      slot := fun st => .active (hout st (fun _ => dihedralTinyBase_CHI) (fun _ => ⊥) (S st)).some }
  have hid := C.empty_family_stage_id
  have hE : C.E = cgpGlobalMap dihedralTinyStdBase_CHI.toLocalChartFamily
      dihedralTinyStdBase_CHI.zero := by
    rw [Gaf02Chain.E, Gaf02Chain.g₂, Gaf02Chain.g₁, hid.1 rfl, hid.2.1 rfl, hid.2.2 rfl]
    rfl
  refine ⟨fun j => Ξ j (Γ j), Γ, S, eg, c, cw, C, fun st => ⟨_, rfl⟩, hE, fun p => ?_⟩
  rw [Gaf02Chain.scale, hE]
  exact gafScaleMarker_globalMap_GAF2 _ _ p

theorem gaf02_core_dihedralTiny_CHI (Kj : ℕ) (cw : Fin 3 → ℝ) :
    ∃ (Ξ Γ S eg c : Fin 3 → ℝ) (C : Gaf02Chain dihedralTinyStdBase_CHI Kj Ξ Γ S eg c cw),
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : CGPTag dihedralTinyStdBase_CHI.toLocalChartFamily
        dihedralTinyStdBase_CHI.zero => ℝ²)) ∞ C.E ∧
      (∀ p, ‖C.E p - cgpGlobalMap dihedralTinyStdBase_CHI.toLocalChartFamily
        dihedralTinyStdBase_CHI.zero p‖ < c 2 * dihedralTinyRho_CHI p) ∧
      (∃ Hd : ℝ, Hd < c 2 ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.E p w -
        mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap dihedralTinyStdBase_CHI.toLocalChartFamily
          dihedralTinyStdBase_CHI.zero) p w‖ ≤
            Hd * Real.sqrt (dihedralTinyMetric_CHI.inner p w w)) ∧
      ∀ p, 0 < C.scale p := by
  obtain ⟨Ξ, Γ, S, eg, c, C, -, -, -⟩ := exists_gaf02Chain_inactive_CHI Kj cw
  exact ⟨Ξ, Γ, S, eg, c, C, C.stage_smooth.2.2, C.stage_error_lt.2.2, C.stage_derivative_lt.2.2,
    fun p => (C.scale_pos p).2⟩

end DifferentialGeometry.Geometry.Collapse
