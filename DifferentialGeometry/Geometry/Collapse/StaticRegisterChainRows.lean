module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdpBlocks
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainNumbers
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeScaleBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedTransferStages

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace StageChain

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

def rowsAxis (C : StageChain P Kj Ξ Γ S eg c cw) : X → ℝ :=
  fun p => EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p))

def rowsHeight (C : StageChain P Kj Ξ Γ S eg c cw) : X → ℝ :=
  fun p => C.rowsAxis p / C.scale p

def rowsStageMap (C : StageChain P Kj Ξ Γ S eg c cw) (j : Fin 3) :
    X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  fun p => (gafStageQ P.toLocalChartFamily P.zero j).starProjection (C.E p)

end StageChain

section

open Set Function Metric Filter
open scoped ContDiff _root_.Topology
open DifferentialGeometry.Analysis

theorem boundaryChain_choice (Kj : ℕ) {cadj bcut κ L₀ : ℝ} (hcadj : 0 < cadj)
    (hb : 0 ≤ bcut) (hκ : 0 < κ) (hL : 0 ≤ L₀) :
    ∃ (Ξf : Fin 3 → ℝ → ℝ) (Ξ c Γ Sg eg : Fin 3 → ℝ),
      (∀ j, Ξ j = Ξf j (Γ j) ∧ 0 < Γ j ∧ Γ j < 1 ∧ 0 < Ξ j ∧ Ξ j < 1 / 10 ∧
        smoothingModulusAt (gafStageDim j) Kj (5 / 3) (Ξf j) (Γ j) ∧
        Γ j * ((80 * (5 / 3) + 31) * (Ξf j (Γ j))⁻¹ + 2) < 1 ∧ 0 < Sg j ∧
        Sg j < Ξ j / 10000 ∧ Sg j < Γ j / 200 ∧ 128 * (Ξ j)⁻¹ * Sg j ≤ 1 / 5 ∧ 0 < eg j ∧
        eg j < 1 / 100 ∧ eg j < Γ j * Sg j / 100 ∧ eg j < Sg j / 1000 ∧ 0 < c j ∧
        c j ≤ 1 / 512) ∧
      Sg 0 < Γ 0 ^ 3 / (100 * tcpGraphConst) ∧ Sg 1 < Γ 1 ^ 3 / (100 * egpGraphConst) ∧
      Sg 2 < Γ 2 ^ 3 / (100 * sgpGraphBound) ∧ c 0 ≤ c 1 ∧ c 1 ≤ c 2 ∧ c 2 < cadj ∧
      ∀ cw : Fin 3 → ℝ, (∀ j, 0 ≤ cw j) →
      ((∀ j, 0 < Ξ j ∧ 0 < Sg j ∧ 128 * (Ξ j)⁻¹ * Sg j ≤ 1 / 5 ∧ 0 ≤ eg j ∧
          Sg j ≤ Ξ j / 10000 ∧ 0 ≤ cw j) ∧
        5 / 3 * Ξ 0 * Sg 0 < c 0 ∧ c 0 ≤ 1 / 512 ∧
        (5 / 3 * Ξ 0 * Sg 0 * bcut * L₀ + Ξ 0 * L₀ + eg 0) < c 0 ∧
        c 0 ≤ 4 * κ / 5 ∧ c 0 ≤ 3 * Sg 1 / 10 ∧
        (c 0 + (5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0)) < c 1 ∧ c 1 ≤ 1 / 512 ∧
        ((5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0) * bcut * (L₀ + c 0) +
            Ξ 1 * (L₀ + c 0) + eg 1 + 2 * c 0) < c 1 ∧
        c 1 ≤ 4 * κ / 5 ∧ c 1 ≤ 3 * Sg 2 / 10 ∧
        (c 1 + (5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1)) < c 2 ∧ c 2 ≤ 1 / 512 ∧
        ((5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1) * bcut * (L₀ + c 1) +
            Ξ 2 * (L₀ + c 1) + eg 2 + 2 * c 1) < c 2) := by
  choose θ hθ Ξf hΞf using fun st : Fin 3 => shared_modulus (gafStageDim st) Kj
  have hpos : ∀ st Γ, 0 < Γ → Γ < θ st → 0 < Ξf st Γ := fun st Γ hΓ hθΓ => by
    obtain ⟨m, hm⟩ := ((hΞf st).2 Γ hΓ hθΓ).1
    rw [hm]
    positivity
  have hCg : ∀ j, 0 < (![tcpGraphConst, egpGraphConst, sgpGraphBound] : Fin 3 → ℝ) j := by
    intro j
    fin_cases j
    · exact lt_of_lt_of_le one_pos one_le_tcpGraphConst
    · exact edgeGraphBound_pos
    · exact sgpGraphBound_pos
  obtain ⟨c, Γ, S, eg, h⟩ := exists_three_stage_adjustment_choice_below Ξf θ hθ hpos
    (fun st => (hΞf st).1) _ hcadj hb hκ hL (le_refl (1 : ℝ)) hCg
  obtain ⟨hA, hB, hC, hj⟩ := h
  have hΞpos : ∀ j, 0 < Ξf j (Γ j) := fun j => hpos j (Γ j) (hj j).1.2.2.2.1 (hj j).1.1
  have hmo : ∀ j, 128 * (Ξf j (Γ j))⁻¹ * S j ≤ 1 / 5 := fun j => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hSΞ, -⟩ := (hj j).1
    have hΞj := hΞpos j
    have h1 : 128 * (Ξf j (Γ j))⁻¹ * S j ≤ 128 * (Ξf j (Γ j))⁻¹ * (Ξf j (Γ j) / 10000) :=
      mul_le_mul_of_nonneg_left hSΞ.le (mul_nonneg (by norm_num) (inv_nonneg.mpr hΞj.le))
    have h2 : 128 * (Ξf j (Γ j))⁻¹ * (Ξf j (Γ j) / 10000) = 128 / 10000 := by
      rw [show 128 * (Ξf j (Γ j))⁻¹ * (Ξf j (Γ j) / 10000) =
        128 / 10000 * ((Ξf j (Γ j))⁻¹ * Ξf j (Γ j)) by ring, inv_mul_cancel₀ hΞj.ne', mul_one]
    linarith only [h1, h2]
  have hν : ∀ j, eg j ≤ Γ j := fun j => by
    obtain ⟨-, -, -, hΓ, -, -, -, -, -, hS2, -, -, -, -, -, heΓ, -, -⟩ := (hj j).1
    have h' : Γ j * S j ≤ Γ j * 100 := mul_le_mul_of_nonneg_left (by linarith only [hS2]) hΓ.le
    linarith only [h', heΓ]
  have hc0 := (hj 0).1.2.1
  have hc1 := (hj 1).1.2.1
  have hb0 : 0 < 16 * (1 + bcut) * (1 + L₀) :=
    mul_pos (mul_pos (by norm_num) (by linarith only [hb])) (by linarith only [hL])
  have hb1 : 0 < 8 * (1 + L₀) := mul_pos (by norm_num) (by linarith only [hL])
  have ht₀ : (0 : ℝ) ≤ min (3 * S 0 / 10) (min (min (c 0 / (16 * (1 + bcut) * (1 + L₀)))
      ((1 / 2) / (8 * (1 + L₀)))) 1) :=
    le_min (by linarith only [(hj 0).1.2.2.2.2.2.2.2.2.1])
      (le_min (le_min (div_nonneg hc0.le hb0.le) (div_nonneg (by norm_num) hb1.le)) zero_le_one)
  have hS2 : ∀ j, S j ≤ 1 / 2 := fun j => (hj j).1.2.2.2.2.2.2.2.2.2.1.le
  have k₀ := (hj 0).2 0 0 (eg 0) (S 0) le_rfl ht₀ le_rfl ht₀ (hν 0) (hS2 0)
  have k₀v := k₀.1
  have k₀d := k₀.2.1
  simp only [mul_zero, add_zero, zero_add] at k₀v k₀d
  have k₁ := (hj 1).2 (c 0) (c 0) (eg 1) (S 1) hc0.le hC.2.1 hc0.le hC.2.1 (hν 1) (hS2 1)
  have k₂ := (hj 2).2 (c 1) (c 1) (eg 2) (S 2) hc1.le hB.2.1 hc1.le hB.2.1 (hν 2) (hS2 2)
  refine ⟨Ξf, fun j => Ξf j (Γ j), c, Γ, S, eg, fun j => ?_, (hj 0).1.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (hj 1).1.2.2.2.2.2.2.2.2.2.2.2.2.1, (hj 2).1.2.2.2.2.2.2.2.2.2.2.2.2.1, hC.1, hB.1, hA.1,
    fun cw hcw => ?_⟩
  · obtain ⟨hθΓ, hcj, hcj1, hΓ, hΓc, hΞ10, -, -, hS, -, hSΞ, hSΓ, -, he, he1, heΓ, heS, -⟩ :=
      (hj j).1
    obtain ⟨-, hat, hint, -⟩ := (hΞf j).2 (Γ j) hΓ hθΓ
    have hc512 : c j ≤ 1 / 512 := by
      fin_cases j
      · exact hC.2.2.2.2
      · exact hB.2.2.2.2
      · exact hA.2.2.le
    exact ⟨rfl, hΓ, by linarith only [hΓc, hcj1], hΞpos j, hΞ10, hat, hint, hS, hSΞ, hSΓ,
      hmo j, he, he1, heΓ, heS, hcj, hc512⟩
  · exact ⟨fun j => ⟨hΞpos j, (hj j).1.2.2.2.2.2.2.2.2.1, hmo j,
        (hj j).1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.le, (hj j).1.2.2.2.2.2.2.2.2.2.2.1.le, hcw j⟩,
      k₀v, hC.2.2.2.2, k₀d, hC.2.2.1, hC.2.1.trans (min_le_left _ _), k₁.1, hB.2.2.2.2, k₁.2.1,
      hB.2.2.1, hB.2.1.trans (min_le_left _ _), k₂.1, hA.2.2.le, k₂.2.1⟩
end

structure ClosedChainRowsSource (K : ℕ) {T : ClosedStaticThresholds (earlyDataShared K)}
    (R : ClosedStaticRegister (earlyDataShared K) T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ) where
  F : ClosedFamilyInstanceDensity K R M δ εr Λz
  sel : Fin 3 → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex F.family.toLocalChartFamily F.family.zero => ℝ²) → M.X
  hsel : ∀ st, ∀ x ∈ gafCloudEnlarged F.family.toLocalChartFamily F.family.zero st,
    cgpProjMap F.family.toLocalChartFamily F.family.zero
      (gafStageTags F.family.toLocalChartFamily F.family.zero st) (sel st x) = x
  chain : StageChain F.family.toLocalChartAtlas K
    (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig R.stage.e R.stage.c
    (stageCwAt R.stage)
  chain_sel : chain.sel = sel

namespace ClosedChainRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

def adj (S : ClosedChainRowsSource K R M δ εr Λz) :
    M.X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex S.F.family.toLocalChartFamily S.F.family.zero => ℝ²) :=
  S.chain.E

def scale (S : ClosedChainRowsSource K R M δ εr Λz) : M.X → ℝ :=
  S.chain.scale

def axis (S : ClosedChainRowsSource K R M δ εr Λz) : M.X → ℝ :=
  S.chain.rowsAxis

def height (S : ClosedChainRowsSource K R M δ εr Λz) : M.X → ℝ :=
  S.chain.rowsHeight

def stageMap (S : ClosedChainRowsSource K R M δ εr Λz) (j : Fin 3) :
    M.X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex S.F.family.toLocalChartFamily S.F.family.zero => ℝ²) :=
  S.chain.rowsStageMap j

theorem height_eq (S : ClosedChainRowsSource K R M δ εr Λz) :
    S.height = fun p => S.axis p / S.scale p :=
  rfl

theorem stageMap_eq (S : ClosedChainRowsSource K R M δ εr Λz) (j : Fin 3) :
    S.stageMap j = fun p =>
      (gafStageQ S.F.family.toLocalChartFamily S.F.family.zero j).starProjection (S.adj p) :=
  rfl

theorem smooth (S : ClosedChainRowsSource K R M δ εr Λz) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.axis ∧ ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.scale ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.height := by
  exact rowsSmooth S.chain
where
  rowsSmooth {X : Type} [MetricSpace X] [ChartedSpace E3 X]
      [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X]
      {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ}
      {Δ σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
      {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
      {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
      (C : StageChain P Kj Ξ Γ S eg c cw) :
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ C.rowsAxis ∧
        ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ C.scale ∧
        ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ C.rowsHeight := by
    have h := C.contMDiff_height_scale_and_normalized_coordinates
    exact ⟨h.1, h.2.1, h.2.2.2.1⟩

theorem axis_value (S : ClosedChainRowsSource K R M δ εr Λz) (p : M.X) :
    |S.axis p - cgpEdgeMarker S.F.family.toLocalChartFamily p * S.F.family.edge.smoothing p| <
      R.stage.c 2 * S.F.ρ p :=
  (S.chain.heightAxis_value p).1

theorem scale_value (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (S : ClosedChainRowsSource K R M δ εr Λz) (p : M.X) :
    |S.scale p - S.F.ρ p| ≤
      closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.scale.Λ * S.F.ρ p := by
  have hed := (S.chain.scale_bounds (P := S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections)
    (stageCwAt_nonneg R.stage 0) R.stage.sig_zero_le).2
  have hdom := R.stage.chain_scaleConstant_le hNb hcw
  have hΛ : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
  exact (hed p).2.1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hΛ) (S.F.ρ_pos p).le)

theorem scale_deriv (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (S : ClosedChainRowsSource K R M δ εr Λz) (p : M.X) (v : TangentSpace 𝓘(ℝ, E3) p) :
    |mvfderiv 𝓘(ℝ, E3) S.scale p v| ≤
      closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.scale.Λ *
        Real.sqrt (M.gX.inner p v v) := by
  have hed := (S.chain.scale_bounds (P := S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections)
    (stageCwAt_nonneg R.stage 0) R.stage.sig_zero_le).2
  have hdom := R.stage.chain_scaleConstant_le hNb hcw
  have hΛ : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
  exact ((hed p).2.2.1 v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hΛ) (Real.sqrt_nonneg _))

theorem facts (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (S : ClosedChainRowsSource K R M δ εr Λz) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.axis ∧ ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.scale ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.height ∧
      ∀ p : M.X, 0 < S.scale p ∧
        |S.axis p - cgpEdgeMarker S.F.family.toLocalChartFamily p *
            S.F.family.edge.smoothing p| < R.stage.c 2 * S.F.ρ p ∧
        |S.scale p - S.F.ρ p| ≤
          closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.scale.Λ * S.F.ρ p ∧
        ∀ v : TangentSpace 𝓘(ℝ, E3) p, |mvfderiv 𝓘(ℝ, E3) S.scale p v| ≤
          closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.scale.Λ *
            Real.sqrt (M.gX.inner p v v) := by
  have h := S.smooth
  exact ⟨h.1, h.2.1, h.2.2, fun p => ⟨(S.chain.scale_pos p).2, S.axis_value p,
    S.scale_value hNb hcw p, S.scale_deriv hNb hcw p⟩⟩

end ClosedChainRowsSource

end DifferentialGeometry.Geometry.Collapse
