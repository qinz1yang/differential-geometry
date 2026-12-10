module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainRealization
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEZeroDomains
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdpBlocksApplications
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdpHeightApplications
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainReplacement
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainRowDihedralInhabitant
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSlimImage
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainZeroFaces
public import DifferentialGeometry.Geometry.Collapse.DihedralLocalChartFamily

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] dihedralTinyMetricSpace

def dihedralRowZ (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4) :
    LocalChartFamilyWithZeroSublevelTypes dihedralZeroSource dihedralTinyMetric dihedralTiny_hmetric
      dihedralTinyRho dihedralTinyRho_pos 0 (dihedralTinyRowBeta β₂) 1200 σs 0 0 0 0 0
      0 0 0 γc 0 Lmax 0 0 (1 / 2) 0 (1 / 100) (1600 * (1000000 * 1200)) (1600 * (1000000 * 1200))
      0 ζ 0 dihedralTinyOrientation :=
  dihedralChartFamilyWithZeroSublevelTypes (dihedralTinyRowBeta_le h) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl

theorem le_twelveHundred : (100 : ℝ) ≤ 1200 := by norm_num

def fdcLc (b : ℝ) : ℝ :=
  if hb : 0 < b ∧ b < 1 / 1000000 then
    (chain_replacement (Δ := 1200) le_twelveHundred hb.1 hb.2).choose
  else 0

theorem exists_dihedralTiny_chain (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralRowZ β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      0 < β₂ ∧ β₂ < 1 / 1000000 ∧ C.x₀ = dihedralTinyBase ∧ 0 < γc ∧ γc ≤ 1 / 100 ∧
        fdcLc β₂ ≤ Lmax := by
  obtain ⟨θ, Ξ, c, Γ, S, eg, cw, hj, -, -, -, σ, η₂, γ₀, ηc, θt, hσ, -, hη₂, hγ₀, -, hηc, hθt,
    -, hrow⟩ := exists_chain_parameters_of_nu Kj (ν := 1 / 20) (cadj := 1 / 100000) (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, -, -, -, heg0, -⟩ := hj 0
  obtain ⟨-, -, -, -, -, -, -, heg1, -⟩ := hj 1
  set β₂ : ℝ := min (min (σ / 3) η₂) (1 / 2000000) with hβ₂def
  have hβ₂ : 0 < β₂ := by positivity
  have hβ₂s : β₂ ≤ 1 / 2000000 := min_le_right _ _
  have hβ₂σ : β₂ ≤ σ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hβ₂η : β₂ ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hβ₂1 : β₂ < 1 / 1000000 := by linarith
  obtain ⟨η₁, Lc₁, η₀₁, θs, Lc₂, η₀₂, hη₁, -, hη₀₁, hθs, -, -, hη₀₂, hrow'⟩ :=
    hrow β₂ hβ₂ hβ₂1 1200 le_rfl
  set A : ℝ := eg 1 / (20 * egpGraphConst) with hAdef
  have hA : 0 < A := div_pos heg1 (mul_pos (by norm_num) edgeGraphBound_pos)
  set mσ : ℝ := min (min (θt ^ 2 / 1000) (A ^ 2 / 10 ^ 8)) (θs ^ 2 / 10 ^ 6) with hmσdef
  have hmσ : 0 < mσ := by positivity
  set σs : ℝ := mσ / 2 with hσsdef
  have hσs : 0 < σs := by positivity
  have hσsm : σs < mσ := half_lt_self hmσ
  have hσs1 : σs ≤ θt ^ 2 / 1000 := hσsm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσs2 : σs ≤ A ^ 2 / 10 ^ 8 := hσsm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσs3 : σs < θs ^ 2 / 10 ^ 6 := hσsm.trans_le (min_le_right _ _)
  set mζ : ℝ := min (min (min (θt ^ 2 / 1000) (A ^ 2 / 10 ^ 8))
    (min (1 / (1000 * (1000000 * 1200))) (θs ^ 2 / 10 ^ 6))) (1 / (100 * (1000000 * 1200)))
    with hmζdef
  have hmζ : 0 < mζ := by positivity
  set ζ : ℝ := mζ / 2 with hζdef
  have hζ : 0 < ζ := by positivity
  have hζm : ζ < mζ := half_lt_self hmζ
  have hζ1 : ζ ≤ θt ^ 2 / 1000 :=
    hζm.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hζ2 : ζ ≤ A ^ 2 / 10 ^ 8 :=
    hζm.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hζ3 : ζ ≤ 1 / (1000 * (1000000 * 1200)) :=
    hζm.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hζ4 : ζ < θs ^ 2 / 10 ^ 6 :=
    hζm.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hζ5 : ζ < 1 / (100 * (1000000 * 1200)) := hζm.trans_le (min_le_right _ _)
  set Lmax : ℝ := max (4 * (10 + 2 * (2000000 * 1200) + 1200 / 3))
    (max σ⁻¹ (max Lc₁ (max Lc₂ (fdcLc β₂)))) with hLdef
  have hL0 : 4 * (10 + 2 * (2000000 * (1200 : ℝ)) + 1200 / 3) ≤ Lmax := le_max_left _ _
  have hL1 : σ⁻¹ ≤ Lmax := (le_max_left _ _).trans (le_max_right _ _)
  have hL2 : Lc₁ ≤ Lmax := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hL3 : Lc₂ ≤ Lmax := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)
  have hLF : fdcLc β₂ ≤ Lmax := (((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨γc, hγc, hγc1, hγcγ⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ 1 / 100 ∧ x ≤ γ₀ :=
    ⟨min γ₀ (1 / 100), lt_min hγ₀ (by norm_num), min_le_right _ _, min_le_left _ _⟩
  have hq : β₂ ≤ 1 / 4 := by linarith
  have hθt2 : (0 : ℝ) ≤ θt ^ 2 / 1000 := by positivity
  obtain ⟨C, hC⟩ := hrow'
    (dihedralRowZ β₂ γc Lmax σs ζ hq).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
    le_rfl (by norm_num) (by norm_num) (by norm_num) hL0 (by norm_num) le_rfl le_rfl (by norm_num)
    le_rfl hθt2
    (by rw [zero_mul]; positivity) (by rw [dihedralTinyRowBeta_three]; norm_num)
    (by rw [dihedralTinyRowBeta_three]; norm_num)
    (by rw [dihedralTinyRowBeta_two]; linarith)
    (by rw [dihedralTinyRowBeta_two]; exact hβ₂η)
    hγ₀.le hγc hγcγ hηc.le hη₁.le (by rw [dihedralTinyRowBeta_one]; exact hη₁.le) hσs
    hσs1
    (by positivity) hζ hζ1 (by positivity) (by norm_num) hL1 (by rw [mul_zero]; exact heg0)
    hη₀₁.le (by norm_num) (by rw [dihedralTinyRowBeta_one]; exact hη₀₁.le) hL2
    (by positivity) (by rw [zero_mul]; positivity) hσs2 (by positivity) hζ2 hζ3 (by positivity)
    (dihedralTinyRowBeta_two β₂) (by rw [dihedralTinyRowBeta_one]; exact hη₀₂.le) hL3
    hσs3 (by positivity) hζ4 hζ5 (by positivity) le_rfl dihedralTinyBase
  exact ⟨fun j => Ξ j (Γ j), Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, hq, C, hβ₂, hβ₂1, hC, hγc,
    hγc1, hLF⟩

theorem fdcLc_eq {b : ℝ} (hb : 0 < b) (hb1 : b < 1 / 1000000) :
    fdcLc b =
      (chain_replacement (Δ := 1200) le_twelveHundred hb hb1).choose := by
  rw [fdcLc, dite_eq_left ⟨hb, hb1⟩]

section Generic

variable {β₂ γc Lmax σs ζ : ℝ}
  (PZ : LocalChartFamilyWithZeroSublevelTypes dihedralZeroSource dihedralTinyMetric dihedralTiny_hmetric
    dihedralTinyRho dihedralTinyRho_pos 0 (dihedralTinyRowBeta β₂) 1200 σs 0 0 0 0 0 0 0
    0 γc 0 Lmax 0 0 (1 / 2) 0 (1 / 100) (1600 * (1000000 * 1200)) (1600 * (1000000 * 1200)) 0 ζ 0
    dihedralTinyOrientation)

theorem dihedralTiny {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} (hβ₂ : 0 < β₂)
    (hβ₂1 : β₂ < 1 / 1000000)
    (C : StageChain PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas Kj Ξ Γ S
      eg c cw) (hLF : fdcLc β₂ ≤ Lmax) :
    ∀ i ∈ PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.edge.centres,
      i ∈ scaledSplittingStratum.{0, 0} dihedralTinyRho dihedralTinyRho_pos
        (dihedralTinyRowBeta β₂) 1 →
      ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
        Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * 1200 ∧
        Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox dihedralZeroSource (WithLp 2 (ℝ × Z))
          (dihedralTinyMetricSpace.rescale (dihedralTinyRho i)⁻¹
            (inv_pos.mpr (dihedralTinyRho_pos i))) _ i (WithLp.toLp 2 ((0 : ℝ), z))
          (dihedralTinyRowBeta β₂ 1))) →
      ∀ q ∈ ball i (100 * 1200 * dihedralTinyRho i),
      |PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.edge.coord i q| ≤ 401 / 100 * 1200 →
      PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.edge.smoothing q / dihedralTinyRho q ≤
        401 / 100 * 1200 →
      ∃ j : PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartAtlas.edge.finite_centres.toFinset,
        dist q j.1 < 7 * 1200 * dihedralTinyRho j.1 := by
  intro i hi hstr hns q hq hηq htq
  have hs := (chain_replacement (Δ := 1200) le_twelveHundred hβ₂ hβ₂1).choose_spec
  rw [fdcLc_eq hβ₂ hβ₂1] at hLF
  obtain ⟨j, -, hqj, -⟩ := hs.choose_spec.2.2 dihedralZeroSource dihedralTinyMetric
    dihedralTiny_hmetric dihedralTinyRho dihedralTinyRho_pos 0
    (dihedralTinyRowBeta β₂) σs 0 0 0 0 0 0 0 0 γc 0 Lmax 0 0 (1 / 2) 0 (1 / 100)
    (1600 * (1000000 * 1200)) (1600 * (1000000 * 1200)) 0 ζ 0
    PZ.toLocalChartFamilyWithWeakEdgeDensity Kj Ξ Γ S eg c cw C
    hs.choose_spec.2.1.le (by norm_num)
    (by rw [dihedralTinyRowBeta_one]; exact hs.choose_spec.2.1.le) hLF (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) i hi hstr hns q hq hηq htq
  exact ⟨j, hqj⟩

theorem rows_dihedralTiny {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} (hβ₂ : 0 < β₂)
    (hβ₂1 : β₂ < 1 / 1000000)
    (C : StageChainWithAdjustmentBound PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw
      (1 / 100000)) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hLF : fdcLc β₂ ≤ Lmax)
    (h0 : PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas.circle.centres = ∅)
    (h1 : PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas.edge.centres = ∅)
    (h2 : PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas.slim.centres = ∅) :
    let L := PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
    (c 2 < 1 / 100000 ∧ ∀ j, S j ≤ Ξ j / 10000) ∧
    (∀ p, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) C.toChain.scale p ∧ 0 < C.toChain.scale p) ∧
    (C.toChain.E = cgpGlobalMap L.toLocalChartFamily L.zero ∧
      C.toChain.scale = dihedralTinyRho) ∧
    (∀ p, L.edge.smoothing p / dihedralTinyRho p ≤ 7 / 2 * 1200 →
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (C.toChain.E p)) / C.toChain.scale p < 4 * 1200) ∧
    (∀ j ∈ L.edge.centres, 50 * (c 2 + 100 * (gafDerivativeBound + 1) *
      (1 + gafCutoffConstant + 1 * cw 0 / S 0) * 0 * 1200) < 1 / 1000) ∧
    (∀ j ∈ L.edge.centres, c 2 + 50 * (c 2 + 100 * (gafDerivativeBound + 1) *
      (1 + gafCutoffConstant + 1 * cw 0 / S 0) * 0 * 1200) < 1 / 500) ∧
    (∀ j ∈ L.edge.centres, ∃ Q : Set dihedralZeroSource, IsCompact Q) ∧
    (∀ i ∈ L.edge.centres,
      i ∈ scaledSplittingStratum.{0, 0} dihedralTinyRho dihedralTinyRho_pos
        (dihedralTinyRowBeta β₂) 1 →
      ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
        Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * 1200 ∧
        Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox dihedralZeroSource (WithLp 2 (ℝ × Z))
          (dihedralTinyMetricSpace.rescale (dihedralTinyRho i)⁻¹
            (inv_pos.mpr (dihedralTinyRho_pos i))) _ i (WithLp.toLp 2 ((0 : ℝ), z))
          (dihedralTinyRowBeta β₂ 1))) →
      ∀ q ∈ ball i (100 * 1200 * dihedralTinyRho i),
      |L.edge.coord i q| ≤ 401 / 100 * 1200 →
      L.edge.smoothing q / dihedralTinyRho q ≤ 401 / 100 * 1200 →
      ∃ j : L.toLocalChartAtlas.edge.finite_centres.toFinset,
        dist q j.1 < 7 * 1200 * dihedralTinyRho j.1) ∧
    (∀ k : L.zero.finite_centres.toFinset, ∀ p,
      ‖C.toChain.E p (.inr (.inr (.inr (.inl k)))) -
        cgpGlobalMap L.toLocalChartFamily L.zero p (.inr (.inr (.inr (.inl k))))‖ <
          200 * c 2 / (1600 * (1000000 * 1200)) *
            (L.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ∧
    (∀ k : L.zero.finite_centres.toFinset,
      {p | 9 / 10 * (L.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
          (C.toChain.E p (.inr (.inr (.inr (.inl k))))).snd ∧
        ((C.toChain.E p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
          2 / 5 * (C.toChain.E p (.inr (.inr (.inr (.inl k))))).snd} =
      {p | (L.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p = 2 / 5}) ∧
    IsCompact C.toChain.slimSlabImage := by
  intro L
  have hcw : 0 ≤ cw 0 := C.rough.cw_nonneg 0
  have hSΞ : S 0 ≤ Ξ 0 / 10000 := (C.rough.sigma_le 0).le
  have hc : c 2 < 1 / 100000 := C.c_lt_adj
  have hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * 0 *
      1200 < (1 : ℝ) / 1000000 := by norm_num
  have hE := C.toChain.eq_original_of_empty h0 h1 h2
  refine ⟨⟨hc, C.sigma_le_and_c_two_lt_min.1⟩, fun p => ⟨(C.toStageChainWithPlanes.scale_bounds.2 p).1,
      (C.toStageChainWithPlanes.scale_bounds.2 p).2.2.2⟩, ⟨hE.1, hE.2.1⟩, (C.toChain.low_branch hc).1,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    dihedralTiny PZ hβ₂ hβ₂1 C.toChain hLF,
    fun k p => (C.toStageChainWithPlanes.zeroBlock_stageOutput_close_of_chain k p).2.2.1, fun k => ?_,
    (C.toChain.slab_image).2.1⟩
  · exact (C.toChain.edge_height hcw hSΞ hc hϑ le_rfl (by norm_num) hj).1
  · exact (C.toChain.edge_homotopy_conorm hcw hSΞ hc hϑ le_rfl (by norm_num) hγc hγc1
      (by norm_num) hj).1
  · obtain ⟨Q, hQ, -⟩ := trace_compact C.toChain hcw hSΞ hc hϑ le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hj
    exact ⟨Q, hQ⟩
  · exact (zero_face_inactive (P := PZ) C.toChain h0 h1 h2 k).1

end Generic

theorem exists_dihedralTiny_rows (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralRowZ β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      let L := (dihedralRowZ β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
      (c 2 < 1 / 100000 ∧ ∀ j, S j ≤ Ξ j / 10000) ∧
      (∀ p, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) C.toChain.scale p ∧ 0 < C.toChain.scale p) ∧
      (C.toChain.E = cgpGlobalMap L.toLocalChartFamily L.zero ∧
        C.toChain.scale = dihedralTinyRho) ∧
      (∀ p, L.edge.smoothing p / dihedralTinyRho p ≤ 7 / 2 * 1200 →
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (C.toChain.E p)) / C.toChain.scale p < 4 * 1200) ∧
      (∀ j ∈ L.edge.centres, 50 * (c 2 + 100 * (gafDerivativeBound + 1) *
        (1 + gafCutoffConstant + 1 * cw 0 / S 0) * 0 * 1200) < 1 / 1000) ∧
      (∀ j ∈ L.edge.centres, c 2 + 50 * (c 2 + 100 * (gafDerivativeBound + 1) *
        (1 + gafCutoffConstant + 1 * cw 0 / S 0) * 0 * 1200) < 1 / 500) ∧
      (∀ j ∈ L.edge.centres, ∃ Q : Set dihedralZeroSource, IsCompact Q) ∧
      (∀ i ∈ L.edge.centres,
        i ∈ scaledSplittingStratum.{0, 0} dihedralTinyRho dihedralTinyRho_pos
          (dihedralTinyRowBeta β₂) 1 →
        ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
          Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * 1200 ∧
          Nonempty (@DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox dihedralZeroSource (WithLp 2 (ℝ × Z))
            (dihedralTinyMetricSpace.rescale (dihedralTinyRho i)⁻¹
              (inv_pos.mpr (dihedralTinyRho_pos i))) _ i (WithLp.toLp 2 ((0 : ℝ), z))
            (dihedralTinyRowBeta β₂ 1))) →
        ∀ q ∈ ball i (100 * 1200 * dihedralTinyRho i),
        |L.edge.coord i q| ≤ 401 / 100 * 1200 →
        L.edge.smoothing q / dihedralTinyRho q ≤ 401 / 100 * 1200 →
        ∃ j : L.toLocalChartAtlas.edge.finite_centres.toFinset,
          dist q j.1 < 7 * 1200 * dihedralTinyRho j.1) ∧
      (∀ k : L.zero.finite_centres.toFinset, ∀ p,
        ‖C.toChain.E p (.inr (.inr (.inr (.inl k)))) -
          cgpGlobalMap L.toLocalChartFamily L.zero p (.inr (.inr (.inr (.inl k))))‖ <
            200 * c 2 / (1600 * (1000000 * 1200)) *
              (L.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ∧
      (∀ k : L.zero.finite_centres.toFinset,
        {p | 9 / 10 * (L.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
            (C.toChain.E p (.inr (.inr (.inr (.inl k))))).snd ∧
          ((C.toChain.E p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
            2 / 5 * (C.toChain.E p (.inr (.inr (.inr (.inl k))))).snd} =
        {p | (L.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p = 2 / 5}) ∧
      IsCompact C.toChain.slimSlabImage := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, hβ₂, hβ₂1, -, hγc, hγc1, hLF⟩ :=
    exists_dihedralTiny_chain Kj
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C,
    rows_dihedralTiny (dihedralRowZ β₂ γc Lmax σs ζ h) hβ₂ hβ₂1 C hγc
      hγc1 hLF rfl rfl rfl⟩

end DifferentialGeometry.Geometry.Collapse
