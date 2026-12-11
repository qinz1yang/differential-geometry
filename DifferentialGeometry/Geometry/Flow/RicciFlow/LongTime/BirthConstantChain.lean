module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CeilingDomination
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FineMarginOfCap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RoundComponentTransfer

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def p6EtaN (Γ : ClosedBirthConstants) : ℝ :=
  Geometry.Neck.neckModelTolerance (Γ.epsilon / 2)

def fineFirstComparisonConstant (Γ : ClosedBirthConstants) : ℝ :=
  max (p6FineC.{u} Γ.epsilon) 9 + Real.sqrt (p6FineC.{u} Γ.epsilon)

def fineSecondComparisonConstant (Γ : ClosedBirthConstants) : ℝ :=
  1200 * p6FineC.{u} Γ.epsilon

def p6M (Γ : ClosedBirthConstants) : ℝ :=
  min (1 / 20) (1 / (10 * p6FineC.{u} Γ.epsilon * Real.sqrt (p6FineC.{u} Γ.epsilon)))

def p6kk (Γ : ClosedBirthConstants) : ℕ :=
  max 2 ⌈Γ.epsilon⁻¹⌉₊

theorem fineC_pos (Γ : ClosedBirthConstants) : 0 < p6FineC.{u} Γ.epsilon :=
  lt_of_lt_of_le one_pos (one_le_fineC.{u} Γ.epsilon)

theorem sqrt_fineC_pos (Γ : ClosedBirthConstants) :
    0 < Real.sqrt (p6FineC.{u} Γ.epsilon) :=
  Real.sqrt_pos.mpr (fineC_pos.{u} Γ)

theorem chain01_coarse (Γ : ClosedBirthConstants) :
    1 ≤ p6CoarseC.{u} Γ.epsilon ∧
      p6CoarseC.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ ∧
      p6CoarseC.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ :=
  ⟨one_le_p6CoarseC _, DifferentialGeometry.RicciFlow.LongTime.coarseCanonicalConstant_le_firstClosedTermCeiling_at_standard Γ, DifferentialGeometry.RicciFlow.LongTime.coarseCanonicalConstant_le_secondClosedTermCeiling_at_standard Γ⟩

theorem chain02_capGood (Γ : ClosedBirthConstants) :
    p6CapCs.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ ∧
      p6CapCs.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ :=
  ⟨DifferentialGeometry.RicciFlow.LongTime.capWitnessConstant_le_firstClosedTermCeiling_at_standard Γ, DifferentialGeometry.RicciFlow.LongTime.capWitnessConstant_le_secondClosedTermCeiling_at_standard Γ⟩

theorem chain03_ceil (Γ : ClosedBirthConstants) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γ ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ ∧
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γ ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ :=
  ⟨surgeryFirstCeiling_le_firstCeiling Γ, surgerySecondCeiling_le_secondCeiling Γ⟩

theorem chain04_etaFine (Γ : ClosedBirthConstants) :
    p6EtaN Γ ≤ Geometry.Neck.neckModelTolerance (Γ.epsilon / 2) ∧ 0 < p6EtaN Γ ∧
      p6EtaN Γ < 1 / 11 := by
  have hε := epsilon_mem Γ
  refine ⟨le_rfl, Geometry.Neck.neckModelTolerance_pos (by linarith [hε.1]), ?_⟩
  have h := Geometry.Neck.neckModelTolerance_le (Γ.epsilon / 2)
  change Geometry.Neck.neckModelTolerance (Γ.epsilon / 2) < 1 / 11
  linarith [hε.2]

theorem chain05_recover (Γ : ClosedBirthConstants) :
    2 * fineFirstComparisonConstant.{u} Γ ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ ∧
      1000 * fineSecondComparisonConstant.{u} Γ ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ :=
  ⟨two_mul_max_smallEtaCeiling_add_sqrt_le_firstClosedTermCeiling Γ, by
    unfold fineSecondComparisonConstant
    linarith [p6FineC_mul_le_secondClosedTermCeiling.{u} Γ]⟩

theorem chain06_footprintFields (Γ : ClosedBirthConstants) :
    Γ.epsilon < 1 / 11 ∧ 1 ≤ fineFirstComparisonConstant.{u} Γ ∧ 1 ≤ fineSecondComparisonConstant.{u} Γ ∧ 0 < p6M.{u} Γ ∧
      p6M.{u} Γ ≤ 1 / 2 ∧ max 2 ⌈Γ.epsilon⁻¹⌉₊ ≤ p6kk Γ := by
  have hc := one_le_fineC.{u} Γ.epsilon
  have hs := Real.sqrt_nonneg (p6FineC.{u} Γ.epsilon)
  have h9 : (9 : ℝ) ≤ max (p6FineC.{u} Γ.epsilon) 9 := le_max_right _ _
  refine ⟨(epsilon_mem Γ).2, ?_, ?_, ?_, ?_, le_rfl⟩
  · change 1 ≤ max (p6FineC.{u} Γ.epsilon) 9 + Real.sqrt (p6FineC.{u} Γ.epsilon)
    linarith
  · change 1 ≤ 1200 * p6FineC.{u} Γ.epsilon
    linarith
  · exact lt_min (by norm_num) (one_div_pos.mpr (mul_pos (mul_pos (by norm_num)
      (fineC_pos.{u} Γ)) (sqrt_fineC_pos.{u} Γ)))
  · exact (min_le_left _ _).trans (by norm_num)

def Footprint (Γ : ClosedBirthConstants) {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : EventData.MetricCutCapEvent P Q a s) (p : P.Carrier) (q : Q.Carrier) : Prop :=
  Nonempty (E.BufferedFootprintData p q Γ.epsilon (fineFirstComparisonConstant.{u} Γ) (fineSecondComparisonConstant.{u} Γ)
    (p6M.{u} Γ) (p6kk Γ))

def p6FootprintRadius (Γ : ClosedBirthConstants) : ℝ :=
  8 * fineFirstComparisonConstant.{u} Γ + 3 * ((Γ.epsilon / 2)⁻¹ + 7) * Real.sqrt (fineSecondComparisonConstant.{u} Γ)

theorem p6FootprintRadius_pos (Γ : ClosedBirthConstants) :
    0 < p6FootprintRadius.{u} Γ := by
  have h1 := (chain06_footprintFields.{u} Γ).2.1
  have h2 := (chain06_footprintFields.{u} Γ).2.2.1
  have hε := (epsilon_mem Γ).1
  have hs : 0 < Real.sqrt (fineSecondComparisonConstant.{u} Γ) := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos h2)
  have hi : 0 < (Γ.epsilon / 2)⁻¹ := inv_pos.mpr (by linarith)
  unfold p6FootprintRadius
  have : 0 < 3 * ((Γ.epsilon / 2)⁻¹ + 7) * Real.sqrt (fineSecondComparisonConstant.{u} Γ) := by positivity
  linarith

theorem chain08_neck (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ}
    (hC₁ : C₁ ≤ p6FineC.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC.{u} Γ.epsilon) :
    p6FineEta Γ.epsilon ≤ p6EtaN Γ ∧ max C₁ 9 ≤ fineFirstComparisonConstant.{u} Γ ∧
      C₂ ≤ fineSecondComparisonConstant.{u} Γ ∧ p6M.{u} Γ ≤ 1 / 20 := by
  have hc := one_le_fineC.{u} Γ.epsilon
  have hs := Real.sqrt_nonneg (p6FineC.{u} Γ.epsilon)
  refine ⟨?_, ?_, ?_, min_le_left _ _⟩
  · have h := fineEta_lt_neckTol (epsilon_mem Γ).1
    exact h.le
  · change max C₁ 9 ≤
      max (p6FineC.{u} Γ.epsilon) 9 + Real.sqrt (p6FineC.{u} Γ.epsilon)
    have : max C₁ 9 ≤ max (p6FineC.{u} Γ.epsilon) 9 := max_le_max hC₁ le_rfl
    linarith
  · change C₂ ≤ 1200 * p6FineC.{u} Γ.epsilon
    linarith

theorem chain09_capPrecision (Γ : ClosedBirthConstants) :
    13000 * p6FineEta Γ.epsilon ≤ p6EtaN Γ ∧ p6EtaN Γ < 1 / 11 :=
  ⟨thirteenK_mul_fineEta_le Γ.epsilon, (chain04_etaFine Γ).2.2⟩

theorem chain10_capAmplify (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ}
    (hC₁ : C₁ ≤ p6FineC.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC.{u} Γ.epsilon) :
    max C₁ 9 + Real.sqrt C₂ ≤ fineFirstComparisonConstant.{u} Γ ∧ 1200 * C₂ ≤ fineSecondComparisonConstant.{u} Γ := by
  refine ⟨?_, ?_⟩
  · exact add_le_add (max_le_max hC₁ le_rfl) (Real.sqrt_le_sqrt hC₂)
  · change 1200 * C₂ ≤ 1200 * p6FineC.{u} Γ.epsilon
    exact mul_le_mul_of_nonneg_left hC₂ (by norm_num)

theorem chain11_margin (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ} (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂)
    (hC₁ : C₁ ≤ p6FineC.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC.{u} Γ.epsilon) :
    p6M.{u} Γ ≤ 1 / (10 * C₁ * Real.sqrt C₂) ∧ p6M.{u} Γ ≤ 1 / 20 := by
  refine ⟨?_, min_le_left _ _⟩
  have hs2 : 0 < Real.sqrt C₂ := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos h2)
  have hpos : 0 < 10 * C₁ * Real.sqrt C₂ :=
    mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le one_pos h1)) hs2
  have hle : 10 * C₁ * Real.sqrt C₂ ≤
      10 * p6FineC.{u} Γ.epsilon * Real.sqrt (p6FineC.{u} Γ.epsilon) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hC₁ (by norm_num)) (Real.sqrt_le_sqrt hC₂)
      (Real.sqrt_nonneg _) (by have := fineC_pos.{u} Γ; positivity)
  exact (min_le_right _ _).trans (one_div_le_one_div_of_le hpos hle)

theorem chain12_positive (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ} (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂)
    (hC₁ : C₁ ≤ p6FineC.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC.{u} Γ.epsilon) :
    1 ≤ C₁ ∧ 1 ≤ C₂ ∧ 0 < Γ.epsilon ∧ Γ.epsilon < 1 ∧
      2 * C₁ ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ ∧
      1000 * C₂ ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ := by
  have hε := epsilon_mem Γ
  have hc := one_le_fineC.{u} Γ.epsilon
  have hs := Real.sqrt_nonneg (p6FineC.{u} Γ.epsilon)
  have hm : p6FineC.{u} Γ.epsilon ≤ max (p6FineC.{u} Γ.epsilon) 9 := le_max_left _ _
  have h5 := two_mul_max_smallEtaCeiling_add_sqrt_le_firstClosedTermCeiling.{u} Γ
  have h6 := p6FineC_mul_le_secondClosedTermCeiling.{u} Γ
  refine ⟨h1, h2, hε.1, by linarith [hε.2], ?_, ?_⟩
  · linarith
  · linarith

theorem chain13_round (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ}
    (hC₁ : C₁ ≤ p6FineC.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC.{u} Γ.epsilon) :
    0 < p6FineEta Γ.epsilon ∧ p6FineEta Γ.epsilon < Γ.epsilon ∧ Γ.epsilon ≤ 1 / 2 ∧
      p6FineEta Γ.epsilon ≤ Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⌈Γ.epsilon⁻¹⌉₊ ∧
      2 * C₁ ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ ∧
      1000 * C₂ ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ := by
  have hε := epsilon_mem Γ
  have hc := one_le_fineC.{u} Γ.epsilon
  have hs := Real.sqrt_nonneg (p6FineC.{u} Γ.epsilon)
  have hm : p6FineC.{u} Γ.epsilon ≤ max (p6FineC.{u} Γ.epsilon) 9 := le_max_left _ _
  have h5 := two_mul_max_smallEtaCeiling_add_sqrt_le_firstClosedTermCeiling.{u} Γ
  have h6 := p6FineC_mul_le_secondClosedTermCeiling.{u} Γ
  have hle := p6FineEta_le Γ.epsilon
  refine ⟨p6FineEta_pos hε.1, by linarith, by linarith [hε.2],
    smallEta_le_backgroundJetSmallness Γ.epsilon, ?_, ?_⟩
  · linarith
  · linarith

theorem chain14_etaChain (Γ : ClosedBirthConstants) :
    0 < p6FineEta Γ.epsilon ∧ p6FineEta Γ.epsilon < 1 / 11 ∧
      p6FineEta Γ.epsilon < p6EtaN Γ :=
  ⟨(fineEta_mem Γ).1, (fineEta_mem Γ).2,
    fineEta_lt_neckTol (epsilon_mem Γ).1⟩

theorem chain15_badLower (Γ : ClosedBirthConstants) :
    (p6CoarseC.{u} (p6FineEta Γ.epsilon) ≤ p6CoarseC.{u} (p6FineEta
        Γ.epsilon) ∧
      (p6CoarseC.{u} (p6FineEta Γ.epsilon)).toNNReal ≤
        (p6CoarseC.{u} (p6FineEta Γ.epsilon)).toNNReal) ∧
    (p6CoarseC.{u} (p6FineEta Γ.epsilon) ≤ p6FineC.{u} Γ.epsilon ∧
      (p6CoarseC.{u} (p6FineEta Γ.epsilon)).toNNReal ≤
        (p6FineC.{u} Γ.epsilon).toNNReal) :=
  ⟨⟨le_rfl, le_rfl⟩, coarseFine_le_fineC Γ.epsilon,
    Real.toNNReal_le_toNNReal (coarseFine_le_fineC Γ.epsilon)⟩

theorem chain16_noCtimeCoupling (H : EventData.ObservedHistory.{u}) {η C1 C2 : ℝ} (Ctime : ℝ≥0)
    {v : Icc (0 : ℝ) H.horizon} {z : (H.stageAt v).Carrier}
    (hbad : ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) η C1 C2 z,
      W.capTubeHasNeckChart η) :
    ¬ H.HasSpatialCanonicalTimeControl η C1 C2 Ctime v z :=
  fun h => hbad h.1

private theorem chain18_threshold {R x : ℝ} (hR : 0 ≤ R) (h : 8 * R ≤ x) : 4 * R ≤ x := by
  linarith

theorem chain19_ceilingTerms (Γ : ClosedBirthConstants) :
    2 * fineFirstComparisonConstant.{u} Γ ≤ firstStandardAdditionalCeiling.{u} Γ ∧
      1000 * fineSecondComparisonConstant.{u} Γ ≤ secondStandardAdditionalCeiling.{u} Γ := by
  refine ⟨two_mul_max_smallEtaCeiling_add_sqrt_le_firstStandardAdditionalCeiling.{u} Γ, ?_⟩
  change 1000 * (1200 * p6FineC.{u} Γ.epsilon) ≤ secondStandardAdditionalCeiling.{u} Γ
  have := smallEtaCeiling_mul_le_secondStandardAdditionalCeiling.{u} Γ
  linarith

theorem chain20_capFine (Γ : ClosedBirthConstants) :
    p6CapCs.{u} (p6FineEta Γ.epsilon) ≤ p6FineC.{u} Γ.epsilon ∧
      p6FineC.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ ∧
      p6FineC.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ ∧
      p6CapCs.{u} (p6FineEta Γ.epsilon) ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ ∧
      p6CapCs.{u} (p6FineEta Γ.epsilon) ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ ∧
      capCollarCs.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ ∧
      capCollarCs.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ :=
  ⟨capFine_le_fineC Γ.epsilon, fineC_le Γ, fineConstant_le_secondCeiling Γ,
    capFine_le Γ, capFineConstant_le_secondCeiling Γ, cap_collar_constant_le_first_ceiling Γ,
    capCollarCeiling_le_secondCeiling Γ⟩

def CutTubeDisjoint {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)
    (p : P.Carrier) : Prop :=
  ∀ i, Disjoint (connectedComponent p) (Set.range (E.transition.trace.tubes.tube i))

section Consumers

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x : M}

theorem fineGood_neck (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ}
    (hC₁ : C₁ ≤ p6FineC.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC.{u} Γ.epsilon)
    (hgood : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g (p6FineEta Γ.epsilon) C₁ C₂ x,
      W.capTubeHasNeckChart (p6FineEta Γ.epsilon)) :
    (∃ W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g (p6EtaN Γ) (fineFirstComparisonConstant.{u} Γ) (fineSecondComparisonConstant.{u} Γ) x,
        W'.capTubeHasNeckChart (p6EtaN Γ) ∧ W'.HasMargins (p6M.{u} Γ)) ∨
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g (p6FineEta Γ.epsilon) C₁ C₂ x,
        W.capTubeHasNeckChart (p6FineEta Γ.epsilon) ∧
          ((∃ c d, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d) ∨ W.domain.carrier = connectedComponent x) := by
  have h8 := chain08_neck.{u} Γ hC₁ hC₂
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.exists_hasMargins_or_cap_or_wholeComponent h8.1 (chain09_capPrecision Γ).2 h8.2.1
    h8.2.2.1 h8.2.2.2 hgood

theorem fineMarginGood_cap (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ} (h1 : 1 ≤ C₁)
    (h2 : 1 ≤ C₂) (hC₁ : C₁ ≤ p6FineC.{u} Γ.epsilon)
    (hC₂ : C₂ ≤ p6FineC.{u} Γ.epsilon)
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g (p6FineEta Γ.epsilon) C₁ C₂ x)
    (hW : W.capTubeHasNeckChart (p6FineEta Γ.epsilon))
    (hcap : ∃ c d, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d) :
    ∃ W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g (p6EtaN Γ) (fineFirstComparisonConstant.{u} Γ) (fineSecondComparisonConstant.{u} Γ) x,
      W'.capTubeHasNeckChart (p6EtaN Γ) ∧ W'.HasMargins (p6M.{u} Γ) := by
  have h10 := chain10_capAmplify.{u} Γ hC₁ hC₂
  have h11 := chain11_margin.{u} Γ h1 h2 hC₁ hC₂
  have h9 := chain09_capPrecision Γ
  have h10' : max C₁ 9 + Real.sqrt C₂ ≤ fineFirstComparisonConstant.{u} Γ := h10.1
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.fineMarginGood_of_cap h9.1 h9.2 (le_trans (add_le_add (le_max_left C₁ 9) le_rfl) h10')
    h10.2 h11.1 W hW hcap

theorem hasMargins_cap (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ} (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂)
    (hC₁ : C₁ ≤ p6FineC.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC.{u} Γ.epsilon)
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g (p6FineEta Γ.epsilon) C₁ C₂ x)
    (hW : W.capTubeHasNeckChart (p6FineEta Γ.epsilon))
    (hcap : ∃ c d, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d) :
    ∃ W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g (p6EtaN Γ) (C₁ + Real.sqrt C₂) (1200 * C₂) x,
      W'.capTubeHasNeckChart (p6EtaN Γ) ∧ W'.HasMargins (p6M.{u} Γ) ∧
        W.domain.carrier ⊆ W'.domain.carrier :=
  DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.exists_hasMargins_of_cap (chain09_capPrecision Γ).1 (chain09_capPrecision Γ).2
    W hW hcap (chain11_margin.{u} Γ h1 h2 hC₁ hC₂).1

theorem fineGood_cxcc (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ} (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂)
    (hC₁ : C₁ ≤ p6FineC.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC.{u} Γ.epsilon)
    (hgood : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g (p6FineEta Γ.epsilon) C₁ C₂ x,
      W.capTubeHasNeckChart (p6FineEta Γ.epsilon)) :
    (∃ W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g (p6EtaN Γ) (fineFirstComparisonConstant.{u} Γ) (fineSecondComparisonConstant.{u} Γ) x,
        W'.capTubeHasNeckChart (p6EtaN Γ) ∧ W'.HasMargins (p6M.{u} Γ)) ∨
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g (p6FineEta Γ.epsilon) C₁ C₂ x,
        W.capTubeHasNeckChart (p6FineEta Γ.epsilon) ∧
          W.domain.carrier = connectedComponent x := by
  have h10 := chain10_capAmplify.{u} Γ hC₁ hC₂
  have h11 := chain11_margin.{u} Γ h1 h2 hC₁ hC₂
  have h9 := chain09_capPrecision Γ
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.fineGood_implies_fineMarginGood h9.1 h9.2 h10.1 h10.2 h11.2 h11.1 hgood

theorem fineGood_cxcc_fixed (Γ : ClosedBirthConstants)
    (hgood : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g (p6FineEta Γ.epsilon)
      (p6CoarseC.{u} (p6FineEta Γ.epsilon))
      (p6CoarseC.{u} (p6FineEta Γ.epsilon)) x,
      W.capTubeHasNeckChart (p6FineEta Γ.epsilon)) :
    (∃ W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g (p6EtaN Γ) (fineFirstComparisonConstant.{u} Γ) (fineSecondComparisonConstant.{u} Γ) x,
        W'.capTubeHasNeckChart (p6EtaN Γ) ∧ W'.HasMargins (p6M.{u} Γ)) ∨
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g (p6FineEta Γ.epsilon)
        (p6CoarseC.{u} (p6FineEta Γ.epsilon))
        (p6CoarseC.{u} (p6FineEta Γ.epsilon)) x,
        W.capTubeHasNeckChart (p6FineEta Γ.epsilon) ∧
          W.domain.carrier = connectedComponent x :=
  fineGood_cxcc Γ (one_le_p6CoarseC _) (one_le_p6CoarseC _)
    (coarseFine_le_fineC Γ.epsilon) (coarseFine_le_fineC Γ.epsilon) hgood

end Consumers

section EventConsumers

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem frequently_whole (Γ : ClosedBirthConstants) {E : EventData.MetricCutCapEvent P Q a s}
    {p : P.Carrier} {q : Q.Carrier} (hfoot : Footprint.{u} Γ E p q) {C₁ C₂ : ℝ}
    (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂) (hC₁ : C₁ ≤ p6FineC.{u} Γ.epsilon)
    (hC₂ : C₂ ≤ p6FineC.{u} Γ.epsilon)
    (hnot : ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness E.outputMetric Γ.epsilon
      (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ) (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) q,
      W.capTubeHasNeckChart Γ.epsilon) :
    ∃ D : E.BufferedFootprintData p q Γ.epsilon (fineFirstComparisonConstant.{u} Γ) (fineSecondComparisonConstant.{u} Γ)
      (p6M.{u} Γ) (p6kk Γ),
    ∃ᶠ n in atTop, ∀ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (E.incoming.flow.metric (D.v n))
      (p6FineEta Γ.epsilon) C₁ C₂ p, W.capTubeHasNeckChart (p6FineEta Γ.epsilon) →
        W.domain.carrier = connectedComponent p := by
  obtain ⟨D⟩ := hfoot
  have h10 := chain10_capAmplify.{u} Γ hC₁ hC₂
  have h11 := chain11_margin.{u} Γ h1 h2 hC₁ hC₂
  have h9 := chain09_capPrecision Γ
  have h5 := chain05_recover.{u} Γ
  exact ⟨D, EventData.MetricCutCapEvent.frequently_whole_of_not_witness (ηfine := p6EtaN Γ) D
    (chain04_etaFine Γ).1 h9.1 h10.1 h10.2 h11.2 h11.1 h5.1 h5.2 hnot⟩

theorem frequently_neckFree (Γ : ClosedBirthConstants) {E : EventData.MetricCutCapEvent P Q a s}
    {p : P.Carrier} {q : Q.Carrier} (hfoot : Footprint.{u} Γ E p q) {C₁ C₂ : ℝ}
    (hC₁ : C₁ ≤ p6FineC.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC.{u} Γ.epsilon)
    (hnot : ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness E.outputMetric Γ.epsilon
      (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ) (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) q,
      W.capTubeHasNeckChart Γ.epsilon) :
    ∃ D : E.BufferedFootprintData p q Γ.epsilon (fineFirstComparisonConstant.{u} Γ) (fineSecondComparisonConstant.{u} Γ)
      (p6M.{u} Γ) (p6kk Γ),
    ∃ᶠ n in atTop, ∀ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (E.incoming.flow.metric (D.v n))
      (p6FineEta Γ.epsilon) C₁ C₂ p, ¬ ∃ nn, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nn := by
  obtain ⟨D⟩ := hfoot
  have h8 := chain08_neck.{u} Γ hC₁ hC₂
  have h4 := chain04_etaFine Γ
  have h5 := chain05_recover.{u} Γ
  exact ⟨D, (EventData.MetricCutCapEvent.frequently_not_fineMargin (ηfine := p6EtaN Γ) D h4.1
    h5.1 h5.2 hnot).mono fun n hn W => DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.neck_free_of_not_fineMarginGood h8.1 h4.2.2
    h8.2.1 h8.2.2.1 h8.2.2.2 hn W⟩

theorem frequently_not_wholeComponent (Γ : ClosedBirthConstants)
    (E : EventData.MetricCutCapEvent P Q a s) {p : P.Carrier} {q : Q.Carrier} (hcross : E.RegularCrossing p q)
    (htube : CutTubeDisjoint.{u} E p) {v : ℕ → ℝ} (hv : ∀ n, v n ∈ Ioo a s)
    (hvt : Tendsto v atTop (𝓝 s)) (hQ : 0 < metricScalarAt E.outputMetric q) {C₁ C₂ : ℝ}
    (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂) (hC₁ : C₁ ≤ p6FineC.{u} Γ.epsilon)
    (hC₂ : C₂ ≤ p6FineC.{u} Γ.epsilon)
    (hnot : ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness E.outputMetric Γ.epsilon
      (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ) (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) q,
      W.capTubeHasNeckChart Γ.epsilon) :
    ∃ᶠ n in atTop, ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (E.incoming.flow.metric (v n))
      (p6FineEta Γ.epsilon) C₁ C₂ p,
      (∃ wh d sc, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.positive wh d sc) ∨ ∃ wh R, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.round wh R := by
  have h13 := chain13_round.{u} Γ hC₁ hC₂
  exact E.frequently_not_wholeComponent hcross htube hv hvt hQ h1 h2 h13.1 h13.2.1
    h13.2.2.1 h13.2.2.2.1 h13.2.2.2.2.1 h13.2.2.2.2.2 hnot

theorem wholeComponent_positive (Γ : ClosedBirthConstants)
    (E : EventData.MetricCutCapEvent P Q a s) {p : P.Carrier} {q : Q.Carrier} (hcross : E.RegularCrossing p q)
    (htube : CutTubeDisjoint.{u} E p) {v : ℕ → ℝ} (hv : ∀ n, v n ∈ Ioo a s)
    (hvt : Tendsto v atTop (𝓝 s)) (hQ : 0 < metricScalarAt E.outputMetric q) {C₁ C₂ : ℝ}
    (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂) (hC₁ : C₁ ≤ p6FineC.{u} Γ.epsilon)
    (hC₂ : C₂ ≤ p6FineC.{u} Γ.epsilon)
    (hfine : ∀ᶠ n in atTop, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (E.incoming.flow.metric (v n))
      (p6FineEta Γ.epsilon) C₁ C₂ p, ∃ wh d sc, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.positive wh d sc) :
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness E.outputMetric Γ.epsilon
      (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ) (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) q,
      W.capTubeHasNeckChart Γ.epsilon ∧ W.domain.carrier = connectedComponent q ∧
        ∃ wh d sc, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.positive wh d sc := by
  have h12 := chain12_positive.{u} Γ h1 h2 hC₁ hC₂
  exact E.wholeComponent_positive_transfer hcross htube hv hvt hQ h1 h2 hfine h12.2.2.1
    h12.2.2.2.1 h12.2.2.2.2.1 h12.2.2.2.2.2

end EventConsumers

end DifferentialGeometry.RicciFlow.LongTime
