import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6CeilingDomC11CL2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6FineMarginImproveCXCC
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6RoundTransferP6SF

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def p6EtaN_C11CW (Γ : ClosedBirthConstants) : ℝ :=
  neckModelTolerance (Γ.epsilon / 2)

def p6C1f_C11CW (Γ : ClosedBirthConstants) : ℝ :=
  max (p6FineC_C11GT6.{u} Γ.epsilon) 9 + Real.sqrt (p6FineC_C11GT6.{u} Γ.epsilon)

def p6C2f_C11CW (Γ : ClosedBirthConstants) : ℝ :=
  1200 * p6FineC_C11GT6.{u} Γ.epsilon

def p6M_C11CW (Γ : ClosedBirthConstants) : ℝ :=
  min (1 / 20) (1 / (10 * p6FineC_C11GT6.{u} Γ.epsilon * Real.sqrt (p6FineC_C11GT6.{u} Γ.epsilon)))

def p6kk_C11CW (Γ : ClosedBirthConstants) : ℕ :=
  max 2 ⌈Γ.epsilon⁻¹⌉₊

theorem fineC_pos_C11CW (Γ : ClosedBirthConstants) : 0 < p6FineC_C11GT6.{u} Γ.epsilon :=
  lt_of_lt_of_le one_pos (one_le_fineC_C11CL3.{u} Γ.epsilon)

theorem sqrt_fineC_pos_C11CW (Γ : ClosedBirthConstants) :
    0 < Real.sqrt (p6FineC_C11GT6.{u} Γ.epsilon) :=
  Real.sqrt_pos.mpr (fineC_pos_C11CW.{u} Γ)

theorem chain01_coarse_C11CW (Γ : ClosedBirthConstants) :
    1 ≤ p6CoarseC_C11GT6.{u} Γ.epsilon ∧
      p6CoarseC_C11GT6.{u} Γ.epsilon ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ ∧
      p6CoarseC_C11GT6.{u} Γ.epsilon ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ :=
  ⟨one_le_p6CoarseC_C11GT6 _, DifferentialGeometry.RicciFlow.LongTime.coarse_le_C1P6std_C11GT6 Γ, DifferentialGeometry.RicciFlow.LongTime.coarse_le_C2P6std_C11GT6 Γ⟩

theorem chain02_capGood_C11CW (Γ : ClosedBirthConstants) :
    p6CapCs_C11GT6.{u} Γ.epsilon ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ ∧
      p6CapCs_C11GT6.{u} Γ.epsilon ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ :=
  ⟨DifferentialGeometry.RicciFlow.LongTime.capCs_le_C1P6std_C11GT6 Γ, DifferentialGeometry.RicciFlow.LongTime.capCs_le_C2P6std_C11GT6 Γ⟩

theorem chain03_ceil_C11CW (Γ : ClosedBirthConstants) :
    C1ceil_C11SC.{u} Γ ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ ∧
      C2ceil_C11SC.{u} Γ ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ :=
  ⟨C1ceil_le_C1P6_C11CL2 Γ, C2ceil_le_C2P6_C11CL2 Γ⟩

theorem chain04_etaFine_C11CW (Γ : ClosedBirthConstants) :
    p6EtaN_C11CW Γ ≤ neckModelTolerance (Γ.epsilon / 2) ∧ 0 < p6EtaN_C11CW Γ ∧
      p6EtaN_C11CW Γ < 1 / 11 := by
  have hε := epsilon_mem_C11GT6 Γ
  refine ⟨le_rfl, neckModelTolerance_pos (by linarith [hε.1]), ?_⟩
  have h := neckModelTolerance_le (Γ.epsilon / 2)
  change neckModelTolerance (Γ.epsilon / 2) < 1 / 11
  linarith [hε.2]

theorem chain05_recover_C11CW (Γ : ClosedBirthConstants) :
    2 * p6C1f_C11CW.{u} Γ ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ ∧
      1000 * p6C2f_C11CW.{u} Γ ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ :=
  ⟨two_mul_fineCX_le_C1P6_C11CL3 Γ, thousand_mul_fineCX_le_C2P6_C11CL3 Γ⟩

theorem chain06_footprintFields_C11CW (Γ : ClosedBirthConstants) :
    Γ.epsilon < 1 / 11 ∧ 1 ≤ p6C1f_C11CW.{u} Γ ∧ 1 ≤ p6C2f_C11CW.{u} Γ ∧ 0 < p6M_C11CW.{u} Γ ∧
      p6M_C11CW.{u} Γ ≤ 1 / 2 ∧ max 2 ⌈Γ.epsilon⁻¹⌉₊ ≤ p6kk_C11CW Γ := by
  have hc := one_le_fineC_C11CL3.{u} Γ.epsilon
  have hs := Real.sqrt_nonneg (p6FineC_C11GT6.{u} Γ.epsilon)
  have h9 : (9 : ℝ) ≤ max (p6FineC_C11GT6.{u} Γ.epsilon) 9 := le_max_right _ _
  refine ⟨(epsilon_mem_C11GT6 Γ).2, ?_, ?_, ?_, ?_, le_rfl⟩
  · change 1 ≤ max (p6FineC_C11GT6.{u} Γ.epsilon) 9 + Real.sqrt (p6FineC_C11GT6.{u} Γ.epsilon)
    linarith
  · change 1 ≤ 1200 * p6FineC_C11GT6.{u} Γ.epsilon
    linarith
  · exact lt_min (by norm_num) (one_div_pos.mpr (mul_pos (mul_pos (by norm_num)
      (fineC_pos_C11CW.{u} Γ)) (sqrt_fineC_pos_C11CW.{u} Γ)))
  · exact (min_le_left _ _).trans (by norm_num)

def Footprint_C11CW (Γ : ClosedBirthConstants) {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : Topology.MetricCutCapEvent P Q a s) (p : P.Carrier) (q : Q.Carrier) : Prop :=
  Nonempty (E.BufferedFootprintData_P6ST2 p q Γ.epsilon (p6C1f_C11CW.{u} Γ) (p6C2f_C11CW.{u} Γ)
    (p6M_C11CW.{u} Γ) (p6kk_C11CW Γ))

def p6FootprintRadius_C11CW (Γ : ClosedBirthConstants) : ℝ :=
  8 * p6C1f_C11CW.{u} Γ + 3 * ((Γ.epsilon / 2)⁻¹ + 7) * Real.sqrt (p6C2f_C11CW.{u} Γ)

theorem p6FootprintRadius_pos_C11CW (Γ : ClosedBirthConstants) :
    0 < p6FootprintRadius_C11CW.{u} Γ := by
  have h1 := (chain06_footprintFields_C11CW.{u} Γ).2.1
  have h2 := (chain06_footprintFields_C11CW.{u} Γ).2.2.1
  have hε := (epsilon_mem_C11GT6 Γ).1
  have hs : 0 < Real.sqrt (p6C2f_C11CW.{u} Γ) := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos h2)
  have hi : 0 < (Γ.epsilon / 2)⁻¹ := inv_pos.mpr (by linarith)
  unfold p6FootprintRadius_C11CW
  have : 0 < 3 * ((Γ.epsilon / 2)⁻¹ + 7) * Real.sqrt (p6C2f_C11CW.{u} Γ) := by positivity
  linarith

theorem chain08_neck_C11CW (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ}
    (hC₁ : C₁ ≤ p6FineC_C11GT6.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC_C11GT6.{u} Γ.epsilon) :
    p6FineEta_C11GT6 Γ.epsilon ≤ p6EtaN_C11CW Γ ∧ max C₁ 9 ≤ p6C1f_C11CW.{u} Γ ∧
      C₂ ≤ p6C2f_C11CW.{u} Γ ∧ p6M_C11CW.{u} Γ ≤ 1 / 20 := by
  have hc := one_le_fineC_C11CL3.{u} Γ.epsilon
  have hs := Real.sqrt_nonneg (p6FineC_C11GT6.{u} Γ.epsilon)
  refine ⟨?_, ?_, ?_, min_le_left _ _⟩
  · have h := fineEta_lt_neckTol_C11CL3 (epsilon_mem_C11GT6 Γ).1
    exact h.le
  · change max C₁ 9 ≤
      max (p6FineC_C11GT6.{u} Γ.epsilon) 9 + Real.sqrt (p6FineC_C11GT6.{u} Γ.epsilon)
    have : max C₁ 9 ≤ max (p6FineC_C11GT6.{u} Γ.epsilon) 9 := max_le_max hC₁ le_rfl
    linarith
  · change C₂ ≤ 1200 * p6FineC_C11GT6.{u} Γ.epsilon
    linarith

theorem chain09_capPrecision_C11CW (Γ : ClosedBirthConstants) :
    13000 * p6FineEta_C11GT6 Γ.epsilon ≤ p6EtaN_C11CW Γ ∧ p6EtaN_C11CW Γ < 1 / 11 :=
  ⟨thirteenK_mul_fineEta_le_C11CL3 Γ.epsilon, (chain04_etaFine_C11CW Γ).2.2⟩

theorem chain10_capAmplify_C11CW (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ}
    (hC₁ : C₁ ≤ p6FineC_C11GT6.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC_C11GT6.{u} Γ.epsilon) :
    max C₁ 9 + Real.sqrt C₂ ≤ p6C1f_C11CW.{u} Γ ∧ 1200 * C₂ ≤ p6C2f_C11CW.{u} Γ := by
  refine ⟨?_, ?_⟩
  · exact add_le_add (max_le_max hC₁ le_rfl) (Real.sqrt_le_sqrt hC₂)
  · change 1200 * C₂ ≤ 1200 * p6FineC_C11GT6.{u} Γ.epsilon
    exact mul_le_mul_of_nonneg_left hC₂ (by norm_num)

theorem chain11_margin_C11CW (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ} (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂)
    (hC₁ : C₁ ≤ p6FineC_C11GT6.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC_C11GT6.{u} Γ.epsilon) :
    p6M_C11CW.{u} Γ ≤ 1 / (10 * C₁ * Real.sqrt C₂) ∧ p6M_C11CW.{u} Γ ≤ 1 / 20 := by
  refine ⟨?_, min_le_left _ _⟩
  have hs2 : 0 < Real.sqrt C₂ := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos h2)
  have hpos : 0 < 10 * C₁ * Real.sqrt C₂ :=
    mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le one_pos h1)) hs2
  have hle : 10 * C₁ * Real.sqrt C₂ ≤
      10 * p6FineC_C11GT6.{u} Γ.epsilon * Real.sqrt (p6FineC_C11GT6.{u} Γ.epsilon) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hC₁ (by norm_num)) (Real.sqrt_le_sqrt hC₂)
      (Real.sqrt_nonneg _) (by have := fineC_pos_C11CW.{u} Γ; positivity)
  exact (min_le_right _ _).trans (one_div_le_one_div_of_le hpos hle)

theorem chain12_positive_C11CW (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ} (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂)
    (hC₁ : C₁ ≤ p6FineC_C11GT6.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC_C11GT6.{u} Γ.epsilon) :
    1 ≤ C₁ ∧ 1 ≤ C₂ ∧ 0 < Γ.epsilon ∧ Γ.epsilon < 1 ∧
      2 * C₁ ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ ∧
      1000 * C₂ ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ := by
  have hε := epsilon_mem_C11GT6 Γ
  have hc := one_le_fineC_C11CL3.{u} Γ.epsilon
  have hs := Real.sqrt_nonneg (p6FineC_C11GT6.{u} Γ.epsilon)
  have hm : p6FineC_C11GT6.{u} Γ.epsilon ≤ max (p6FineC_C11GT6.{u} Γ.epsilon) 9 := le_max_left _ _
  have h5 := two_mul_fineCX_le_C1P6_C11CL3.{u} Γ
  have h6 := thousand_mul_fineCX_le_C2P6_C11CL3.{u} Γ
  refine ⟨h1, h2, hε.1, by linarith [hε.2], ?_, ?_⟩
  · linarith
  · linarith

theorem chain13_round_C11CW (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ}
    (hC₁ : C₁ ≤ p6FineC_C11GT6.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC_C11GT6.{u} Γ.epsilon) :
    0 < p6FineEta_C11GT6 Γ.epsilon ∧ p6FineEta_C11GT6 Γ.epsilon < Γ.epsilon ∧ Γ.epsilon ≤ 1 / 2 ∧
      p6FineEta_C11GT6 Γ.epsilon ≤ backgroundJetSmallness ThreeSpace ⌈Γ.epsilon⁻¹⌉₊ ∧
      2 * C₁ ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ ∧
      1000 * C₂ ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ := by
  have hε := epsilon_mem_C11GT6 Γ
  have hc := one_le_fineC_C11CL3.{u} Γ.epsilon
  have hs := Real.sqrt_nonneg (p6FineC_C11GT6.{u} Γ.epsilon)
  have hm : p6FineC_C11GT6.{u} Γ.epsilon ≤ max (p6FineC_C11GT6.{u} Γ.epsilon) 9 := le_max_left _ _
  have h5 := two_mul_fineCX_le_C1P6_C11CL3.{u} Γ
  have h6 := thousand_mul_fineCX_le_C2P6_C11CL3.{u} Γ
  have hle := p6FineEta_le_C11GT6 Γ.epsilon
  refine ⟨p6FineEta_pos_C11GT6 hε.1, by linarith, by linarith [hε.2],
    fineEta_le_bJS_C11CL3 Γ.epsilon, ?_, ?_⟩
  · linarith
  · linarith

theorem chain14_etaChain_C11CW (Γ : ClosedBirthConstants) :
    0 < p6FineEta_C11GT6 Γ.epsilon ∧ p6FineEta_C11GT6 Γ.epsilon < 1 / 11 ∧
      p6FineEta_C11GT6 Γ.epsilon < p6EtaN_C11CW Γ :=
  ⟨(fineEta_mem_C11CL2 Γ).1, (fineEta_mem_C11CL2 Γ).2,
    fineEta_lt_neckTol_C11CL3 (epsilon_mem_C11GT6 Γ).1⟩

theorem chain15_badLower_C11CW (Γ : ClosedBirthConstants) :
    (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤ p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6
        Γ.epsilon) ∧
      (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)).toNNReal ≤
        (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)).toNNReal) ∧
    (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤ p6FineC_C11GT6.{u} Γ.epsilon ∧
      (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)).toNNReal ≤
        (p6FineC_C11GT6.{u} Γ.epsilon).toNNReal) :=
  ⟨⟨le_rfl, le_rfl⟩, coarseFine_le_fineC_C11CL3 Γ.epsilon,
    Real.toNNReal_le_toNNReal (coarseFine_le_fineC_C11CL3 Γ.epsilon)⟩

theorem chain16_noCtimeCoupling_C11CW (H : ObservedHistory.{u}) {η C1 C2 : ℝ} (Ctime : ℝ≥0)
    {v : Icc (0 : ℝ) H.horizon} {z : (H.stageAt v).Carrier}
    (hbad : ¬ ∃ W : SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) η C1 C2 z,
      W.capTubeHasNeckChart η) :
    ¬ H.HasSpatialCanonicalTimeControl η C1 C2 Ctime v z :=
  fun h => hbad h.1

theorem chain18_threshold_C11CW {R x : ℝ} (hR : 0 ≤ R) (h : 8 * R ≤ x) : 4 * R ≤ x := by
  linarith

theorem chain19_ceilingTerms_C11CW (Γ : ClosedBirthConstants) :
    2 * p6C1f_C11CW.{u} Γ ≤ p6X1std_C11GT6.{u} Γ ∧
      1000 * p6C2f_C11CW.{u} Γ ≤ p6X2std_C11GT6.{u} Γ := by
  refine ⟨two_mul_fine_le_p6X1std_C11G7.{u} Γ, ?_⟩
  change 1000 * (1200 * p6FineC_C11GT6.{u} Γ.epsilon) ≤ p6X2std_C11GT6.{u} Γ
  have := mul1200k_fine_le_p6X2std_C11G7.{u} Γ
  linarith

theorem chain20_capFine_C11CW (Γ : ClosedBirthConstants) :
    p6CapCs_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤ p6FineC_C11GT6.{u} Γ.epsilon ∧
      p6FineC_C11GT6.{u} Γ.epsilon ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ ∧
      p6FineC_C11GT6.{u} Γ.epsilon ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ ∧
      p6CapCs_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ ∧
      p6CapCs_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ ∧
      capCollarCs_P6HE.{u} Γ.epsilon ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ ∧
      capCollarCs_P6HE.{u} Γ.epsilon ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ :=
  ⟨capFine_le_fineC_C11CL3 Γ.epsilon, fineC_le_C1P6_C11CL3 Γ, fineC_le_C2P6_C11CL3 Γ,
    capFine_le_C1P6_C11CL3 Γ, capFine_le_C2P6_C11CL3 Γ, capCollar_le_C1P6_C11CL3 Γ,
    capCollar_le_C2P6_C11CL3 Γ⟩

def CutTubeDisjoint_C11CW {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : Topology.MetricCutCapEvent P Q a s)
    (p : P.Carrier) : Prop :=
  ∀ i, Disjoint (connectedComponent p) (Set.range (E.transition.trace.tubes.tube i))

section Consumers

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I3 M} {x : M}

theorem fineGood_neck_C11CW (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ}
    (hC₁ : C₁ ≤ p6FineC_C11GT6.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC_C11GT6.{u} Γ.epsilon)
    (hgood : ∃ W : SpatialCanonicalWitness g (p6FineEta_C11GT6 Γ.epsilon) C₁ C₂ x,
      W.capTubeHasNeckChart (p6FineEta_C11GT6 Γ.epsilon)) :
    (∃ W' : SpatialCanonicalWitness g (p6EtaN_C11CW Γ) (p6C1f_C11CW.{u} Γ) (p6C2f_C11CW.{u} Γ) x,
        W'.capTubeHasNeckChart (p6EtaN_C11CW Γ) ∧ W'.HasMargins (p6M_C11CW.{u} Γ)) ∨
      ∃ W : SpatialCanonicalWitness g (p6FineEta_C11GT6 Γ.epsilon) C₁ C₂ x,
        W.capTubeHasNeckChart (p6FineEta_C11GT6 Γ.epsilon) ∧
          ((∃ c d, W.alternative = .cap c d) ∨ W.domain.carrier = connectedComponent x) := by
  have h8 := chain08_neck_C11CW.{u} Γ hC₁ hC₂
  exact fineGood_implies_fineMarginGood_P6ST4 h8.1 (chain09_capPrecision_C11CW Γ).2 h8.2.1
    h8.2.2.1 h8.2.2.2 hgood

theorem fineMarginGood_cap_C11CW (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ} (h1 : 1 ≤ C₁)
    (h2 : 1 ≤ C₂) (hC₁ : C₁ ≤ p6FineC_C11GT6.{u} Γ.epsilon)
    (hC₂ : C₂ ≤ p6FineC_C11GT6.{u} Γ.epsilon)
    (W : SpatialCanonicalWitness g (p6FineEta_C11GT6 Γ.epsilon) C₁ C₂ x)
    (hW : W.capTubeHasNeckChart (p6FineEta_C11GT6 Γ.epsilon))
    (hcap : ∃ c d, W.alternative = .cap c d) :
    ∃ W' : SpatialCanonicalWitness g (p6EtaN_C11CW Γ) (p6C1f_C11CW.{u} Γ) (p6C2f_C11CW.{u} Γ) x,
      W'.capTubeHasNeckChart (p6EtaN_C11CW Γ) ∧ W'.HasMargins (p6M_C11CW.{u} Γ) := by
  have h10 := chain10_capAmplify_C11CW.{u} Γ hC₁ hC₂
  have h11 := chain11_margin_C11CW.{u} Γ h1 h2 hC₁ hC₂
  have h9 := chain09_capPrecision_C11CW Γ
  have h10' : max C₁ 9 + Real.sqrt C₂ ≤ p6C1f_C11CW.{u} Γ := h10.1
  exact fineMarginGood_of_cap_CXCC h9.1 h9.2 (le_trans (add_le_add (le_max_left C₁ 9) le_rfl) h10')
    h10.2 h11.1 W hW hcap

theorem hasMargins_cap_C11CW (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ} (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂)
    (hC₁ : C₁ ≤ p6FineC_C11GT6.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC_C11GT6.{u} Γ.epsilon)
    (W : SpatialCanonicalWitness g (p6FineEta_C11GT6 Γ.epsilon) C₁ C₂ x)
    (hW : W.capTubeHasNeckChart (p6FineEta_C11GT6 Γ.epsilon))
    (hcap : ∃ c d, W.alternative = .cap c d) :
    ∃ W' : SpatialCanonicalWitness g (p6EtaN_C11CW Γ) (C₁ + Real.sqrt C₂) (1200 * C₂) x,
      W'.capTubeHasNeckChart (p6EtaN_C11CW Γ) ∧ W'.HasMargins (p6M_C11CW.{u} Γ) ∧
        W.domain.carrier ⊆ W'.domain.carrier :=
  exists_hasMargins_of_cap_CXCC (chain09_capPrecision_C11CW Γ).1 (chain09_capPrecision_C11CW Γ).2
    W hW hcap (chain11_margin_C11CW.{u} Γ h1 h2 hC₁ hC₂).1

theorem fineGood_cxcc_C11CW (Γ : ClosedBirthConstants) {C₁ C₂ : ℝ} (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂)
    (hC₁ : C₁ ≤ p6FineC_C11GT6.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC_C11GT6.{u} Γ.epsilon)
    (hgood : ∃ W : SpatialCanonicalWitness g (p6FineEta_C11GT6 Γ.epsilon) C₁ C₂ x,
      W.capTubeHasNeckChart (p6FineEta_C11GT6 Γ.epsilon)) :
    (∃ W' : SpatialCanonicalWitness g (p6EtaN_C11CW Γ) (p6C1f_C11CW.{u} Γ) (p6C2f_C11CW.{u} Γ) x,
        W'.capTubeHasNeckChart (p6EtaN_C11CW Γ) ∧ W'.HasMargins (p6M_C11CW.{u} Γ)) ∨
      ∃ W : SpatialCanonicalWitness g (p6FineEta_C11GT6 Γ.epsilon) C₁ C₂ x,
        W.capTubeHasNeckChart (p6FineEta_C11GT6 Γ.epsilon) ∧
          W.domain.carrier = connectedComponent x := by
  have h10 := chain10_capAmplify_C11CW.{u} Γ hC₁ hC₂
  have h11 := chain11_margin_C11CW.{u} Γ h1 h2 hC₁ hC₂
  have h9 := chain09_capPrecision_C11CW Γ
  exact fineGood_implies_fineMarginGood_CXCC h9.1 h9.2 h10.1 h10.2 h11.2 h11.1 hgood

theorem fineGood_cxcc_fixed_C11CW (Γ : ClosedBirthConstants)
    (hgood : ∃ W : SpatialCanonicalWitness g (p6FineEta_C11GT6 Γ.epsilon)
      (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon))
      (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)) x,
      W.capTubeHasNeckChart (p6FineEta_C11GT6 Γ.epsilon)) :
    (∃ W' : SpatialCanonicalWitness g (p6EtaN_C11CW Γ) (p6C1f_C11CW.{u} Γ) (p6C2f_C11CW.{u} Γ) x,
        W'.capTubeHasNeckChart (p6EtaN_C11CW Γ) ∧ W'.HasMargins (p6M_C11CW.{u} Γ)) ∨
      ∃ W : SpatialCanonicalWitness g (p6FineEta_C11GT6 Γ.epsilon)
        (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon))
        (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)) x,
        W.capTubeHasNeckChart (p6FineEta_C11GT6 Γ.epsilon) ∧
          W.domain.carrier = connectedComponent x :=
  fineGood_cxcc_C11CW Γ (one_le_p6CoarseC_C11GT6 _) (one_le_p6CoarseC_C11GT6 _)
    (coarseFine_le_fineC_C11CL3 Γ.epsilon) (coarseFine_le_fineC_C11CL3 Γ.epsilon) hgood

end Consumers

section EventConsumers

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ}

theorem frequently_whole_C11CW (Γ : ClosedBirthConstants) {E : Topology.MetricCutCapEvent P Q a s}
    {p : P.Carrier} {q : Q.Carrier} (hfoot : Footprint_C11CW.{u} Γ E p q) {C₁ C₂ : ℝ}
    (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂) (hC₁ : C₁ ≤ p6FineC_C11GT6.{u} Γ.epsilon)
    (hC₂ : C₂ ≤ p6FineC_C11GT6.{u} Γ.epsilon)
    (hnot : ¬ ∃ W : SpatialCanonicalWitness E.outputMetric Γ.epsilon
      (C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ) (C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ) q,
      W.capTubeHasNeckChart Γ.epsilon) :
    ∃ D : E.BufferedFootprintData_P6ST2 p q Γ.epsilon (p6C1f_C11CW.{u} Γ) (p6C2f_C11CW.{u} Γ)
      (p6M_C11CW.{u} Γ) (p6kk_C11CW Γ),
    ∃ᶠ n in atTop, ∀ W : SpatialCanonicalWitness (E.incoming.flow.base.metric (D.v n))
      (p6FineEta_C11GT6 Γ.epsilon) C₁ C₂ p, W.capTubeHasNeckChart (p6FineEta_C11GT6 Γ.epsilon) →
        W.domain.carrier = connectedComponent p := by
  obtain ⟨D⟩ := hfoot
  have h10 := chain10_capAmplify_C11CW.{u} Γ hC₁ hC₂
  have h11 := chain11_margin_C11CW.{u} Γ h1 h2 hC₁ hC₂
  have h9 := chain09_capPrecision_C11CW Γ
  have h5 := chain05_recover_C11CW.{u} Γ
  exact ⟨D, MetricCutCapEvent.frequently_whole_of_not_witness_CXCC (ηfine := p6EtaN_C11CW Γ) D
    (chain04_etaFine_C11CW Γ).1 h9.1 h10.1 h10.2 h11.2 h11.1 h5.1 h5.2 hnot⟩

theorem frequently_neckFree_C11CW (Γ : ClosedBirthConstants) {E : Topology.MetricCutCapEvent P Q a s}
    {p : P.Carrier} {q : Q.Carrier} (hfoot : Footprint_C11CW.{u} Γ E p q) {C₁ C₂ : ℝ}
    (hC₁ : C₁ ≤ p6FineC_C11GT6.{u} Γ.epsilon) (hC₂ : C₂ ≤ p6FineC_C11GT6.{u} Γ.epsilon)
    (hnot : ¬ ∃ W : SpatialCanonicalWitness E.outputMetric Γ.epsilon
      (C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ) (C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ) q,
      W.capTubeHasNeckChart Γ.epsilon) :
    ∃ D : E.BufferedFootprintData_P6ST2 p q Γ.epsilon (p6C1f_C11CW.{u} Γ) (p6C2f_C11CW.{u} Γ)
      (p6M_C11CW.{u} Γ) (p6kk_C11CW Γ),
    ∃ᶠ n in atTop, ∀ W : SpatialCanonicalWitness (E.incoming.flow.base.metric (D.v n))
      (p6FineEta_C11GT6 Γ.epsilon) C₁ C₂ p, ¬ ∃ nn, W.alternative = .neck nn := by
  obtain ⟨D⟩ := hfoot
  have h8 := chain08_neck_C11CW.{u} Γ hC₁ hC₂
  have h4 := chain04_etaFine_C11CW Γ
  have h5 := chain05_recover_C11CW.{u} Γ
  exact ⟨D, (MetricCutCapEvent.frequently_not_fineMargin_P6ST2 (ηfine := p6EtaN_C11CW Γ) D h4.1
    h5.1 h5.2 hnot).mono fun n hn W => neck_free_of_not_fineMarginGood_P6ST4 h8.1 h4.2.2
    h8.2.1 h8.2.2.1 h8.2.2.2 hn W⟩

theorem frequently_not_wholeComponent_C11CW (Γ : ClosedBirthConstants)
    (E : Topology.MetricCutCapEvent P Q a s) {p : P.Carrier} {q : Q.Carrier} (hcross : E.RegularCrossing p q)
    (htube : CutTubeDisjoint_C11CW.{u} E p) {v : ℕ → ℝ} (hv : ∀ n, v n ∈ Ioo a s)
    (hvt : Tendsto v atTop (𝓝 s)) (hQ : 0 < metricScalarAt E.outputMetric q) {C₁ C₂ : ℝ}
    (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂) (hC₁ : C₁ ≤ p6FineC_C11GT6.{u} Γ.epsilon)
    (hC₂ : C₂ ≤ p6FineC_C11GT6.{u} Γ.epsilon)
    (hnot : ¬ ∃ W : SpatialCanonicalWitness E.outputMetric Γ.epsilon
      (C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ) (C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ) q,
      W.capTubeHasNeckChart Γ.epsilon) :
    ∃ᶠ n in atTop, ¬ ∃ W : SpatialCanonicalWitness (E.incoming.flow.base.metric (v n))
      (p6FineEta_C11GT6 Γ.epsilon) C₁ C₂ p,
      (∃ wh d sc, W.alternative = .positive wh d sc) ∨ ∃ wh R, W.alternative = .round wh R := by
  have h13 := chain13_round_C11CW.{u} Γ hC₁ hC₂
  exact E.frequently_not_wholeComponent_P6SF hcross htube hv hvt hQ h1 h2 h13.1 h13.2.1
    h13.2.2.1 h13.2.2.2.1 h13.2.2.2.2.1 h13.2.2.2.2.2 hnot

theorem wholeComponent_positive_C11CW (Γ : ClosedBirthConstants)
    (E : Topology.MetricCutCapEvent P Q a s) {p : P.Carrier} {q : Q.Carrier} (hcross : E.RegularCrossing p q)
    (htube : CutTubeDisjoint_C11CW.{u} E p) {v : ℕ → ℝ} (hv : ∀ n, v n ∈ Ioo a s)
    (hvt : Tendsto v atTop (𝓝 s)) (hQ : 0 < metricScalarAt E.outputMetric q) {C₁ C₂ : ℝ}
    (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂) (hC₁ : C₁ ≤ p6FineC_C11GT6.{u} Γ.epsilon)
    (hC₂ : C₂ ≤ p6FineC_C11GT6.{u} Γ.epsilon)
    (hfine : ∀ᶠ n in atTop, ∃ W : SpatialCanonicalWitness (E.incoming.flow.base.metric (v n))
      (p6FineEta_C11GT6 Γ.epsilon) C₁ C₂ p, ∃ wh d sc, W.alternative = .positive wh d sc) :
    ∃ W : SpatialCanonicalWitness E.outputMetric Γ.epsilon
      (C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ) (C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ) q,
      W.capTubeHasNeckChart Γ.epsilon ∧ W.domain.carrier = connectedComponent q ∧
        ∃ wh d sc, W.alternative = .positive wh d sc := by
  have h12 := chain12_positive_C11CW.{u} Γ h1 h2 hC₁ hC₂
  exact E.wholeComponent_positive_transfer_P6ST4 hcross htube hv hvt hQ h1 h2 hfine h12.2.2.1
    h12.2.2.2.1 h12.2.2.2.2.1 h12.2.2.2.2.2

end EventConsumers

end DifferentialGeometry.RicciFlow.LongTime
