import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6CeilingDomC11CL2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6HnotFinalCwwP6HN
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelOuterGates
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def spatialWitnessTimeCeiling (ε : ℝ) : ℝ≥0 :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (RetainedCoreHistory.hnotK_cww.{u} h.1 h.2)
  else 1

def spatialWitnessCeiling (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose
      (Classical.choose_spec (RetainedCoreHistory.hnotK_cww.{u} h.1 h.2))
  else 1

theorem one_le_csHN_CHN (ε : ℝ) : 1 ≤ spatialWitnessCeiling.{u} ε := by
  by_cases h : 0 < ε ∧ ε < 1 / 11
  · unfold spatialWitnessCeiling
    rw [dite_eq_left h]
    exact (Classical.choose_spec
      (Classical.choose_spec (RetainedCoreHistory.hnotK_cww.{u} h.1 h.2))).2.1
  · unfold spatialWitnessCeiling
    rw [dite_eq_right h]

def p6CoarseCHN (η : ℝ) : ℝ :=
  max (p6CoarseC.{u} η) (max (spatialWitnessCeiling.{u} η) ((spatialWitnessTimeCeiling.{u} η : ℝ≥0) : ℝ))

def p6BadCHN (Γ : ClosedBirthConstants) : ℝ :=
  max (p6BadC.{u} Γ) (p6CoarseCHN.{u} (p6FineEta Γ.epsilon))

def extendedFirstCeilingTerm (Γ : ClosedBirthConstants) : ℝ :=
  max (p6X1std.{u} Γ)
    (max (2 * (max (p6BadCHN.{u} Γ) 9 + Real.sqrt (p6BadCHN.{u} Γ)))
      (spatialWitnessCeiling.{u} Γ.epsilon))

def extendedSecondCeilingTerm (Γ : ClosedBirthConstants) : ℝ :=
  max (p6X2std.{u} Γ)
    (max (1200000 * p6BadCHN.{u} Γ) (spatialWitnessCeiling.{u} Γ.epsilon))

def extendedTimeCeiling (Γ : ClosedBirthConstants) : ℝ≥0 :=
  max (p6Ctime.{u} Γ)
    (max (C1P6.{u} extendedFirstCeilingTerm.{u} Γ).toNNReal (spatialWitnessTimeCeiling.{u} Γ.epsilon))

theorem p6X1std_le_p6X1HN_CHN (Γ : ClosedBirthConstants) :
    p6X1std.{u} Γ ≤ extendedFirstCeilingTerm.{u} Γ := le_max_left _ _

theorem p6X2std_le_p6X2HN_CHN (Γ : ClosedBirthConstants) :
    p6X2std.{u} Γ ≤ extendedSecondCeilingTerm.{u} Γ := le_max_left _ _

theorem C1P6std_le_C1P6HN_CHN (Γ : ClosedBirthConstants) :
    C1P6.{u} p6X1std.{u} Γ ≤ C1P6.{u} extendedFirstCeilingTerm.{u} Γ :=
  max_le_max le_rfl (p6X1std_le_p6X1HN_CHN Γ)

theorem C2P6std_le_C2P6HN_CHN (Γ : ClosedBirthConstants) :
    C2P6.{u} p6X2std.{u} Γ ≤ C2P6.{u} extendedSecondCeilingTerm.{u} Γ :=
  max_le_max le_rfl (p6X2std_le_p6X2HN_CHN Γ)

theorem p6Ctime_le_p6CtimeHN_CHN (Γ : ClosedBirthConstants) :
    p6Ctime.{u} Γ ≤ extendedTimeCeiling.{u} Γ := le_max_left _ _

theorem Ctime_le_p6CtimeHN_CHN (Γ : ClosedBirthConstants) :
    Γ.Ctime ≤ extendedTimeCeiling.{u} Γ :=
  (Ctime_le_p6Ctime.{u} Γ).trans (p6Ctime_le_p6CtimeHN_CHN Γ)

theorem C1ceil_le_C1P6HN_CHN (Γ : ClosedBirthConstants) :
    C1ceil.{u} Γ ≤ C1P6.{u} extendedFirstCeilingTerm.{u} Γ := le_max_left _ _

theorem C2ceil_le_C2P6HN_CHN (Γ : ClosedBirthConstants) :
    C2ceil.{u} Γ ≤ C2P6.{u} extendedSecondCeilingTerm.{u} Γ := le_max_left _ _

theorem le_C1P6HN_of_std_CHN {Γ : ClosedBirthConstants} {x : ℝ}
    (h : x ≤ C1P6.{u} p6X1std.{u} Γ) :
    x ≤ C1P6.{u} extendedFirstCeilingTerm.{u} Γ := h.trans (C1P6std_le_C1P6HN_CHN Γ)

theorem le_C2P6HN_of_std_CHN {Γ : ClosedBirthConstants} {x : ℝ}
    (h : x ≤ C2P6.{u} p6X2std.{u} Γ) :
    x ≤ C2P6.{u} extendedSecondCeilingTerm.{u} Γ := h.trans (C2P6std_le_C2P6HN_CHN Γ)

theorem le_p6CtimeHN_of_std_CHN {Γ : ClosedBirthConstants} {x : ℝ≥0}
    (h : x ≤ p6Ctime.{u} Γ) : x ≤ extendedTimeCeiling.{u} Γ :=
  h.trans (p6Ctime_le_p6CtimeHN_CHN Γ)

theorem csHN_le_C1P6HN_CHN (Γ : ClosedBirthConstants) :
    spatialWitnessCeiling.{u} Γ.epsilon ≤ C1P6.{u} extendedFirstCeilingTerm.{u} Γ :=
  ((le_max_right _ _).trans (le_max_right _ _) : _ ≤ extendedFirstCeilingTerm.{u} Γ).trans
    (X_le extendedFirstCeilingTerm.{u} Γ)

theorem csHN_le_C2P6HN_CHN (Γ : ClosedBirthConstants) :
    spatialWitnessCeiling.{u} Γ.epsilon ≤ C2P6.{u} extendedSecondCeilingTerm.{u} Γ :=
  ((le_max_right _ _).trans (le_max_right _ _) : _ ≤ extendedSecondCeilingTerm.{u} Γ).trans
    (X_le_C2P6_C11GT6 extendedSecondCeilingTerm.{u} Γ)

theorem ctHN_le_p6CtimeHN_CHN (Γ : ClosedBirthConstants) :
    spatialWitnessTimeCeiling.{u} Γ.epsilon ≤ extendedTimeCeiling.{u} Γ :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem p6CoarseC_le_p6CoarseCHN (η : ℝ) :
    p6CoarseC.{u} η ≤ p6CoarseCHN.{u} η := le_max_left _ _

theorem csHN_le_p6CoarseCHN (η : ℝ) :
    spatialWitnessCeiling.{u} η ≤ p6CoarseCHN.{u} η :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem ctHN_le_p6CoarseCHN (η : ℝ) :
    ((spatialWitnessTimeCeiling.{u} η : ℝ≥0) : ℝ) ≤ p6CoarseCHN.{u} η :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem one_le_p6CoarseCHN (η : ℝ) : 1 ≤ p6CoarseCHN.{u} η :=
  (one_le_p6CoarseC.{u} η).trans (p6CoarseC_le_p6CoarseCHN η)

theorem ctHN_le_toNNReal_p6CoarseCHN (η : ℝ) :
    spatialWitnessTimeCeiling.{u} η ≤ (p6CoarseCHN.{u} η).toNNReal := by
  have h := Real.toNNReal_le_toNNReal (ctHN_le_p6CoarseCHN.{u} η)
  rwa [Real.toNNReal_coe] at h

theorem p6BadC_le_p6BadCHN (Γ : ClosedBirthConstants) :
    p6BadC.{u} Γ ≤ p6BadCHN.{u} Γ := le_max_left _ _

theorem coarseHNFine_le_p6BadCHN (Γ : ClosedBirthConstants) :
    p6CoarseCHN.{u} (p6FineEta Γ.epsilon) ≤ p6BadCHN.{u} Γ := le_max_right _ _

theorem coarseFine_le_p6BadCHN (Γ : ClosedBirthConstants) :
    p6CoarseC.{u} (p6FineEta Γ.epsilon) ≤ p6BadCHN.{u} Γ :=
  (p6CoarseC_le_p6CoarseCHN _).trans (coarseHNFine_le_p6BadCHN Γ)

theorem one_le_p6BadCHN (Γ : ClosedBirthConstants) : 1 ≤ p6BadCHN.{u} Γ :=
  (one_le_p6BadC.{u} Γ).trans (p6BadC_le_p6BadCHN Γ)

theorem C1ceil_le_p6BadCHN (Γ : ClosedBirthConstants) :
    C1ceil.{u} Γ ≤ p6BadCHN.{u} Γ :=
  (C1ceil_le_p6BadC.{u} Γ).trans (p6BadC_le_p6BadCHN Γ)

theorem C2ceil_le_p6BadCHN (Γ : ClosedBirthConstants) :
    C2ceil.{u} Γ ≤ p6BadCHN.{u} Γ :=
  (C2ceil_le_p6BadC.{u} Γ).trans (p6BadC_le_p6BadCHN Γ)

theorem two_mul_badHN_le_p6X1HN_CHN (Γ : ClosedBirthConstants) :
    2 * (max (p6BadCHN.{u} Γ) 9 + Real.sqrt (p6BadCHN.{u} Γ)) ≤ extendedFirstCeilingTerm.{u} Γ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem mul1200k_badHN_le_p6X2HN_CHN (Γ : ClosedBirthConstants) :
    1200000 * p6BadCHN.{u} Γ ≤ extendedSecondCeilingTerm.{u} Γ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem p6BadCHN_le (Γ : ClosedBirthConstants) :
    p6BadCHN.{u} Γ ≤ C1P6.{u} extendedFirstCeilingTerm.{u} Γ := by
  have h := (two_mul_badHN_le_p6X1HN_CHN.{u} Γ).trans (X_le extendedFirstCeilingTerm.{u} Γ)
  have hs := Real.sqrt_nonneg (p6BadCHN.{u} Γ)
  have hm : p6BadCHN.{u} Γ ≤ max (p6BadCHN.{u} Γ) 9 := le_max_left _ _
  have h9 : (9 : ℝ) ≤ max (p6BadCHN.{u} Γ) 9 := le_max_right _ _
  linarith

theorem p6BadCHN_le_C2P6HN_CHN (Γ : ClosedBirthConstants) :
    p6BadCHN.{u} Γ ≤ C2P6.{u} extendedSecondCeilingTerm.{u} Γ := by
  have h := (mul1200k_badHN_le_p6X2HN_CHN.{u} Γ).trans (X_le_C2P6_C11GT6 extendedSecondCeilingTerm.{u} Γ)
  have h1 := one_le_p6BadCHN.{u} Γ
  linarith

theorem toNNReal_le_p6CtimeHN_CHN (Γ : ClosedBirthConstants) {x : ℝ}
    (hx : x ≤ C1P6.{u} extendedFirstCeilingTerm.{u} Γ) : x.toNNReal ≤ extendedTimeCeiling.{u} Γ :=
  (Real.toNNReal_le_toNNReal hx).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem badTimeHN_le_p6CtimeHN_CHN (Γ : ClosedBirthConstants) :
    (p6BadCHN.{u} Γ).toNNReal ≤ extendedTimeCeiling.{u} Γ :=
  toNNReal_le_p6CtimeHN_CHN Γ (p6BadCHN_le Γ)

theorem coarseTime_le_p6CtimeHN_CHN (Γ : ClosedBirthConstants) :
    (p6CoarseC.{u} Γ.epsilon).toNNReal ≤ extendedTimeCeiling.{u} Γ :=
  le_p6CtimeHN_of_std_CHN (coarseTime_le_p6Ctime.{u} Γ)

theorem coarse_le_C1P6HN_CHN (Γ : ClosedBirthConstants) :
    p6CoarseC.{u} Γ.epsilon ≤ C1P6.{u} extendedFirstCeilingTerm.{u} Γ :=
  le_C1P6HN_of_std_CHN (coarse_le_C1P6std_C11GT6.{u} Γ)

theorem coarse_le_C2P6HN_CHN (Γ : ClosedBirthConstants) :
    p6CoarseC.{u} Γ.epsilon ≤ C2P6.{u} extendedSecondCeilingTerm.{u} Γ :=
  le_C2P6HN_of_std_CHN (coarse_le_C2P6std_C11GT6.{u} Γ)

theorem p6CtimeHN_bounds_CHN (Γ : ClosedBirthConstants) :
    Γ.Ctime ≤ extendedTimeCeiling.{u} Γ ∧
      (p6CoarseC.{u} Γ.epsilon).toNNReal ≤ extendedTimeCeiling.{u} Γ :=
  ⟨Ctime_le_p6CtimeHN_CHN Γ, coarseTime_le_p6CtimeHN_CHN Γ⟩

theorem coarseHNFineTime_le_p6CtimeHN_CHN (Γ : ClosedBirthConstants) :
    (p6CoarseCHN.{u} (p6FineEta Γ.epsilon)).toNNReal ≤ extendedTimeCeiling.{u} Γ :=
  toNNReal_le_p6CtimeHN_CHN Γ
    ((coarseHNFine_le_p6BadCHN Γ).trans (p6BadCHN_le Γ))

theorem coarseFineTime_le_p6CtimeHN_CHN (Γ : ClosedBirthConstants) :
    (p6CoarseC.{u} (p6FineEta Γ.epsilon)).toNNReal ≤ extendedTimeCeiling.{u} Γ :=
  toNNReal_le_p6CtimeHN_CHN Γ
    ((coarseFine_le_p6BadCHN Γ).trans (p6BadCHN_le Γ))

theorem hdomF_twoLevel_CHN (Γ : ClosedBirthConstants) :
    p6BadCHN.{u} Γ ≤ C1P6.{u} extendedFirstCeilingTerm.{u} Γ ∧
      p6BadCHN.{u} Γ ≤ C2P6.{u} extendedSecondCeilingTerm.{u} Γ ∧
      (p6CoarseCHN.{u} (p6FineEta Γ.epsilon)).toNNReal ≤ extendedTimeCeiling.{u} Γ :=
  ⟨p6BadCHN_le Γ, p6BadCHN_le_C2P6HN_CHN Γ, coarseHNFineTime_le_p6CtimeHN_CHN Γ⟩

theorem hdomF_twoLevel_of_le_CHN (Γ : ClosedBirthConstants) {Ctime Ctime₁ : ℝ≥0}
    (hCt : extendedTimeCeiling.{u} Γ ≤ Ctime) (hCt₁ : Ctime₁ ≤ (p6BadCHN.{u} Γ).toNNReal) :
    p6BadCHN.{u} Γ ≤ C1P6.{u} extendedFirstCeilingTerm.{u} Γ ∧
      p6BadCHN.{u} Γ ≤ C2P6.{u} extendedSecondCeilingTerm.{u} Γ ∧ Ctime₁ ≤ Ctime :=
  ⟨p6BadCHN_le Γ, p6BadCHN_le_C2P6HN_CHN Γ,
    hCt₁.trans ((badTimeHN_le_p6CtimeHN_CHN Γ).trans hCt)⟩

theorem hdomL_badHN_CHN (Γ : ClosedBirthConstants) :
    2 * (max (p6BadCHN.{u} Γ) 9 + Real.sqrt (p6BadCHN.{u} Γ)) ≤
        C1P6.{u} extendedFirstCeilingTerm.{u} Γ ∧
      1200000 * p6BadCHN.{u} Γ ≤ C2P6.{u} extendedSecondCeilingTerm.{u} Γ :=
  ⟨(two_mul_badHN_le_p6X1HN_CHN.{u} Γ).trans (X_le extendedFirstCeilingTerm.{u} Γ),
    (mul1200k_badHN_le_p6X2HN_CHN.{u} Γ).trans (X_le_C2P6_C11GT6 extendedSecondCeilingTerm.{u} Γ)⟩

def htransMBadHN_CHN (Γ : ClosedBirthConstants) : ℝ :=
  min (1 / 20) (1 / (10 * p6BadCHN.{u} Γ * Real.sqrt (p6BadCHN.{u} Γ)))

theorem htransMBadHN_pos_CHN (Γ : ClosedBirthConstants) : 0 < htransMBadHN_CHN.{u} Γ := by
  have h1 := one_le_p6BadCHN.{u} Γ
  have hs : 0 < Real.sqrt (p6BadCHN.{u} Γ) := Real.sqrt_pos.mpr (by linarith)
  have hc : 0 < 10 * p6BadCHN.{u} Γ * Real.sqrt (p6BadCHN.{u} Γ) := by positivity
  exact lt_min (by norm_num) (by positivity)

theorem hrestP_bad_numerics_CHN (Γ : ClosedBirthConstants) {C1 C2 : ℝ} {Ctime : ℝ≥0}
    (h1 : C1P6.{u} extendedFirstCeilingTerm.{u} Γ ≤ C1)
    (h2 : C2P6.{u} extendedSecondCeilingTerm.{u} Γ ≤ C2)
    (ht : extendedTimeCeiling.{u} Γ ≤ Ctime) :
    p6CoarseCHN.{u} (p6FineEta Γ.epsilon) ≤ p6BadCHN.{u} Γ ∧
      2 * (max (p6BadCHN.{u} Γ) 9 + Real.sqrt (p6BadCHN.{u} Γ)) ≤ C1 ∧
      1200000 * p6BadCHN.{u} Γ ≤ C2 ∧
      (p6CoarseCHN.{u} (p6FineEta Γ.epsilon)).toNNReal ≤ Ctime :=
  ⟨coarseHNFine_le_p6BadCHN Γ, (hdomL_badHN_CHN.{u} Γ).1.trans h1,
    (hdomL_badHN_CHN.{u} Γ).2.trans h2, (coarseHNFineTime_le_p6CtimeHN_CHN.{u} Γ).trans ht⟩

theorem capCollar_le_C1P6HN_CHN (Γ : ClosedBirthConstants) :
    capCollarCs.{u} Γ.epsilon ≤ C1P6.{u} extendedFirstCeilingTerm.{u} Γ :=
  le_C1P6HN_of_std_CHN (cap_collar_constant_le_first_ceiling.{u} Γ)

theorem capCollar_le_C2P6HN_CHN (Γ : ClosedBirthConstants) :
    capCollarCs.{u} Γ.epsilon ≤ C2P6.{u} extendedSecondCeilingTerm.{u} Γ :=
  le_C2P6HN_of_std_CHN (capCollar_le_C2P6_C11CL3.{u} Γ)

theorem capCs_le_C1P6HN_CHN (Γ : ClosedBirthConstants) :
    p6CapCs.{u} Γ.epsilon ≤ C1P6.{u} extendedFirstCeilingTerm.{u} Γ :=
  le_C1P6HN_of_std_CHN (capCs_le_C1P6std_C11GT6.{u} Γ)

theorem capCs_le_C2P6HN_CHN (Γ : ClosedBirthConstants) :
    p6CapCs.{u} Γ.epsilon ≤ C2P6.{u} extendedSecondCeilingTerm.{u} Γ :=
  le_C2P6HN_of_std_CHN (capCs_le_C2P6std_C11GT6.{u} Γ)

theorem capWitness_at_C1P6HN_CHN (Γ : ClosedBirthConstants) :
    ∃ (Rcap : ℝ) (mcap : ℕ) (εcap : ℝ), 0 < εcap ∧
    ∀ {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : Topology.MetricCutCapEvent P Q a s}
      {fixed : StaticCapScaffold} {D ε₀ : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
      (S : E.PresentedStaticCap fixed D m ε₀ b), S.hasCanonicalWindow →
      ε₀ ≤ εcap → Rcap ≤ D → mcap ≤ m → ∀ x : ThreeBall,
      ∃ W : SpatialCanonicalWitness E.outputMetric Γ.epsilon
          (C1P6.{u} extendedFirstCeilingTerm.{u} Γ) (C2P6.{u} extendedSecondCeilingTerm.{u} Γ)
          (S.inclusion (S.witness.cap x)),
        W.capTubeHasNeckChart Γ.epsilon := by
  obtain ⟨Rcap, mcap, εcap, -, hεcap, hW⟩ :=
    p6CapCs_spec.{u} (epsilon_mem Γ).1 (epsilon_mem Γ).2
  exact ⟨Rcap, mcap, εcap, hεcap, fun S hS h1 h2 h3 x =>
    hW S hS h1 h2 h3 _ _ (capCs_le_C1P6HN_CHN Γ) (capCs_le_C2P6HN_CHN Γ) x⟩

theorem ctime_le_p6CtimeHN_of_fine_CHN {Γf Γ : ClosedBirthConstants}
    (hfine : FineOf.{u} Γf Γ) : Γf.Ctime ≤ extendedTimeCeiling.{u} Γ :=
  hfine.2.2.2.trans (Ctime_le_p6CtimeHN_CHN Γ)

end DifferentialGeometry.RicciFlow.LongTime
