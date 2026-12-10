module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaFineTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.RequestCofinal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

def BudgetCertificate (Λrec : ℝ) (Cderiv : ℝ≥0) (j : ℕ) (X : BlockState pBase C P g j)
    (ℓ : BlockLookahead X) (req : BlockRequest) : Prop :=
  ((k3BlockConsts P g Λrec Cderiv j ℓ.rNext).2.2.1 ≤ req.Dcut ∧
      (k3BlockConsts P g Λrec Cderiv j ℓ.rNext).2.2.2 ≤ req.mcut ∧
      req.epsCut ≤ (k3BlockConsts P g Λrec Cderiv j ℓ.rNext).2.1 ∧
      req.accuracyCap ≤ (k3BlockConsts P g Λrec Cderiv j ℓ.rNext).1) ∧
    ((k3BlockConsts P g Λrec Cderiv (j - 1) X.radius).2.2.1 ≤ req.Dcut ∧
      (k3BlockConsts P g Λrec Cderiv (j - 1) X.radius).2.2.2 ≤ req.mcut ∧
      req.epsCut ≤ (k3BlockConsts P g Λrec Cderiv (j - 1) X.radius).2.1 ∧
      req.accuracyCap ≤ (k3BlockConsts P g Λrec Cderiv (j - 1) X.radius).1) ∧
    ((eventBlockRequest P g Λrec Cderiv j ℓ.rNext).2.1 ≤ req.Dcut ∧
      (eventBlockRequest P g Λrec Cderiv j ℓ.rNext).2.2.1 ≤ req.mcut ∧
      req.epsCut ≤ (eventBlockRequest P g Λrec Cderiv j ℓ.rNext).1 ∧
      req.accuracyCap ≤ (eventBlockRequest P g Λrec Cderiv j ℓ.rNext).2.2.2) ∧
    ((ureBlockRequest P g Λrec Cderiv j ℓ.rNext).2.1 ≤ req.Dcut ∧
      (ureBlockRequest P g Λrec Cderiv j ℓ.rNext).2.2.1 ≤ req.mcut ∧
      req.epsCut ≤ (ureBlockRequest P g Λrec Cderiv j ℓ.rNext).1 ∧
      req.accuracyCap ≤ (ureBlockRequest P g Λrec Cderiv j ℓ.rNext).2.2.2)

theorem BudgetCertificate.mono {Λrec : ℝ} {Cderiv : ℝ≥0} {j : ℕ}
    {X : BlockState pBase C P g j} {ℓ : BlockLookahead X}
    {req req' : BlockRequest} (h : BudgetCertificate Λrec Cderiv j X ℓ req)
    (he : req'.epsCut ≤ req.epsCut) (hD : req.Dcut ≤ req'.Dcut) (hm : req.mcut ≤ req'.mcut)
    (hc : req'.accuracyCap ≤ req.accuracyCap) :
    BudgetCertificate Λrec Cderiv j X ℓ req' := by
  unfold BudgetCertificate at h ⊢
  obtain ⟨⟨a₁, a₂, a₃, a₄⟩, ⟨b₁, b₂, b₃, b₄⟩, ⟨c₁, c₂, c₃, c₄⟩, ⟨d₁, d₂, d₃, d₄⟩⟩ := h
  exact ⟨⟨a₁.trans hD, a₂.trans hm, he.trans a₃, hc.trans a₄⟩,
    ⟨b₁.trans hD, b₂.trans hm, he.trans b₃, hc.trans b₄⟩,
    ⟨c₁.trans hD, c₂.trans hm, he.trans c₃, hc.trans c₄⟩,
    ⟨d₁.trans hD, d₂.trans hm, he.trans d₃, hc.trans d₄⟩⟩

theorem budgetChoice_certified {Λrec : ℝ} (hΛ : 0 < Λrec) (Cderiv : ℝ≥0) (δ₀ : ℝ)
    (hδ₀ : 0 < δ₀) (j : ℕ) (X : BlockState pBase C P g j) {ℓ : BlockLookahead X}
    (hrNext : 0 < ℓ.rNext) :
    ∃ req : BlockRequest, RequestReady X req ∧
      BudgetCertificate Λrec Cderiv j X ℓ req ∧ RequestCofinal j req ∧
        req.accuracyCap ≤ δ₀ := by
  obtain ⟨req₀, hready, h₁, h₂, h₃, h₄⟩ :=
    budgetChoice_dominating P g hΛ Cderiv j X hrNext
  have hcert : BudgetCertificate Λrec Cderiv j X ℓ req₀ := by
    unfold BudgetCertificate
    exact ⟨h₁, h₂, h₃, h₄⟩
  have hj2 : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
  refine ⟨⟨min req₀.epsCut (1 / ((j : ℝ) + 2)), max req₀.Dcut ((j : ℝ) + 1), max req₀.mcut j,
    min req₀.accuracyCap δ₀⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    hcert.mono (min_le_left _ _) (le_max_left _ _) (le_max_left _ _) (min_le_left _ _),
    ⟨min_le_right _ _, le_max_right _ _, le_max_right _ _⟩, min_le_right _ _⟩
  · exact lt_min hready.cap_pos hδ₀
  · exact (min_le_left _ _).trans hready.cap_le_level
  · exact (min_le_left _ _).trans hready.cap_le_quarter
  · exact lt_min hready.epsCut_pos hj2
  · exact hready.Dcut_pos.trans_le (le_max_left _ _)

theorem exists_budget_tower {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ} {Λrec : ℝ}
    (hΛ : 0 < Λrec) (Cderiv : ℝ≥0) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hstep : ∀ j, BlockStep pBase C P g Cdist cMax Dstar εReserve j)
    (X₀ : BlockState pBase C P g 0) (hX₀ : Inv Cdist cMax Dstar εReserve X₀)
    (hhist : X₀.history = RetainedCoreHistory.atZero P g) (hrad : X₀.radius ≤ 1) :
    ∃ T : BlockTower pBase C P g Cdist cMax Dstar εReserve, ∀ j,
      BudgetCertificate Λrec Cderiv j (T.block j) (T.lookahead j) (T.request j) ∧
        RequestCofinal j (T.request j) ∧ (T.request j).accuracyCap ≤ δ₀ := by
  obtain ⟨T, -, hQ⟩ := tower_of_blockSteps_policy
    (fun j X ℓ req => BudgetCertificate Λrec Cderiv j X ℓ req ∧
      RequestCofinal j req ∧ req.accuracyCap ≤ δ₀)
    (fun j X _ ℓ hℓ => by
      obtain ⟨req, h₁, h₂, h₃, h₄⟩ :=
        budgetChoice_certified hΛ Cderiv δ₀ hδ₀ j X hℓ.rNext_pos
      exact ⟨req, h₁, h₂, h₃, h₄⟩) hstep X₀ hX₀ hhist hrad
  exact ⟨T, hQ⟩

end DifferentialGeometry.RicciFlow.LongTime
