import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfNarrowTuple
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.BlockStepDefs
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def RequestCofinal (j : ℕ) (req : BlockRequest) : Prop :=
  req.epsCut ≤ 1 / ((j : ℝ) + 2) ∧ (j : ℝ) + 1 ≤ req.Dcut ∧ j ≤ req.mcut

def BlockRequest.cofinal (j : ℕ) (cap : ℝ) : BlockRequest :=
  ⟨1 / ((j : ℝ) + 2), (j : ℝ) + 1, j, cap⟩

theorem requestCofinal_cofinal (j : ℕ) (cap : ℝ) :
    RequestCofinal j (BlockRequest.cofinal j cap) :=
  ⟨le_rfl, le_rfl, le_rfl⟩

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem budgetChoice_cofinal (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ) (j : ℕ) :
    ∀ X : BlockState pBase C P g j, Inv Cdist cMax Dstar εReserve X →
      ∀ ℓ : BlockLookahead X, LookaheadReady Cdist cMax Dstar εReserve X ℓ →
        ∃ req : BlockRequest, RequestReady X req ∧ RequestCofinal j req := by
  intro X _ _ _
  have hδ : 0 < X.parameters.delta (preparedSpatialHorizon j) :=
    X.parameters.delta_pos _ (blockActivation_mem j).1
  have hj2 : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
  refine ⟨BlockRequest.cofinal j
    (min (1 / ((j : ℝ) + 2)) (X.parameters.delta (preparedSpatialHorizon j) / 4)), ?_,
    requestCofinal_cofinal _ _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change 0 < min (1 / ((j : ℝ) + 2)) (X.parameters.delta (preparedSpatialHorizon j) / 4)
    exact lt_min hj2 (by positivity)
  · exact min_le_left _ _
  · exact min_le_right _ _
  · exact hj2
  · change 0 < (j : ℝ) + 1
    positivity

theorem requestCofinal_eventually {ε : ℝ} (hε : 0 < ε) (D : ℝ) (m : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ req : BlockRequest, RequestCofinal j req →
      req.epsCut ≤ ε ∧ D ≤ req.Dcut ∧ m ≤ req.mcut := by
  refine eventually_atTop.2 ⟨max (max ⌈1 / ε⌉₊ ⌈D⌉₊) m, fun j hj req hreq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hreq
  have hj1 : ⌈1 / ε⌉₊ ≤ j := (le_max_left _ _).trans ((le_max_left _ _).trans hj)
  have hj2 : ⌈D⌉₊ ≤ j := (le_max_right _ _).trans ((le_max_left _ _).trans hj)
  have hj3 : m ≤ j := (le_max_right _ _).trans hj
  refine ⟨h1.trans ?_, ?_, hj3.trans h3⟩
  · have hjR : 1 / ε ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj1)
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at hjR
    nlinarith
  · have hjR : D ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj2)
    linarith

theorem fine_request_of_cofinal {j : ℕ} {X : BlockState pBase C P g j}
    {Y : BlockState pBase C P g (j + 1)} {d eta : ℝ} {req : BlockRequest}
    (hcof : RequestCofinal j req)
    (W : PreparedSpatialStepRetention X Y d eta req.epsCut req.Dcut req.mcut) :
    W.fineParameters.modelAccuracy ≤ 1 / ((j : ℝ) + 2) ∧
      (j : ℝ) + 1 ≤ W.fineParameters.modelRadius ∧ j ≤ W.fineParameters.modelOrder :=
  ⟨W.fine_accuracy.trans hcof.1, hcof.2.1.trans W.fine_radius, hcof.2.2.trans W.fine_order⟩

variable {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}

theorem tower_fine_request_eventually
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve)
    (hcof : ∀ j, RequestCofinal j (T.request j)) {ε : ℝ} (hε : 0 < ε) (D : ℝ) (m : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ W : PreparedSpatialStepRetention (T.block j) (T.block (j + 1))
        (T.accuracy j) (1 / ((j : ℝ) + 2)) (T.request j).epsCut (T.request j).Dcut
        (T.request j).mcut,
      W.fineParameters.modelAccuracy ≤ ε ∧ D ≤ W.fineParameters.modelRadius ∧
        m ≤ W.fineParameters.modelOrder := by
  filter_upwards [requestCofinal_eventually hε D m] with j hj W
  obtain ⟨h1, h2, h3⟩ := hj (T.request j) (hcof j)
  exact ⟨W.fine_accuracy.trans h1, h2.trans W.fine_radius, h3.trans W.fine_order⟩

theorem tower_accuracy_eventually_le
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, T.accuracy j ≤ ε := by
  have h : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 2) ≤ ε := by
    refine eventually_atTop.2 ⟨⌈1 / ε⌉₊, fun j hj => ?_⟩
    have hjR : 1 / ε ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at hjR
    nlinarith
  filter_upwards [h] with j hj
  exact (T.toChain.accuracy_le j).trans hj

theorem delta_lower_bound_of_antitone (q : CutoffParameters)
    (hanti : AntitoneOn q.delta (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    0 < q.delta T ∧ ∀ t ∈ Icc (0 : ℝ) T, q.delta T ≤ q.delta t :=
  ⟨q.delta_pos T hT, fun _ ht => hanti ht.1 hT ht.2⟩

theorem state_delta_lower_bound {j : ℕ} (X : BlockState pBase C P g j) {T : ℝ}
    (hT : 0 ≤ T) :
    0 < X.parameters.delta T ∧ ∀ t ∈ Icc (0 : ℝ) T, X.parameters.delta T ≤ X.parameters.delta t :=
  delta_lower_bound_of_antitone X.parameters X.delta_antitone hT

theorem preparedSpatialHorizon_lt_succ (j : ℕ) :
    preparedSpatialHorizon j < preparedSpatialHorizon (j + 1) := by
  cases j with
  | zero => norm_num [preparedSpatialHorizon]
  | succ n =>
    change (3 : ℝ) ^ n < (3 : ℝ) ^ (n + 1)
    exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n)

theorem accuracy_le_delta_on_block
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve) (j : ℕ) :
    0 < T.accuracy j ∧ ∀ t ∈ Icc (0 : ℝ) (preparedSpatialHorizon (j + 1)),
      T.accuracy j ≤ (T.block (j + 1)).parameters.delta t := by
  refine ⟨(T.extension j).accuracy_pos, fun t ht => ?_⟩
  have hb : 0 ≤ preparedSpatialHorizon (j + 1) := ht.1.trans ht.2
  have hafter := (T.extension j).successor.delta_after (preparedSpatialHorizon (j + 1))
    (preparedSpatialHorizon_lt_succ j)
  rw [← hafter]
  exact (state_delta_lower_bound (T.block (j + 1)) hb).2 t ht

theorem exists_pos_lower_bound_finite (f : ℕ → ℝ) (hf : ∀ j, 0 < f j) (J : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ j ≤ J, δ₀ ≤ f j := by
  induction J with
  | zero => exact ⟨f 0, hf 0, fun j hj => by rw [Nat.le_zero.mp hj]⟩
  | succ J ih =>
    obtain ⟨δ₀, hδ, hle⟩ := ih
    refine ⟨min δ₀ (f (J + 1)), lt_min hδ (hf _), fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (J + 1) with h | h
    · exact (min_le_left _ _).trans (hle j (Nat.lt_succ_iff.mp h))
    · rw [show j = J + 1 from le_antisymm hj h]
      exact min_le_right _ _

theorem tower_accuracy_lower_bound_finite
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve) (J : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ j ≤ J, δ₀ ≤ T.accuracy j :=
  exists_pos_lower_bound_finite T.accuracy (fun j => (T.extension j).accuracy_pos) J

theorem chainDiagonal_delta_lower_bound
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve) {t : ℝ} (ht : 0 ≤ t) :
    0 < (chainDiagonal T.toChain).delta t ∧
      ∀ s ∈ Icc (0 : ℝ) t, (chainDiagonal T.toChain).delta t ≤
        (chainDiagonal T.toChain).delta s := by
  obtain ⟨F, q, κ, records, ε, C1, C2, hTower, hdiag, -, -, -, hδanti, -⟩ :=
    w1_of_preparedSpatialChain T.toChain
  refine ⟨(chainDiagonal T.toChain).delta_pos t ht, fun s hs => ?_⟩
  rw [← hdiag t ht, ← hdiag s hs.1]
  exact (delta_lower_bound_of_antitone q hδanti ht).2 s hs

end DifferentialGeometry.RicciFlow.LongTime
