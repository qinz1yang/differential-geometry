module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ScalarLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalLimitFrontierInputs
public import DifferentialGeometry.Analysis.Pinching.Rescale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalLocalPropagationOfHarnackCollapse
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalDerivativeBoundReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NoControlledRadiusShell
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.UniformScalarBounds
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

abbrev TerminalScalarBoundedAbove {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∃ C : ℝ, ∀ i : ℕ, ∀ x : (X.term i).M, (X.term i).S.scalar 0 x ≤ C

abbrev BoundedDistanceToBasepoint {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∃ R : ℝ, ∀ i : ℕ, ∀ x : (X.term i).M,
    DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint x ≤ R

abbrev TerminalScalarEscape {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  BoundedAtDistance X ∧
    ∀ C : ℝ, ∃ i : ℕ, ∃ x : (X.term i).M, C < (X.term i).S.scalar 0 x

abbrev ExhaustedWithinRadius {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (r : ℝ) : Prop :=
  ∃ R : ℝ, R < r ∧ ∀ i : ℕ, ∀ x : (X.term i).M,
    DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric 0) (X.term i).basepoint x ≤ R

abbrev NoTerminalScalarEscapeShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, ¬ TerminalScalarEscape X

abbrev BoundedDistanceToBasepointShell.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi, BoundedDistanceToBasepoint X

theorem terminalScalarEscape_iff_boundedAtDistance_and_not_boundedAbove
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi) :
    TerminalScalarEscape X ↔ BoundedAtDistance X ∧ ¬ TerminalScalarBoundedAbove X := by
  constructor
  · rintro ⟨hbdd, hunbounded⟩
    refine ⟨hbdd, fun habove => ?_⟩
    obtain ⟨C, hC⟩ := habove
    obtain ⟨i, x, hx⟩ := hunbounded C
    exact absurd (hC i x) (not_le.mpr hx)
  · rintro ⟨hbdd, habove⟩
    refine ⟨hbdd, fun C => ?_⟩
    by_contra hcon
    exact habove ⟨C, fun i x => le_of_not_gt fun hlt => hcon ⟨i, x, hlt⟩⟩

theorem terminalScalarBoundedAbove_of_boundedAtDistance_and_boundedDistanceToBasepoint
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (hbdd : BoundedAtDistance X) (hdiam : BoundedDistanceToBasepoint X) :
    TerminalScalarBoundedAbove X := by
  obtain ⟨R, hR⟩ := hdiam
  obtain ⟨C, hC⟩ := hbdd (max R 0 + 1) (by positivity)
  exact ⟨C, fun i x => hC i x (le_trans (hR i x) (by linarith [le_max_left R 0]))⟩

theorem boundedAtDistance_of_terminalScalarBoundedAbove
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (h : TerminalScalarBoundedAbove X) : BoundedAtDistance X := by
  obtain ⟨C, hC⟩ := h
  exact fun _ _ => ⟨C, fun i y _ => hC i y⟩

theorem noTerminalScalarEscapeShell_of_uniformTerminalScalarUpperBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformTerminalScalarUpperBoundShell.{u} kappa sigma Phi) :
    NoTerminalScalarEscapeShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, hbound⟩ := h
  refine ⟨epsStar, hepsStar, fun eps heps hle X hesc => ?_⟩
  obtain ⟨C, _hC, hCbound⟩ := hbound eps heps hle X
  obtain ⟨i, x, hx⟩ := hesc.2 C
  exact absurd (hCbound i x) (not_le.mpr hx)

theorem noTerminalScalarEscapeShell_of_uniformScalarUpperBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformScalarUpperBoundShell.{u} kappa sigma Phi) :
    NoTerminalScalarEscapeShell.{u} kappa sigma Phi :=
  noTerminalScalarEscapeShell_of_uniformTerminalScalarUpperBoundShell
    (uniformTerminalScalarUpperBoundShell_of_uniformScalarUpperBoundShell h)

theorem noTerminalScalarEscapeShell_of_boundedDistanceToBasepointShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : BoundedDistanceToBasepointShell.{u} kappa sigma Phi) :
    NoTerminalScalarEscapeShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, hdiam⟩ := h
  refine ⟨epsStar, hepsStar, fun eps heps hle X hesc => ?_⟩
  obtain ⟨C, hC⟩ :=
    terminalScalarBoundedAbove_of_boundedAtDistance_and_boundedDistanceToBasepoint X
      hesc.1 (hdiam eps heps hle X)
  obtain ⟨i, x, hx⟩ := hesc.2 C
  exact absurd (hC i x) (not_le.mpr hx)

theorem
  uniformTerminalScalarUpperBoundShell_iff_boundedAtDistanceShell_and_noTerminalScalarEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    UniformTerminalScalarUpperBoundShell.{u} kappa sigma Phi ↔
      BoundedAtDistanceShell.{u} kappa sigma Phi ∧
        NoTerminalScalarEscapeShell.{u} kappa sigma Phi := by
  constructor
  · intro h
    exact ⟨boundedAtDistanceShell_of_uniformTerminalScalarUpperBoundShell h,
      noTerminalScalarEscapeShell_of_uniformTerminalScalarUpperBoundShell h⟩
  · rintro ⟨⟨e₁, he₁, h₁⟩, ⟨e₂, he₂, h₂⟩⟩
    refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps heps hle X => ?_⟩
    have hbdd : BoundedAtDistance X := h₁ eps heps (le_trans hle (min_le_left e₁ e₂)) X
    have hno : ¬ TerminalScalarEscape X := h₂ eps heps (le_trans hle (min_le_right e₁ e₂)) X
    have habove : TerminalScalarBoundedAbove X := by
      by_contra hcon
      exact hno ((terminalScalarEscape_iff_boundedAtDistance_and_not_boundedAbove X).mpr
        ⟨hbdd, hcon⟩)
    obtain ⟨C, hC⟩ := habove
    exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
      fun i x => le_trans (hC i x) (le_max_left C 1)⟩

theorem
  uniformTerminalScalarUpperBoundShell_of_boundedAtDistanceShell_and_boundedDistanceToBasepointShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hshell : BoundedAtDistanceShell.{u} kappa sigma Phi)
    (hdiam : BoundedDistanceToBasepointShell.{u} kappa sigma Phi) :
    UniformTerminalScalarUpperBoundShell.{u} kappa sigma Phi := by
  obtain ⟨e₁, he₁, h₁⟩ := hshell
  obtain ⟨e₂, he₂, h₂⟩ := hdiam
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps heps hle X => ?_⟩
  obtain ⟨C, hC⟩ :=
    terminalScalarBoundedAbove_of_boundedAtDistance_and_boundedDistanceToBasepoint X
      (h₁ eps heps (le_trans hle (min_le_left e₁ e₂)) X)
      (h₂ eps heps (le_trans hle (min_le_right e₁ e₂)) X)
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
    fun i x => le_trans (hC i x) (le_max_left C 1)⟩

theorem noSubsequenceCurvatureEscapeShell_of_uniformTerminalScalarUpperBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformTerminalScalarUpperBoundShell.{u} kappa sigma Phi) :
    NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi :=
  noSubsequenceCurvatureEscapeShell_of_boundedAtDistanceShell
    (boundedAtDistanceShell_of_uniformTerminalScalarUpperBoundShell h)

theorem uniform_terminal_scalar_bound_of_bounded_distance_and_no_curvature_escape
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hdiam : BoundedDistanceToBasepointShell.{u} kappa sigma Phi)
    (hsmall : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, CurvatureBoundedWithin X r)
    (hesc : NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi) :
    UniformTerminalScalarUpperBoundShell.{u} kappa sigma Phi :=
  uniformTerminalScalarUpperBoundShell_of_boundedAtDistanceShell_and_boundedDistanceToBasepointShell
    (boundedAtDistanceShell_of_noSubsequenceCurvatureEscapeShell hsmall hesc) hdiam

theorem terminalScalarBoundedAbove_of_curvatureBoundedWithin_and_exhaustedWithinRadius
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {r : ℝ} (hbdd : CurvatureBoundedWithin X r) (hexh : ExhaustedWithinRadius X r) :
    TerminalScalarBoundedAbove X := by
  obtain ⟨R, hRr, hR⟩ := hexh
  obtain ⟨C, hC⟩ := hbdd
  exact ⟨C, fun i x => hC i x (lt_of_le_of_lt (hR i x) hRr)⟩

theorem boundedAtDistance_of_curvatureBoundedWithin_and_exhaustedWithinRadius
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : NormalizedSequence.{u} eps kappa sigma Phi)
    {r : ℝ} (hbdd : CurvatureBoundedWithin X r) (hexh : ExhaustedWithinRadius X r) :
    BoundedAtDistance X :=
  boundedAtDistance_of_terminalScalarBoundedAbove X
    (terminalScalarBoundedAbove_of_curvatureBoundedWithin_and_exhaustedWithinRadius X hbdd hexh)

theorem uniformTerminalScalarUpperBoundShell_of_smallScale_and_exhaustion
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          CurvatureBoundedWithin X r ∧ ExhaustedWithinRadius X r) :
    UniformTerminalScalarUpperBoundShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, r, hepsStar, _hr, hb⟩ := h
  refine ⟨epsStar, hepsStar, fun eps heps hle X => ?_⟩
  obtain ⟨hbdd, hexh⟩ := hb eps heps hle X
  obtain ⟨C, hC⟩ :=
    terminalScalarBoundedAbove_of_curvatureBoundedWithin_and_exhaustedWithinRadius X hbdd hexh
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
    fun i x => le_trans (hC i x) (le_max_left C 1)⟩

theorem boundedAtDistanceShell_of_smallScale_and_exhaustion
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ∃ epsStar r : ℝ, 0 < epsStar ∧ 0 < r ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          CurvatureBoundedWithin X r ∧ ExhaustedWithinRadius X r) :
    BoundedAtDistanceShell.{u} kappa sigma Phi :=
  boundedAtDistanceShell_of_uniformTerminalScalarUpperBoundShell
    (uniformTerminalScalarUpperBoundShell_of_smallScale_and_exhaustion h)

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.exists_forall_inv_le_of_tendsto_atTop (Q : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hQ : ∀ i : ℕ, 0 < Q i) (htend : Filter.Tendsto Q Filter.atTop Filter.atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, (Q i)⁻¹ ≤ C := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_ge_atTop c))
  have hprefix : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, i < n → (Q i)⁻¹ ≤ C := by
    intro n
    induction n with
    | zero => exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      obtain ⟨C, hC, hle⟩ := ih
      refine ⟨max C (Q n)⁻¹, lt_max_of_lt_right (inv_pos.mpr (hQ n)), fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact le_trans (hle i hlt) (le_max_left _ _)
      · exact le_max_right _ _
  obtain ⟨C, hC, hle⟩ := hprefix N
  refine ⟨max C c⁻¹, lt_max_of_lt_left hC, fun i => ?_⟩
  rcases lt_or_ge i N with hi | hi
  · exact le_trans (hle i hi) (le_max_left C c⁻¹)
  · exact le_trans (by simpa [one_div] using one_div_le_one_div_of_le hc (hN i hi))
      (le_max_right C c⁻¹)

theorem exists_terminalScalarLowerBound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (X : NormalizedSequence.{u} eps kappa sigma Phi) :
    ∃ c : ℝ, ∀ i : ℕ, ∀ x : (X.term i).M, c ≤ (X.term i).S.scalar 0 x := by
  obtain ⟨C, _hC, hle⟩ :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.exists_forall_inv_le_of_tendsto_atTop X.scale one_pos (fun i => X.scale_pos i)
      X.scale_tendsto
  refine ⟨-6 * Phi 0 * C, fun i x => ?_⟩
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hmem : (0 : ℝ) ∈ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i], le_rfl⟩
  have hlow := neg_six_mul_phi_zero_le_scalar (hPhi.rescale (X.scale_pos i))
    (X.pinching i) hdim hmem x
  have hval : DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi 0 = (X.scale i)⁻¹ * Phi 0 := by
    simp only [DifferentialGeometry.Analysis.rescalePinchingFunction, mul_zero]
  rw [hval] at hlow
  have hPhi0 : 0 < Phi 0 := hPhi.pos 0
  have hstep : (X.scale i)⁻¹ * Phi 0 ≤ C * Phi 0 :=
    mul_le_mul_of_nonneg_right (hle i) (le_of_lt hPhi0)
  nlinarith [hlow, hstep]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem terminalLimitScalarBoundFrontier_of_uniformTerminalScalarUpperBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : UniformTerminalScalarUpperBoundShell.{u} kappa sigma Phi) :
    TerminalLimitScalarBoundFrontier.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, hbound⟩ := h
  refine ⟨epsStar, hepsStar, fun eps heps hle X _ _ P hcanon _ _ _ _ _ _ _ => ?_⟩
  obtain ⟨C, _hC, hCbound⟩ := hbound eps heps hle X
  refine ⟨C, fun x => DifferentialGeometry.Geometry.Compactness.CheegerGromov.metricScalarAt_limit_le_of_eventually_le
    P.maps P.convergence.metrics
    hcanon C (fun x => Filter.Eventually.of_forall fun i => ?_) x⟩
  exact hCbound (P.subseq i) (P.maps.partialDiffeomorph i x)

theorem terminal_limit_global_bound_of_compactnessFrontier_and_uniformTerminalScalarUpperBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hcompact : TerminalLimitCompactnessFrontier.{u} kappa sigma Phi)
    (hscal : UniformTerminalScalarUpperBoundShell.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X → TerminalDerivativeBounds X → Nonempty (TerminalLimit X) :=
  terminal_limit_global_bound_of_frontiers hPhi hcompact
    (terminalLimitScalarBoundFrontier_of_uniformTerminalScalarUpperBoundShell hscal)

theorem
  uniformTerminalScalarUpperBoundShell_of_harnackCollapseBound_and_noSubsequenceCurvatureEscapeShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hsigma : 0 < sigma)
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hdiam : BoundedDistanceToBasepointShell.{u} kappa sigma Phi)
    (h : KappaSolutions.KLimHarnackCollapseBound.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa)
    (hescape : NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi) :
    UniformTerminalScalarUpperBoundShell.{u} kappa sigma Phi :=
  uniform_terminal_scalar_bound_of_bounded_distance_and_no_curvature_escape
    hdiam (exists_curvatureBoundedWithin_of_harnackCollapseBound hsigma hPhi h) hescape

theorem window_subset_carrier_of_le_modelDepth {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) {depthBound : ℝ}
    (hdepth : depthBound ≤ 2 * modelDepth eps) (i : ℕ) :
    Set.Icc (-depthBound) 0 ⊆ (X.interval i).carrier := by
  rw [X.carrier_eq i]
  intro s hs
  have hbuffer := X.depth_buffer i
  exact ⟨by linarith [hs.1], hs.2⟩

theorem terminalSlabBounds_of_uniformRmNormSqBound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} (L : TerminalLimit X) {depthBound : ℝ}
    (hdepth : depthBound ≤ 2 * modelDepth eps) (h : UniformRmNormSqBound.{u} X) :
    TerminalSlabBounds L depthBound := by
  obtain ⟨K, hK⟩ := h
  intro _K _hKc width _hwidth hwide
  refine ⟨K, ?_⟩
  filter_upwards with i
  intro t ht y _hy
  have hcarrier : t ∈ (X.interval (L.subseq i)).carrier :=
    window_subset_carrier_of_le_modelDepth X hdepth (L.subseq i)
      (Set.Icc_subset_Icc (by linarith : -depthBound ≤ -width) le_rfl ht)
  exact hK (L.subseq i) t hcarrier ((L.maps.partialDiffeomorph i) y)

def TerminalSlabAnalyticShell (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
      ∃ (depthBound : ℝ) (hdepth : depthBound ≤ 2 * modelDepth eps),
        0 < depthBound ∧ ∀ hb : TerminalSlabBounds L depthBound,
          TerminalSlabAnalyticInputs (L.toStatic hdepth hb)

theorem terminalSlabAnalyticShell_of_slabInputShell {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : TerminalSlabInputShell.{u} kappa sigma Phi) :
    TerminalSlabAnalyticShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hepsStar, hI⟩ := h
  refine ⟨epsStar, hepsStar, fun eps heps hle X L => ?_⟩
  obtain ⟨depthBound, hdepth, hb, hdpos, han⟩ := hI eps heps hle X L
  exact ⟨depthBound, hdepth, hdpos, fun hb' => by
    rw [Subsingleton.elim hb' hb]
    exact han⟩

theorem terminalSlabInputShell_iff_terminalSlabAnalyticShell_of_uniformRmNormSqBoundShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hrm : UniformRmNormSqBoundShell.{u} kappa sigma Phi) :
    TerminalSlabInputShell.{u} kappa sigma Phi ↔ TerminalSlabAnalyticShell.{u} kappa sigma Phi := by
  refine ⟨terminalSlabAnalyticShell_of_slabInputShell, fun h => ?_⟩
  obtain ⟨e₁, he₁, hrm₁⟩ := hrm
  obtain ⟨e₂, he₂, hana⟩ := h
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps heps hle X L => ?_⟩
  obtain ⟨depthBound, hdepth, hdpos, hall⟩ :=
    hana eps heps (le_trans hle (min_le_right e₁ e₂)) X L
  refine ⟨depthBound, hdepth,
    terminalSlabBounds_of_uniformRmNormSqBound L hdepth
      (hrm₁ eps heps (le_trans hle (min_le_left e₁ e₂)) X), hdpos, ?_⟩
  exact hall _

theorem first_backward_slab_of_uniformRmNormSqBoundShell_and_terminalSlabAnalyticShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hrm : UniformRmNormSqBoundShell.{u} kappa sigma Phi)
    (h : TerminalSlabAnalyticShell.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
        ∃ delta : ℝ, ∃ hd : 0 < delta,
          Nonempty (BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) := by
  obtain ⟨e₁, he₁, hrm₁⟩ := hrm
  obtain ⟨e₂, he₂, hana⟩ := h
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps heps hle X L => ?_⟩
  obtain ⟨depthBound, hdepth, _hdpos, hall⟩ :=
    hana eps heps (le_trans hle (min_le_right e₁ e₂)) X L
  have hb : TerminalSlabBounds L depthBound :=
    terminalSlabBounds_of_uniformRmNormSqBound L hdepth
      (hrm₁ eps heps (le_trans hle (min_le_left e₁ e₂)) X)
  exact first_backward_slab_of_terminal L hdepth hb (hall hb)

theorem not_forall_window_subset_all_carriers {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) :
    ¬ ∀ depthBound : ℝ, 0 < depthBound →
      ∀ i : ℕ, Set.Icc (-depthBound) 0 ⊆ (X.interval i).carrier := by
  intro h
  have hmem : -(4 * X.depth 0 + 1) ∈ (X.interval 0).carrier :=
    h (4 * X.depth 0 + 1) (by linarith [X.depth_pos 0]) 0
      ⟨by linarith, by linarith [X.depth_pos 0]⟩
  rw [X.carrier_eq 0] at hmem
  linarith [hmem.1, X.depth_pos 0]

theorem terminalSlabAnalyticShell_of_uniformRmNormSqBoundShell_and_terminalSlabJetInputs
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hrm : UniformRmNormSqBoundShell.{u} kappa sigma Phi)
    (h : TerminalSlabJetInputs.{u} kappa sigma Phi) :
    TerminalSlabAnalyticShell.{u} kappa sigma Phi := by
  obtain ⟨e₁, he₁, hrm₁⟩ := hrm
  obtain ⟨e₂, he₂, hjet⟩ := h
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps heps hle X L => ?_⟩
  obtain ⟨depthBound, delta, hdepth, hb, hd, hdpos, hdle, hexists, hjets, hgeom, hcurv⟩ :=
    hjet eps heps (le_trans hle (min_le_right e₁ e₂)) X L
  refine ⟨depthBound, hdepth, hdpos, fun hb' => ?_⟩
  rw [Subsingleton.elim hb' hb]
  exact ⟨delta, hd, hdle, hexists, slabLimit_isSolutionOn_of_spatialJets _ hdle hjets,
    hgeom, hcurv⟩

theorem exists_terminalLimit_and_backwardExtension_of_frontiers
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hcompact : TerminalLimitCompactnessFrontier.{u} kappa sigma Phi)
    (hscal : UniformTerminalScalarUpperBoundShell.{u} kappa sigma Phi)
    (hrm : UniformRmNormSqBoundShell.{u} kappa sigma Phi)
    (hslab : TerminalSlabAnalyticShell.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X → TerminalDerivativeBounds X →
          ∃ L : TerminalLimit X, ∃ delta : ℝ, ∃ _hd : 0 < delta,
            Nonempty (BackwardExtension L
              (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) := by
  obtain ⟨e₁, he₁, h₁⟩ :=
    terminal_limit_global_bound_of_compactnessFrontier_and_uniformTerminalScalarUpperBoundShell
      hPhi hcompact hscal
  obtain ⟨e₂, he₂, h₂⟩ :=
    first_backward_slab_of_uniformRmNormSqBoundShell_and_terminalSlabAnalyticShell hrm hslab
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps heps hle X hb hderiv => ?_⟩
  obtain ⟨L⟩ := h₁ eps heps (le_trans hle (min_le_left e₁ e₂)) X hb hderiv
  obtain ⟨delta, hdpos, hB⟩ := h₂ eps heps (le_trans hle (min_le_right e₁ e₂)) X L
  exact ⟨L, delta, hdpos, hB⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
