module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem historyCanonicalSupply_mono {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε C1 C2 C1' C2' : ℝ}
    (h : HistoryCanonicalSupply F ρ ε C1 C2) (h1 : C1 ≤ C1') (h2 : C2 ≤ C2') :
    HistoryCanonicalSupply F ρ ε C1' C2' := by
  intro n t x hx
  obtain ⟨W, hW⟩ := h n t x hx
  exact ⟨W.enlargeConstants h1 h2, hW.enlarge_constants h1 h2⟩

theorem largerBallCanonicalLateSupply_mono {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 C1' C2' : ℝ}
    (h : LargerBallCanonicalLateSupply F ε C1 C2) (h1 : C1 ≤ C1') (h2 : C2 ≤ C2') :
    LargerBallCanonicalLateSupply F ε C1' C2' := by
  intro A hA
  obtain ⟨K₁, T, hK₁, hT, hS⟩ := h A hA
  refine ⟨K₁, T, hK₁, hT, fun s hs p r hr hpc hvol y hy hK => ?_⟩
  obtain ⟨W, hW⟩ := hS s hs p r hr hpc hvol y hy hK
  exact ⟨W.enlargeConstants h1 h2, hW.enlarge_constants h1 h2⟩

theorem strongCanonicalSupply_mono {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε C1 C2 C1' C2' : ℝ}
    (h : strongCanonicalSupply F ρ ε C1 C2) (h1 : C1 ≤ C1') (h2 : C2 ≤ C2') :
    strongCanonicalSupply F ρ ε C1' C2' := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun s hs x hR => ?_⟩
  obtain ⟨W, hW, hn⟩ := hT s hs x hR
  refine ⟨W.enlargeConstants h1 h2, hW.enlarge_constants h1 h2, fun nk hnk => ?_⟩
  change W.alternative.monoConstant (zero_lt_one.trans_le W.one_le_comparison_constant) h2
    W.Q_pos.le = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk at hnk
  cases halt : W.alternative with
  | neck data => exact hn data halt
  | cap data deep =>
    rw [halt] at hnk
    cases hnk
  | positive whole data sec =>
    rw [halt] at hnk
    cases hnk
  | round whole data =>
    rw [halt] at hnk
    cases hnk

theorem sharedCanonicalSupplies_max {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε C1 C2 C1s C2s : ℝ}
    (h4 : CanonicalConstantsSupply ε C1 C2) (h5 : HistoryCanonicalSupply F ρ ε C1 C2)
    (h15 : LargerBallCanonicalLateSupply F ε C1 C2)
    (h16 : strongCanonicalSupply F ρ ε C1s C2s) :
    CanonicalConstantsSupply ε (max C1 C1s) (max C2 C2s) ∧
      HistoryCanonicalSupply F ρ ε (max C1 C1s) (max C2 C2s) ∧
      LargerBallCanonicalLateSupply F ε (max C1 C1s) (max C2 C2s) ∧
      strongCanonicalSupply F ρ ε (max C1 C1s) (max C2 C2s) :=
  ⟨canonicalConstantsSupply_mono h4 (le_max_left _ _) (le_max_left _ _),
    historyCanonicalSupply_mono h5 (le_max_left _ _) (le_max_left _ _),
    largerBallCanonicalLateSupply_mono h15 (le_max_left _ _) (le_max_left _ _),
    strongCanonicalSupply_mono h16 (le_max_right _ _) (le_max_right _ _)⟩

end DifferentialGeometry.RicciFlow.LongTime

end
