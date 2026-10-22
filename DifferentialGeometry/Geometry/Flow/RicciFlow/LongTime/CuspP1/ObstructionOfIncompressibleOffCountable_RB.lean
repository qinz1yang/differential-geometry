import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.ObstructionOfIncompressible_RB
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MorreyAreaBarrierIF
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MorreyAreaFlowAT
import DifferentialGeometry.Analysis.ODE.AreaUpperBarrierOffCountableDV
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.WR.A09OfEnhancedC11M
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.WR.A13OfEnhancedC11M

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.RicciFlow.LongTime Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem injective_of_morrey_obstruction_offCountable_RB {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (φ : C(X, Y)) (x : X)
    (harea : ¬ Function.Injective (FundamentalGroup.map φ x) →
      ∃ (T c : ℝ) (A : ℝ → ℝ) (E : Set ℝ), E.Countable ∧ 0 ≤ T ∧ 0 < c ∧
        (∀ t ∈ Ici T, 0 ≤ A t) ∧
        (∀ t ∈ Ici T, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ s ∈ Ici T, t - δ < s → s < t → A t ≤ Real.exp ε * A s) ∧
        (∀ t ∈ Ici T ∩ E, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ s, t < s → s < t + δ → A s ≤ Real.exp ε * A t) ∧
        (∀ t ∈ Ici T \ E, ∃ (U : Set ℝ) (B : ℝ → ℝ) (d : ℝ), IsOpen U ∧ t ∈ U ∧
          HasDerivAt B d t ∧ B t = A t ∧ (∀ s ∈ U ∩ Ici T, A s ≤ B s) ∧
          d < 3 * A t / (4 * (t + c)) - Real.pi)) :
    Function.Injective (FundamentalGroup.map φ x) := by
  by_contra h
  obtain ⟨T, c, A, E, hE, hT, hc, hn, hleft, hright, hbar⟩ := harea h
  exact not_nonnegative_of_C1_majorants_off_countable_pi_shift_DV A T c E hE (by linarith) hn
    hleft hright hbar

theorem hasAttainedExteriorAreaObstructionAfter_of_morrey_chain_offCountable_RB
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
    {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices) (j : ℕ)
    (C : ConnectedComponents (slices j).stage.Carrier)
    (hmorrey : ∀ (s : Fin (L.decomposition j C).boundary.count) (x : DifferentialGeometry.Topology.Torus),
      ¬ Function.Injective (FundamentalGroup.map
        ((L.decomposition j C).reconstructionAtlas.torusInPrime
          (L.decomposition j C).reconstruction s) x) →
      ∃ (T c : ℝ) (A : ℝ → ℝ) (E : Set ℝ), E.Countable ∧ 0 ≤ T ∧ 0 < c ∧
        (∀ t ∈ Ici T, 0 ≤ A t) ∧
        (∀ t ∈ Ici T, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ s ∈ Ici T, t - δ < s → s < t → A t ≤ Real.exp ε * A s) ∧
        (∀ t ∈ Ici T ∩ E, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ s, t < s → s < t + δ → A s ≤ Real.exp ε * A t) ∧
        (∀ t ∈ Ici T \ E, ∃ (U : Set ℝ) (B : ℝ → ℝ) (d : ℝ), IsOpen U ∧ t ∈ U ∧
          HasDerivAt B d t ∧ B t = A t ∧ (∀ s ∈ U ∩ Ici T, A s ≤ B s) ∧
          d < 3 * A t / (4 * (t + c)) - Real.pi)) :
    hasAttainedExteriorAreaObstructionAfter F (L.decomposition j C) :=
  hasAttainedExteriorAreaObstructionAfter_of_injective_RB F (L.decomposition j C)
    fun s x => injective_of_morrey_obstruction_offCountable_RB _ x (hmorrey s x)

theorem hasAttainedExteriorAreaObstructionAfter_of_morrey_chain_top_offCountable_RB
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ) (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices)
    (j : ℕ) (hj : L.first ≤ j) (C : ConnectedComponents (slices j).stage.Carrier)
    (hmorrey : ∀ M₀ : PrescribedCuspMeridianTop_CPQ L.cores,
      ∃ (T c : ℝ) (hT : M₀.exterior.start ≤ T) (E : Set ℝ),
        let A : ℝ → ℝ := morreyAreaS F.observation M₀.exterior.region T
          (fun t ht => M₀.transported t (hT.trans ht))
        0 < c ∧ E.Countable ∧
        (∀ (t₀ : ℝ) (ht₀ : T ≤ t₀), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ (s : ℝ) (hs : T ≤ s), t₀ - δ < s → s < t₀ →
            ∃ (v : C(closedDisk, (postStage F.observation s).Carrier))
              (Kc : Set (postStage F.observation s).Carrier)
              (φ : (postStage F.observation s).Carrier → (postStage F.observation t₀).Carrier),
              DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧
              DiskWeakJordanTrace (M₀.transported s (hT.trans hs)) v ∧
              range v ⊆ M₀.exterior.region s ∧
              riemannianDiskArea (postMetric F.observation s) v ≤ A s ∧ range v ⊆ Kc ∧
              IsOpen Kc ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ Kc ∧
              MapsTo φ (Kc ∩ M₀.exterior.region s) (M₀.exterior.region t₀) ∧
              (∀ θ, φ (M₀.transported s (hT.trans hs) θ) = M₀.transported t₀ (hT.trans ht₀) θ) ∧
              ∀ p ∈ Kc, ∀ w : TangentSpace (𝓡 3) p,
                (postMetric F.observation t₀).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w)
                    (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
                  Real.exp ε * (postMetric F.observation s).inner p w w) ∧
        (∀ t₀ ∈ E, ∀ (ht₀ : T ≤ t₀), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ (s : ℝ) (hs : T ≤ s), t₀ < s → s < t₀ + δ →
            ∃ (v : C(closedDisk, (postStage F.observation t₀).Carrier))
              (Kc : Set (postStage F.observation t₀).Carrier)
              (φ : (postStage F.observation t₀).Carrier → (postStage F.observation s).Carrier),
              DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧
              DiskWeakJordanTrace (M₀.transported t₀ (hT.trans ht₀)) v ∧
              range v ⊆ M₀.exterior.region t₀ ∧
              riemannianDiskArea (postMetric F.observation t₀) v ≤ A t₀ ∧ range v ⊆ Kc ∧
              IsOpen Kc ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ Kc ∧
              MapsTo φ (Kc ∩ M₀.exterior.region t₀) (M₀.exterior.region s) ∧
              (∀ θ, φ (M₀.transported t₀ (hT.trans ht₀) θ) = M₀.transported s (hT.trans hs) θ) ∧
              ∀ p ∈ Kc, ∀ w : TangentSpace (𝓡 3) p,
                (postMetric F.observation s).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w)
                    (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
                  Real.exp ε * (postMetric F.observation t₀).inner p w w) ∧
        (∀ t ∈ Ici T \ E, ∃ (V : Set ℝ) (B : ℝ → ℝ) (d : ℝ), IsOpen V ∧ t ∈ V ∧
          HasDerivAt B d t ∧ B t = A t ∧ (∀ s ∈ V ∩ Ici T, A s ≤ B s) ∧
          d < 3 * A t / (4 * (t + c)) - Real.pi)) :
    hasAttainedExteriorAreaObstructionAfter F (L.decomposition j C) :=
  hasAttainedExteriorAreaObstructionAfter_of_injective_RB F (L.decomposition j C) fun s x => by
    by_contra hcomp
    obtain ⟨M₀⟩ := exists_primitive_meridian_top_CPA3 K hK δ hadm hdec L j hj C s x hcomp
    obtain ⟨T, c, hT, E, hc, hE, hL', hR, hbar⟩ := hmorrey M₀
    have hT0 : 0 ≤ T := (L.cores.start_pos.le.trans M₀.exterior.after_cores).trans hT
    exact false_of_morreyAreaS_transport_IF F.observation M₀.exterior.region T
      (fun t ht => M₀.transported t (hT.trans ht)) c (by linarith) E hE hL' hR hbar

theorem hasLateSequenceTests_of_thick_thin_and_morrey_chain_offCountable_RB
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (henh : LongTime.hasEnhancedAdmissibilityFull_C11F F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hmorrey : ∀ {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices),
      ∀ M₀ : PrescribedCuspMeridianTop_CPQ L.cores,
      ∃ (T c : ℝ) (hT : M₀.exterior.start ≤ T) (E : Set ℝ),
        let A : ℝ → ℝ := morreyAreaS F.observation M₀.exterior.region T
          (fun t ht => M₀.transported t (hT.trans ht))
        0 < c ∧ E.Countable ∧
        (∀ (t₀ : ℝ) (ht₀ : T ≤ t₀), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ (s : ℝ) (hs : T ≤ s), t₀ - δ < s → s < t₀ →
            ∃ (v : C(closedDisk, (postStage F.observation s).Carrier))
              (Kc : Set (postStage F.observation s).Carrier)
              (φ : (postStage F.observation s).Carrier → (postStage F.observation t₀).Carrier),
              DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧
              DiskWeakJordanTrace (M₀.transported s (hT.trans hs)) v ∧
              range v ⊆ M₀.exterior.region s ∧
              riemannianDiskArea (postMetric F.observation s) v ≤ A s ∧ range v ⊆ Kc ∧
              IsOpen Kc ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ Kc ∧
              MapsTo φ (Kc ∩ M₀.exterior.region s) (M₀.exterior.region t₀) ∧
              (∀ θ, φ (M₀.transported s (hT.trans hs) θ) = M₀.transported t₀ (hT.trans ht₀) θ) ∧
              ∀ p ∈ Kc, ∀ w : TangentSpace (𝓡 3) p,
                (postMetric F.observation t₀).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w)
                    (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
                  Real.exp ε * (postMetric F.observation s).inner p w w) ∧
        (∀ t₀ ∈ E, ∀ (ht₀ : T ≤ t₀), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ (s : ℝ) (hs : T ≤ s), t₀ < s → s < t₀ + δ →
            ∃ (v : C(closedDisk, (postStage F.observation t₀).Carrier))
              (Kc : Set (postStage F.observation t₀).Carrier)
              (φ : (postStage F.observation t₀).Carrier → (postStage F.observation s).Carrier),
              DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧
              DiskWeakJordanTrace (M₀.transported t₀ (hT.trans ht₀)) v ∧
              range v ⊆ M₀.exterior.region t₀ ∧
              riemannianDiskArea (postMetric F.observation t₀) v ≤ A t₀ ∧ range v ⊆ Kc ∧
              IsOpen Kc ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ Kc ∧
              MapsTo φ (Kc ∩ M₀.exterior.region t₀) (M₀.exterior.region s) ∧
              (∀ θ, φ (M₀.transported t₀ (hT.trans ht₀) θ) = M₀.transported s (hT.trans hs) θ) ∧
              ∀ p ∈ Kc, ∀ w : TangentSpace (𝓡 3) p,
                (postMetric F.observation s).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w)
                    (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
                  Real.exp ε * (postMetric F.observation t₀).inner p w w) ∧
        (∀ t ∈ Ici T \ E, ∃ (V : Set ℝ) (B : ℝ → ℝ) (d : ℝ), IsOpen V ∧ t ∈ V ∧
          HasDerivAt B d t ∧ B t = A t ∧ (∀ s ∈ V ∩ Ici T, A s ≤ B s) ∧
          d < 3 * A t / (4 * (t + c)) - Real.pi)) :
    hasLateSequenceTests F K := by
  have hadm : hasAnalyticAdmissibility F δ := LongTime.hasAnalyticAdmissibility_of_full_C11F henh
  intro slices htimes hnonempty
  obtain ⟨L⟩ := LongTime.exists_late_cut_family_of_enhanced_C11M F K hK δ henh hdec slices htimes
    hnonempty
  obtain ⟨A, hA, htests⟩ := L.exists_late_tests_of_derivative_bounds
    (LongTime.late_derivative_tests_of_flow_of_enhanced_C11M F K hK δ henh hdec slices htimes
      hnonempty L)
  refine ⟨A, hA, ?_⟩
  intro w hw hc
  obtain ⟨N, hn⟩ := htests w hw hc
  refine ⟨max N L.first, ?_⟩
  intro j hj C
  exact ⟨L.decomposition j C, hn j ((le_max_left _ _).trans hj) C,
    hasAttainedExteriorAreaObstructionAfter_of_morrey_chain_top_offCountable_RB K hK δ hadm hdec L j
      ((le_max_right _ _).trans hj) C (hmorrey L)⟩

end DifferentialGeometry.RicciFlow.LongTime
