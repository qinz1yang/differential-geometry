module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfEnhanced
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutDerivativeBoundsOfEnhanced
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PrescribedCuspMeridianTopExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateDecomposition

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Analysis
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.RicciFlow.LongTime Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hasAttainedExteriorAreaObstructionAfter_of_injective
    {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)
    (hinj : ∀ i : Fin D.boundary.count, ∀ x : DifferentialGeometry.Topology.Torus,
      Function.Injective
        (FundamentalGroup.map (D.reconstructionAtlas.torusInPrime D.reconstruction i) x)) :
    hasAttainedExteriorAreaObstructionAfter F D :=
  fun i x hn => absurd (hinj i x) hn

theorem injective_of_morrey_obstruction {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) (x : X)
    (harea : ¬ Function.Injective (FundamentalGroup.map φ x) →
      ∃ (T c : ℝ) (A : ℝ → ℝ), 0 ≤ T ∧ 0 < c ∧
        ContinuousOn A (Ici T) ∧ (∀ t ∈ Ici T, 0 ≤ A t) ∧
        (∀ t ∈ Ici T, hasLocalSmoothUpperBarrier A (Ici T) t
          (3 * A t / (4 * (t + c)) - Real.pi))) :
    Function.Injective (FundamentalGroup.map φ x) := by
  by_contra h
  obtain ⟨T, c, A, hT, hc, hcont, hn, hb⟩ := harea h
  exact not_nonnegative_area_upper_barriers_pi_shift A T c (by linarith) hcont hn hb

theorem hasAttainedExteriorAreaObstructionAfter_of_morrey_chain
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
    {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices) (j : ℕ)
    (C : ConnectedComponents (slices j).stage.Carrier)
    (hmorrey : ∀ (s : Fin (L.decomposition j C).boundary.count) (x : DifferentialGeometry.Topology.Torus),
      ¬ Function.Injective (FundamentalGroup.map
        ((L.decomposition j C).reconstructionAtlas.torusInPrime
          (L.decomposition j C).reconstruction s) x) →
      ∃ (T c : ℝ) (A : ℝ → ℝ), 0 ≤ T ∧ 0 < c ∧
        ContinuousOn A (Ici T) ∧ (∀ t ∈ Ici T, 0 ≤ A t) ∧
        (∀ t ∈ Ici T, hasLocalSmoothUpperBarrier A (Ici T) t
          (3 * A t / (4 * (t + c)) - Real.pi))) :
    hasAttainedExteriorAreaObstructionAfter F (L.decomposition j C) :=
  hasAttainedExteriorAreaObstructionAfter_of_injective F (L.decomposition j C)
    fun s x => injective_of_morrey_obstruction _ x (hmorrey s x)

theorem hasAttainedExteriorAreaObstructionAfter_of_morrey_chain_top
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ) (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices)
    (j : ℕ) (hj : L.first ≤ j) (C : ConnectedComponents (slices j).stage.Carrier)
    (hmorrey : PrescribedCuspMeridianTop L.cores →
      ∃ (T c : ℝ) (A : ℝ → ℝ), 0 ≤ T ∧ 0 < c ∧
        ContinuousOn A (Ici T) ∧ (∀ t ∈ Ici T, 0 ≤ A t) ∧
        (∀ t ∈ Ici T, hasLocalSmoothUpperBarrier A (Ici T) t
          (3 * A t / (4 * (t + c)) - Real.pi))) :
    hasAttainedExteriorAreaObstructionAfter F (L.decomposition j C) :=
  hasAttainedExteriorAreaObstructionAfter_of_morrey_chain L j C fun s x hcomp => by
    obtain ⟨M₀⟩ := exists_primitive_meridian_top K hK δ hadm hdec L j hj C s x hcomp
    exact hmorrey M₀

theorem hasLateSequenceTests_of_thick_thin_and_morrey_chain
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (henh : LongTime.hasEnhancedAdmissibilityFull F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hmorrey : ∀ {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices),
      PrescribedCuspMeridianTop L.cores →
      ∃ (T c : ℝ) (A : ℝ → ℝ), 0 ≤ T ∧ 0 < c ∧
        ContinuousOn A (Ici T) ∧ (∀ t ∈ Ici T, 0 ≤ A t) ∧
        (∀ t ∈ Ici T, hasLocalSmoothUpperBarrier A (Ici T) t
          (3 * A t / (4 * (t + c)) - Real.pi))) :
    hasLateSequenceTests F K := by
  have hadm : hasAnalyticAdmissibility F δ := LongTime.hasAnalyticAdmissibility_of_full henh
  intro slices htimes hnonempty
  obtain ⟨L⟩ := LongTime.exists_late_cut_family_of_enhanced F K hK δ henh hdec slices htimes
    hnonempty
  obtain ⟨A, hA, htests⟩ := L.exists_late_tests_of_derivative_bounds
    (LongTime.late_derivative_tests_of_flow_of_enhanced F K hK δ henh hdec slices htimes
      hnonempty L)
  refine ⟨A, hA, ?_⟩
  intro w hw hc
  obtain ⟨N, hn⟩ := htests w hw hc
  refine ⟨max N L.first, ?_⟩
  intro j hj C
  exact ⟨L.decomposition j C, hn j ((le_max_left _ _).trans hj) C,
    hasAttainedExteriorAreaObstructionAfter_of_morrey_chain_top K hK δ hadm hdec L j
      ((le_max_right _ _).trans hj) C (hmorrey L)⟩

end DifferentialGeometry.RicciFlow.LongTime
