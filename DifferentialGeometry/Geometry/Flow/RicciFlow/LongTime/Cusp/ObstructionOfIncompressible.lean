module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfEnhanced
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutDerivativeBoundsOfEnhanced
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.LoopCollarStage
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.LoopTheoremMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PortAdapterPersistent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SeamDecompositionPresentation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PrescribedCuspMeridianTopOfCompressibleSeam
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ShortMeridianMain
public import DifferentialGeometry.Topology.FundamentalGroup.AreaObstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateDecomposition

@[expose] public section


section

open DifferentialGeometry.Geometry.Hyperbolic

set_option autoImplicit false

noncomputable section
open Set Topology
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Topology
universe u

theorem exists_essential_embedded_null_of_not_injective
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {K : ℕ} {cores : PersistentHyperbolicCores F K}
    (E : PersistentCuspExterior cores) (i : Fin cores.count)
    (q : Fin (E.truncation i).count) (t : ℝ) (ht : E.start ≤ t)
    (φ : C(Torus, ↥(E.region t)))
    (hφ : ∀ z, (φ z : (postStage F.observation t).Carrier) =
      cores.map i t (E.after_cores.trans ht) ((E.truncation i).cuspMap q (z, halfZero)))
    (y : Torus) (hn : ¬ Function.Injective (FundamentalGroup.map φ y)) :
    ∃ γ : freeLoop Torus, Topology.IsEmbedding γ ∧ ¬ γ.Nullhomotopic ∧
      loopDegreeClass γ 1 ∈ (FundamentalGroup.map φ (γ 0)).ker := by
  have : Nonempty (TorusIdx E.truncation) := ⟨⟨i, q⟩⟩
  obtain ⟨σ, hσ, hzero, hside, hWc, hfront⟩ := exists_bicollar_of_exterior E t ht
  exact exists_essential_embedded_null_of_bicollared_boundary
    (M := (postStage F.observation t).Carrier) (postStage F.observation t).orientation σ hσ
    (E.region t) hWc hside hfront
    ⟨i, q⟩ φ (fun z => by rw [hφ, hzero]) y hn

theorem hloop
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {K : ℕ} {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices)
    (j : ℕ) (hj : L.first ≤ j) :
    ∀ (E : PersistentCuspExterior L.cores), E = persistentExterior L j hj →
      ∀ (i : Fin L.cores.count) (q : Fin (E.truncation i).count) (y : Torus)
        (φ : C(Torus, ↥(E.region E.start))),
        (∀ z, (φ z : (postStage F.observation E.start).Carrier) =
          portLoopMap E i q E.start le_rfl z) →
        ¬ Function.Injective (FundamentalGroup.map φ y) →
        ∃ γ : freeLoop Torus, Topology.IsEmbedding γ ∧ ¬ γ.Nullhomotopic ∧
          loopDegreeClass γ 1 ∈ (FundamentalGroup.map φ (γ 0)).ker := by
  intro E _ i q y φ hφ hn
  exact exists_essential_embedded_null_of_not_injective E i q E.start le_rfl φ
    (fun z => by rw [hφ, portLoopMap_apply]) y hn

end DifferentialGeometry.RicciFlow.LongTime

end

end

section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem exists_primitive_meridian_top
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (K : ℕ)
    {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices)
    (j : ℕ) (hj : L.first ≤ j) (C : ConnectedComponents (slices j).stage.Carrier)
    (s : Fin (L.decomposition j C).boundary.count) (x : Torus)
    (hcomp : ¬ Function.Injective (FundamentalGroup.map
      ((L.decomposition j C).reconstructionAtlas.torusInPrime (L.decomposition j C).reconstruction s) x)) :
    Nonempty (PrescribedCuspMeridianTop L.cores) :=
  exists_prescribedCuspMeridianTop_of_loop_and_short_geodesic K L j hj C s x hcomp
    (hloop L j hj) (hshort L j hj) hpersist

end DifferentialGeometry.RicciFlow.LongTime

end

end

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
    (K : ℕ)
    {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices)
    (j : ℕ) (hj : L.first ≤ j) (C : ConnectedComponents (slices j).stage.Carrier)
    (hmorrey : PrescribedCuspMeridianTop L.cores →
      ∃ (T c : ℝ) (A : ℝ → ℝ), 0 ≤ T ∧ 0 < c ∧
        ContinuousOn A (Ici T) ∧ (∀ t ∈ Ici T, 0 ≤ A t) ∧
        (∀ t ∈ Ici T, hasLocalSmoothUpperBarrier A (Ici T) t
          (3 * A t / (4 * (t + c)) - Real.pi))) :
    hasAttainedExteriorAreaObstructionAfter F (L.decomposition j C) :=
  hasAttainedExteriorAreaObstructionAfter_of_morrey_chain L j C fun s x hcomp => by
    obtain ⟨M₀⟩ := exists_primitive_meridian_top K L j hj C s x hcomp
    exact hmorrey M₀

theorem hasLateSequenceTests_of_thick_thin_and_morrey_chain
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (δ : ℝ → ℝ)
    (henh : LongTime.hasEnhancedAdmissibilityFull F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hmorrey : ∀ {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices),
      PrescribedCuspMeridianTop L.cores →
      ∃ (T c : ℝ) (A : ℝ → ℝ), 0 ≤ T ∧ 0 < c ∧
        ContinuousOn A (Ici T) ∧ (∀ t ∈ Ici T, 0 ≤ A t) ∧
        (∀ t ∈ Ici T, hasLocalSmoothUpperBarrier A (Ici T) t
          (3 * A t / (4 * (t + c)) - Real.pi))) :
    hasLateSequenceTests F K := by
  intro slices htimes _
  obtain ⟨L⟩ := LongTime.exists_late_cut_family_of_enhanced F K δ henh hdec slices htimes
  obtain ⟨A, hA, htests⟩ := L.exists_late_tests_of_derivative_bounds
    (LongTime.late_derivative_tests_of_flow_of_enhanced F K δ henh hdec slices htimes
      L)
  refine ⟨A, hA, ?_⟩
  intro w hw hc
  obtain ⟨N, hn⟩ := htests w hw hc
  refine ⟨max N L.first, ?_⟩
  intro j hj C
  exact ⟨L.decomposition j C, hn j ((le_max_left _ _).trans hj) C,
    hasAttainedExteriorAreaObstructionAfter_of_morrey_chain_top K L j
      ((le_max_right _ _).trans hj) C (hmorrey L)⟩

end DifferentialGeometry.RicciFlow.LongTime
