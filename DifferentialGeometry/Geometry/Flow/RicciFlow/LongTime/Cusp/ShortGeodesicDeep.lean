module

public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.ShortGeodesicDeepCusp
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ShortGeodesicDeepExterior
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ShortGeodesicDeepMain

public section

open DifferentialGeometry.Geometry.Hyperbolic

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.LongTime in
theorem exists_short_meridian_deepExterior {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {cores : PersistentHyperbolicCores F K}
    (E : PersistentCuspExterior cores)
    (hclosed : ∀ i (q : Fin (E.truncation i).count), IsClosed (range ((E.truncation i).cuspMap q)))
    (i : Fin cores.count) (q : Fin (E.truncation i).count) :
    ∃ (b : ℝ) (hb : 2 ≤ b) (loop : freeLoop Torus),
      E.start ≤ (deepExterior E hclosed hb).start ∧
      _root_.Topology.IsEmbedding loop ∧
      ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (loopLift loop) ∧
      DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesic
        (((deepExterior E hclosed hb).truncation i).cusp q).torusMetric (loopLift loop) ∧
      (∃ e : FundamentalGroup Torus (loop 0) ≃* Multiplicative ℤ × Multiplicative ℤ,
        e (loopDegreeClass loop 1) = (Multiplicative.ofAdd 1, 1)) ∧
      ∃ L : ℝ, 0 < L ∧ L < 1 ∧ ∀ s : ℝ,
        let v := mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift loop) s 1;
        (((deepExterior E hclosed hb).truncation i).cusp q).torusMetric.inner
          (loopLift loop s) v v ≤ L ^ 2 := by
  obtain ⟨loop, hemb, hsm, hprim, b₀, hb₀⟩ := exists_meridian_deepCusp ((E.truncation i).cusp q)
  have hb : 2 ≤ max 2 b₀ := le_max_left _ _
  obtain ⟨hgeo, hshort⟩ := hb₀ (max 2 b₀) (le_max_right _ _)
  exact ⟨max 2 b₀, hb, loop, deepExterior_start E hclosed hb, hemb, hsm, hgeo, hprim, hshort⟩

open DifferentialGeometry.RicciFlow.LongTime in
theorem exists_short_meridian_deepExteriorOf {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {cores : PersistentHyperbolicCores F K}
    (E : PersistentCuspExterior cores) (i : Fin cores.count) (q : Fin (E.truncation i).count) :
    ∃ (b : ℝ) (hb : 2 ≤ b) (loop : freeLoop Torus),
      E.start ≤ (deepExteriorOf E hb).start ∧
      _root_.Topology.IsEmbedding loop ∧
      ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (loopLift loop) ∧
      DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesic
        (((deepExteriorOf E hb).truncation i).cusp q).torusMetric (loopLift loop) ∧
      (∃ e : FundamentalGroup Torus (loop 0) ≃* Multiplicative ℤ × Multiplicative ℤ,
        e (loopDegreeClass loop 1) = (Multiplicative.ofAdd 1, 1)) ∧
      ∃ L : ℝ, 0 < L ∧ L < 1 ∧ ∀ s : ℝ,
        let v := mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift loop) s 1;
        (((deepExteriorOf E hb).truncation i).cusp q).torusMetric.inner
          (loopLift loop s) v v ≤ L ^ 2 :=
  exists_short_meridian_deepExterior E
    (fun i q => Truncation.isClosed_range_cuspMap (E.truncation i) q) i q

end DifferentialGeometry.RicciFlow.LongTime
