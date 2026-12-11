module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalCutoffSupply
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalCanonicalCutoffSupply.Defs

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta)

theorem dbb_min {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s} {C : ℝ≥0}
    {q t₀ : ℝ} (t₁ : ℝ) (h : G.DerivativeBoundBefore C q t₀) :
    G.DerivativeBoundBefore C q (min t₀ t₁) :=
  G.derivativeBoundBefore_mono (min_le_left t₀ t₁) h

theorem hgapJ_loc_of_no
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (ε C1 C2 : ℝ) (Ctime : ℝ≥0)
    (Ctime₀ : ℝ≥0) (T₀ Qt : ℕ → ℝ) (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ)
    (h : canonicalCutoffGapOnEventSlabs F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀) :
    LocalCanonicalCutoffSupply.canonicalCutoffGapOnTruncatedEventSlabs F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ := by
  intro A _h0 ind Ho Tno pTo r hr _h1 _h2 _h3 _h4 c hc K Kh Tn pT aSeed haT _h5 _h6 _h7 _h8
    seedTrace σ y R hsT has L _h9 hRpos _h10 _h11 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19 _h20 _h21
    _h22 _h23 _h24
  obtain ⟨p, pF, Qs, recordsK, a₀, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, rest⟩ :=
    h A _h0 ind Tno pTo r hr _h1 _h2 _h3 _h4 aSeed haT _h5 _h6 _h7 _h8 seedTrace σ y R hsT has L _h9
      hRpos _h10 _h11 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19 _h20 _h21 _h22 _h23 _h24
  exact ⟨p, pF, Qs, recordsK, a₀, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
    (fun n j => dbb_min _ (c11 n j (Fin.castSucc_lt_last j))), rest⟩

theorem local_canonical_cutoff_supply_on_event_slabs_with_spatial_ceilings_of_canonical_cutoff_gap
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (η₁ C1₁ C2₁ : ℝ) (Ctime₁ : ℝ≥0)
    (ε C1 C2 : ℝ) (Ctime : ℝ≥0) (Ctime₀ : ℝ≥0) (T₀ Qt : ℕ → ℝ)
    (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ)
    (h : canonicalCutoffEightfoldGapWithCutoffConstants F q η₁ C1₁ C2₁ Ctime₁ ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀) :
    LocalCanonicalCutoffSupply.localCanonicalCutoffSupplyOnEventSlabsWithSpatialCeilings F q η₁ C1₁ C2₁ Ctime₁ ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ := by
  intro A _h0 ind Ho Tno pTo r hr _h1 _h2 _h3 _h4 c hc K Kh Tn pT aSeed haT _h5 _h6 _h7 _h8
    seedTrace σ y R hsT has L _h9 hRpos _h10 _h11 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19 _h20 _h21
    _h22 _h23 _h24
  obtain ⟨p, pF, Qs, recordsK, a₀, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, rest⟩ :=
    h A _h0 ind Tno pTo r hr _h1 _h2 _h3 _h4 aSeed haT _h5 _h6 _h7 _h8 seedTrace σ y R hsT has L _h9
      hRpos _h10 _h11 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19 _h20 _h21 _h22 _h23 _h24
  exact ⟨p, pF, Qs, recordsK, a₀, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
    (fun n j => dbb_min _ (c11 n j (Fin.castSucc_lt_last j))), rest⟩

theorem local_canonical_cutoff_supply_of_canonical_cutoff_gap
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (ε C1 C2 : ℝ) (Ctime : ℝ≥0)
    (T₀ Qt : ℕ → ℝ)
    (h : canonicalCutoffFourfoldGap F q ε C1 C2 Ctime T₀ Qt) :
    LocalCanonicalCutoffSupply.localCanonicalCutoffSupply F q ε C1 C2 Ctime T₀ Qt := by
  intro A _h0 ind Ho Tno pTo r hr _h1 _h2 _h3 _h4 c hc K Kh Tn pT aSeed haT _h5 _h6 _h7 _h8
    seedTrace σ y R hsT has L _h9 hRpos _h10 _h11 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19 _h20 _h21
    _h22 _h23 _h24
  obtain ⟨Ctime₀, phi, Q, T₀, p, pF, recordsK, a₀, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    c12, c13, rest⟩ :=
    h A _h0 ind Tno pTo r hr _h1 _h2 _h3 _h4 aSeed haT _h5 _h6 _h7 _h8 seedTrace σ y R hsT has L _h9
      hRpos _h10 _h11 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19 _h20 _h21 _h22 _h23 _h24
  exact ⟨Ctime₀, phi, Q, T₀, p, pF, recordsK, a₀, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    (fun n j => dbb_min _ (c12 n j (Fin.castSucc_lt_last j))),
    (fun n hfin => dbb_min _ (c13 n hfin)), rest⟩

theorem local_canonical_cutoff_supply_with_spatial_ceilings_of_canonical_cutoff_gap
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (η₁ C1₁ C2₁ : ℝ) (Ctime₁ : ℝ≥0)
    (ε C1 C2 : ℝ) (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ)
    (h : canonicalCutoffEightfoldGapWithSpatialCeilings F q η₁ C1₁ C2₁ Ctime₁ ε C1 C2 Ctime T₀ Qt) :
    LocalCanonicalCutoffSupply.localCanonicalCutoffSupplyWithSpatialCeilings F q η₁ C1₁ C2₁ Ctime₁ ε C1 C2 Ctime T₀ Qt := by
  intro A _h0 ind Ho Tno pTo r hr _h1 _h2 _h3 _h4 c hc K Kh Tn pT aSeed haT _h5 _h6 _h7 _h8
    seedTrace σ y R hsT has L _h9 hRpos _h10 _h11 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19 _h20 _h21
    _h22 _h23 _h24
  obtain ⟨Ctime₀, phi, Q, T₀, p, pF, recordsK, a₀, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    c12, c13, rest⟩ :=
    h A _h0 ind Tno pTo r hr _h1 _h2 _h3 _h4 aSeed haT _h5 _h6 _h7 _h8 seedTrace σ y R hsT has L _h9
      hRpos _h10 _h11 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19 _h20 _h21 _h22 _h23 _h24
  exact ⟨Ctime₀, phi, Q, T₀, p, pF, recordsK, a₀, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    (fun n j => dbb_min _ (c12 n j (Fin.castSucc_lt_last j))),
    (fun n hfin => dbb_min _ (c13 n hfin)), rest⟩

end DifferentialGeometry.RicciFlow.LongTime
