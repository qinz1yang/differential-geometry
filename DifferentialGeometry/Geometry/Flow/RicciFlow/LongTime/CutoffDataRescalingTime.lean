module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DerivativeBoundRescale

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem KdataRescaleT :
    ∃ phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi ∧
    ∀ (Ko : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
      (Ctime₀ : ℝ≥0) (Q T₀ tK : ℕ → ℝ) (p pF : ℕ → Surgery.Topology.CutoffParameters)
      (recordsK : ∀ n (i : Fin (Ko n).eventCount), T₀ n ≤ (Ko n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (Ko n).toHistory i (p n))
      (a₀ : ℕ → ℝ),
      (∀ n i, Surgery.Topology.GeometricCutoffRecord (Ko n).toHistory i (pF n)) →
      (∀ n, 0 < a₀ n) →
      (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((Ko n).initialMetric 0) (a₀ n) x ∧
        -3 / a₀ n ≤ metricScalarAt ((Ko n).initialMetric 0) x) →
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n (i : Fin (Ko n).eventCount), T₀ n ≤ (Ko n).time i.succ →
        (pF n).delta ((Ko n).time i.succ) ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Q n) ≤
        ((recordsK n i hi).static b).neck.scale) →
      (∀ᶠ n in atTop, ∀ i hi b, 1 ≤ a₀ n * ((recordsK n i hi).static b).neck.scale) →
      (∀ n (j : Fin (Ko n).eventCount),
        ((Ko n).toHistory.event j).incoming.DerivativeBoundBefore Ctime₀ (Q n)
          (min ((Ko n).time j.succ) (tK n))) →
      (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion (((Ko n).rescale (c n) (hc n)).initialMetric 0)
          (a₀ n / c n) x ∧
        -3 / (a₀ n / c n) ≤
          metricScalarAt (((Ko n).rescale (c n) (hc n)).initialMetric 0) x) ∧
      (∀ n i hi b,
        (((Ko n).recordsKRescale (hc n) (recordsK n) i hi).static b).hasCanonicalWindow) ∧
      (∀ n (i : Fin ((Ko n).rescale (c n) (hc n)).eventCount),
        max 1 (T₀ n / c n) ≤ ((Ko n).rescale (c n) (hc n)).time i.succ →
        ((pF n).rescale (c n) (hc n)).delta (((Ko n).rescale (c n) (hc n)).time i.succ) ≤
          1 / ((n : ℝ) + 1)) ∧
      (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (c n * Q n) ≤
        (((Ko n).recordsKRescale (hc n) (recordsK n) i hi).static b).neck.scale) ∧
      (∀ᶠ n in atTop, ∀ i hi b, 1 ≤ a₀ n / c n *
        (((Ko n).recordsKRescale (hc n) (recordsK n) i hi).static b).neck.scale) ∧
      (∀ n (i : Fin ((Ko n).rescale (c n) (hc n)).eventCount), Perelman.PhiAlmostNonnegative
        (((Ko n).rescale (c n) (hc n)).toHistory.event i).incoming.flow
        (Ico (((Ko n).rescale (c n) (hc n)).time i.castSucc)
          (((Ko n).rescale (c n) (hc n)).time i.succ) ∩ Ici (max 1 (T₀ n / c n))) phi) ∧
      (∀ n (j : Fin ((Ko n).rescale (c n) (hc n)).eventCount),
        (((Ko n).rescale (c n) (hc n)).toHistory.event j).incoming.DerivativeBoundBefore
          Ctime₀ (c n * Q n)
          (min (((Ko n).rescale (c n) (hc n)).time j.succ) (tK n / c n))) := by
  obtain ⟨Phi, hPhi, hpinch⟩ := exists_admissible_pinching_function_rescale.{u}
  refine ⟨Phi, hPhi, ?_⟩
  intro Ko c hc Ctime₀ Q T₀ tK p pF recordsK a₀ recordsF ha₀ hHI hcanK hδF hscaleK hbirthA
    hslabK
  refine ⟨fun n => (Ko n).inFixedHamiltonIveyRegion_rescale (hc n) (hHI n),
    fun n => (Ko n).hcanK_rescale (hc n) (recordsK n) (hcanK n),
    fun n => (Ko n).hδF_rescale (hc n) (hδF n),
    fun n => (Ko n).hscaleK_rescale (hc n) (recordsK n) (hscaleK n),
    hbirthA.mono fun n hn => (Ko n).hbirthA_rescale (hc n) (recordsK n) hn,
    fun n i => hpinch (Ko n) (c n) (hc n) (pF n) (recordsF n) (a₀ n) (ha₀ n) (hHI n) _
      (le_max_left _ _) i,
    fun n => (Ko n).eventSlabsDerivT_rescale (hc n) (hslabK n)⟩

end DifferentialGeometry.RicciFlow.LongTime
