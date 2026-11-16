module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts

@[expose] public section

noncomputable section

open Set
open DifferentialGeometry.Topology.ThreeManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleRegion

theorem cornerChart_mem_cornerBase_iff {W : CompactCarrier.{u}} (R : CircleRegion W)
    {k : Fin R.cornerCount} {w : ℝ × ℝ} (hw : w ∈ rimBox 2) :
    R.cornerChart k w ∈ R.cornerBase ↔ (0 ≤ w.1 ∧ 0 ≤ w.2) := by
  rw [R.cornerBase_eq, mem_ofPred_eq]
  have hsc := R.cornerScale_pos k
  constructor
  · intro h
    have h1 := h (R.cornerFirst k)
    have h2 := h (R.cornerSecond k)
    rw [R.chart_first k w hw] at h1
    rw [R.chart_second k w hw] at h2
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩ l
    by_cases hl1 : l = R.cornerFirst k
    · rw [hl1, R.chart_first k w hw]
      nlinarith
    by_cases hl2 : l = R.cornerSecond k
    · rw [hl2, R.chart_second k w hw]
      nlinarith
    exact (R.chart_other k l w hl1 hl2 hw).le

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleRegion
