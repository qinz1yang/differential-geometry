module

public import Mathlib.Topology.Algebra.Support
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Geometry.Metric.Distance.RadialCutoff.SpacetimeLipschitz
public import DifferentialGeometry.Topology.Manifold.ZeroDimensional

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Distance.RadialCutoff

open Set Function _root_.Manifold
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [PreconnectedSpace M]

theorem radialCutoff_testFunction
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 < R)
    {a c a' c' : ℝ} {η : ℝ → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηsupp : tsupport η ⊆ Ioo a' c') :
    let φ := fun z : ℝ × M => η z.1 * radialDistanceCutoff g p R z.2
    (∀ α : M,
      LocallyLipschitzOn (Ioo a c ×ˢ (extChartAt I α).target)
        (fun z : ℝ × E => φ (z.1, (extChartAt I α).symm z.2))) ∧
    HasCompactSupport φ ∧
    tsupport φ ⊆ Ioo a' c' ×ˢ (univ : Set M) := by
  let φ := fun z : ℝ × M => η z.1 * radialDistanceCutoff g p R z.2
  change (∀ α : M,
      LocallyLipschitzOn (Ioo a c ×ˢ (extChartAt I α).target)
        (fun z : ℝ × E => φ (z.1, (extChartAt I α).symm z.2))) ∧
    HasCompactSupport φ ∧ tsupport φ ⊆ Ioo a' c' ×ˢ (univ : Set M)
  have hball : IsCompact (riemannianClosedBallOf g p R) := by
    by_cases hdim : Module.finrank ℝ E = 0
    · let _ : Subsingleton M := DifferentialGeometry.subsingleton_of_preconnected_of_finrank_eq_zero I hdim
      exact (Set.toFinite _).isCompact
    · let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
      exact hg.closedEBall_isCompact p R
  have hφsupport : tsupport φ ⊆ tsupport η ×ˢ riemannianClosedBallOf g p R := by
    apply closure_minimal _ ((isClosed_tsupport η).prod hball.isClosed)
    rintro ⟨t, x⟩ hx
    have hηx : η t ≠ 0 := by
      intro hzero
      exact hx (by simp only [φ, hzero, zero_mul])
    refine ⟨subset_tsupport η hηx, ?_⟩
    by_contra hout
    exact hx (by
      change η t * radialDistanceCutoff g p R x = 0
      rw [radialDistanceCutoff_eq_zero_of_not_mem_closedBall g p hR hout, mul_zero])
  have hφc : HasCompactSupport φ :=
    (hηc.isCompact.prod hball).of_isClosed_subset (isClosed_tsupport φ) hφsupport
  refine ⟨?_, hφc, ?_⟩
  · intro α
    exact locallyLipschitzOn_mul_radialDistanceCutoff_comp_extChartAt_symm
      g p α hR hη.locallyLipschitz.locallyLipschitzOn
  · intro z hz
    exact ⟨hηsupp (hφsupport hz).1, mem_univ _⟩

end DifferentialGeometry.Geometry.Metric.Distance.RadialCutoff
