module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTensorContinuity
public import DifferentialGeometry.Analysis.Calculus.ExtremeValue
public import DifferentialGeometry.Geometry.Curvature.RmNormBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingDatum

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem sqrt_rmNormSq_le_mul_max_scalar_one_of_phiAlmostNonnegative
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {W : Set ℝ} {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hanc : Perelman.PhiAlmostNonnegative (I := I) (M := M) S W Phi)
    (hdim : Module.finrank ℝ E = 3) {t : ℝ} (ht : t ∈ W) (x : M) :
    Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (I := I) S t x) ≤
      4 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) * max (S.scalar t x) 1 := by
  have hquot₀ := hPhi.quotientAntitoneOn (mem_Ioi.2 one_pos)
    (mem_Ioi.2 (zero_lt_one.trans_le (le_max_right (S.scalar t x) 1)))
    (le_max_right (S.scalar t x) 1)
  change Phi (max (S.scalar t x) 1) / max (S.scalar t x) 1 ≤ Phi 1 / 1 at hquot₀
  rw [div_one] at hquot₀
  have hquot : Phi (max (S.scalar t x) 1) ≤ Phi 1 * max (S.scalar t x) 1 :=
    (div_le_iff₀ (zero_lt_one.trans_le (le_max_right (S.scalar t x) 1))).mp hquot₀
  have hrm : S.rm04 t x = metricRm04At (S.metric t) x := by
    simp [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply]
  have hanc' : curvatureOperatorLowerBoundAt (I := I) (M := M) (S.metric t) x
      (metricAlgebraicCurvatureTensorAt (I := I) (M := M) (S.metric t) x)
      (Phi (S.scalar t x)) := by
    simpa [Perelman.PhiAlmostNonnegative, metricAlgebraicCurvatureTensorAt, hrm]
      using hanc t ht x
  have hmain := DifferentialGeometry.Geometry.Curvature.sqrt_rmNormSq_le_mul_max_scalar_one_of_phiAlmostNonnegative
    (g := S.metric t) (x := x) (Phi := Phi) hPhi.mono hPhi.pos hquot hanc' hdim
  rw [Noncollapsing.FlowMetricBall.rmNormSq, hrm]
  change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x)) ≤
    4 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) * max (metricScalarAt (S.metric t) x) 1
  exact hmain


end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem exists_forall_Icc_scalar_le {b : ℝ} (hb : b < s) :
    ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ x : P.Carrier, G.flow.scalar t x ≤ K := by
  have hsub : Icc a b ×ˢ (univ : Set P.Carrier) ⊆
      (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).carrier ×ˢ univ :=
    prod_mono (fun _ hz => ⟨hz.1, hz.2.trans_lt hb⟩) subset_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image
    (G.equation.scalarCont.mono hsub)
  exact ⟨K, fun t ht x => hK ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩⟩

theorem exists_forall_Icc_riemannNorm_le {b : ℝ} (hb : b < s) :
    ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ x : P.Carrier, G.riemannNorm t x ≤ K := by
  have hc : ContinuousOn (fun q : ℝ × P.Carrier => G.riemannNorm q.1 q.2)
      (Ico a s ×ˢ univ) :=
    (P.tensorFamily_normSq_continuousOn G.equation.smoothMetric.metricTensor_cont
      G.equation.rm04Cont).sqrt
  have hsub : Icc a b ×ˢ (univ : Set P.Carrier) ⊆ Ico a s ×ˢ univ :=
    prod_mono (fun _ hz => ⟨hz.1, hz.2.trans_lt hb⟩) subset_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image (hc.mono hsub)
  exact ⟨K, fun t ht x => hK ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩⟩

theorem exists_noncanonical_point_with_canonical_above_double {ε C1 C2 q T η : ℝ}
    (hq : 0 ≤ q) (hT : a ≤ T)
    (hbad : ∃ (x : P.Carrier) (t : ℝ), T ≤ t ∧ t < T + η ∧ t < s ∧ q < G.flow.scalar t x ∧
      ¬ ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 x t, W.capTubeHasNeckChart ε) :
    ∃ (x' : P.Carrier) (t' : ℝ), T ≤ t' ∧ t' < T + η ∧ t' < s ∧ q < G.flow.scalar t' x' ∧
      (¬ ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 x' t', W.capTubeHasNeckChart ε) ∧
      ∀ (y : P.Carrier) (t : ℝ), T ≤ t → t ≤ t' →
        2 * G.flow.scalar t' x' ≤ G.flow.scalar t y →
          ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 y t, W.capTubeHasNeckChart ε := by
  obtain ⟨x₀, t₀, hT₀, hη₀, hs₀, hq₀, hbad₀⟩ := hbad
  let B := (t₀ + min (T + η) s) / 2
  have ht₀B : t₀ < B := by
    have hmin : t₀ < min (T + η) s := lt_min hη₀ hs₀
    dsimp only [B]
    linarith
  have hBs : B < s := by
    have hmin : min (T + η) s ≤ s := min_le_right _ _
    dsimp only [B]
    linarith
  have hBη : B ≤ T + η := by
    have hmin : min (T + η) s ≤ T + η := min_le_left _ _
    dsimp only [B]
    linarith
  obtain ⟨K, hK⟩ := G.exists_forall_Icc_scalar_le hBs
  have hbound : ∀ t ∈ Icc T (T + (B - T)), ∀ x : P.Carrier, G.flow.scalar t x ≤ K := by
    intro t ht x
    exact hK t ⟨hT.trans ht.1, by linarith [ht.2]⟩ x
  obtain ⟨x', t', hTt', ht'B, hq', hbad', habove⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_maximal_bad_point_good_above_double
      (u := fun x t => G.flow.scalar t x)
      (Good := fun x t => ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 x t,
        W.capTubeHasNeckChart ε)
      (q := q) (T := T) (η := B - T) (K := K) hq hbound
      ⟨x₀, t₀, hT₀, by linarith [ht₀B], hq₀, hbad₀⟩
  refine ⟨x', t', hTt', ?_, ?_, hq', hbad', habove⟩
  · have h₁ : t' < B := by linarith [ht'B]
    linarith [hBη]
  · have h₁ : t' < B := by linarith [ht'B]
    linarith [hBs]


end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
