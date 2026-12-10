module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitVolumeAlgebra
public import DifferentialGeometry.Geometry.Metric.Convergence.EinsteinLimit

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

section Static

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

def defectSet (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (p : M) : Set ℝ :=
  {r : ℝ | ∃ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
    g.inner p v v ≤ 1 ∧ g.inner p w w ≤ 1 ∧
      r = |2 * ricciTensor g p v w + g.inner p v w|}

omit [SigmaCompactSpace M] in
theorem defectSet_bddAbove (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (p : M) :
    BddAbove (defectSet g p) := by
  set C : ℝ := (Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) : ℝ) *
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g p 2 (metricRicciAt g p)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hq : ∀ u : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p, |ricciTensor g p u u| ≤ C * g.inner p u u := by
    intro u
    rw [← metricRicciAt_apply_eq_ricciTensor]
    exact tensor02_quadForm_abs_le_normSq g (metricRicciAt g p) u
  refine ⟨2 * C + 1, ?_⟩
  rintro r ⟨v, w, hv, hw, rfl⟩
  have hsym := ricciTensor_symm g p v w
  have hgsym := g.symm p v w
  have hp := hq (v + w)
  have hm := hq (v - w)
  have hRp : ricciTensor g p (v + w) (v + w) =
      ricciTensor g p v v + ricciTensor g p v w + ricciTensor g p w v + ricciTensor g p w w := by
    simp only [map_add, add_apply]; ring
  have hRm : ricciTensor g p (v - w) (v - w) =
      ricciTensor g p v v - ricciTensor g p v w - ricciTensor g p w v + ricciTensor g p w w := by
    simp only [map_sub, sub_apply]; ring
  have hGp : g.inner p (v + w) (v + w) =
      g.inner p v v + g.inner p v w + g.inner p w v + g.inner p w w := by
    simp only [map_add, add_apply]; ring
  have hGm : g.inner p (v - w) (v - w) =
      g.inner p v v - g.inner p v w - g.inner p w v + g.inner p w w := by
    simp only [map_sub, sub_apply]; ring
  have h0p := metric_inner_self_nonneg g p (v + w)
  have h0m := metric_inner_self_nonneg g p (v - w)
  rw [hRp] at hp
  rw [hRm] at hm
  rw [hGp] at hp h0p
  rw [hGm] at hm h0m
  rw [hsym] at hp hm
  rw [← hgsym] at hp hm h0p h0m
  have hric : |ricciTensor g p w v| ≤ C := by
    rw [abs_le] at hp hm ⊢
    constructor <;> nlinarith
  have hinner : |g.inner p w v| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  rw [hsym, hgsym]
  calc |2 * ricciTensor g p w v + g.inner p w v|
      ≤ |2 * ricciTensor g p w v| + |g.inner p w v| := abs_add_le _ _
    _ = 2 * |ricciTensor g p w v| + |g.inner p w v| := by rw [abs_mul, abs_two]
    _ ≤ 2 * C + 1 := by linarith

omit [SigmaCompactSpace M] in
theorem defect_quad_le (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (p : M)
    (V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) :
    |2 * ricciTensor g p V V + g.inner p V V| ≤ sSup (defectSet g p) * g.inner p V V := by
  by_cases hV : V = 0
  · subst hV; simp
  have hpos : 0 < g.inner p V V := g.pos p V hV
  set c : ℝ := (Real.sqrt (g.inner p V V))⁻¹ with hc
  have hsq : Real.sqrt (g.inner p V V) ^ 2 = g.inner p V V := Real.sq_sqrt hpos.le
  have hsqpos : 0 < Real.sqrt (g.inner p V V) := Real.sqrt_pos.mpr hpos
  have hcc0 : c * c = (g.inner p V V)⁻¹ := by rw [hc, ← mul_inv, ← sq, hsq]
  have hcc : c * c * g.inner p V V = 1 := by rw [hcc0, inv_mul_cancel₀ hpos.ne']
  have hU : g.inner p (c • V) (c • V) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    linarith [hcc]
  have hmem : |2 * ricciTensor g p (c • V) (c • V) + g.inner p (c • V) (c • V)| ∈
      defectSet g p := ⟨c • V, c • V, hU.le, hU.le, rfl⟩
  have hle := le_csSup (defectSet_bddAbove g p) hmem
  have hexp : 2 * ricciTensor g p (c • V) (c • V) + g.inner p (c • V) (c • V) =
      (c * c) * (2 * ricciTensor g p V V + g.inner p V V) := by
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  rw [hexp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c * c)] at hle
  have hinv : g.inner p V V = (c * c)⁻¹ := by
    rw [hcc0, inv_inv]
  have hcpos : 0 < c * c := by positivity
  calc |2 * ricciTensor g p V V + g.inner p V V|
      = (c * c)⁻¹ * ((c * c) * |2 * ricciTensor g p V V + g.inner p V V|) := by
        rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
    _ ≤ (c * c)⁻¹ * sSup (defectSet g p) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = sSup (defectSet g p) * g.inner p V V := by rw [hinv]; ring

end Static

attribute [local instance] UnscathedParabolicLimit.topology
  UnscathedParabolicLimit.charts UnscathedParabolicLimit.smooth
  UnscathedParabolicLimit.hausdorff UnscathedParabolicLimit.sigmaCompact

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

abbrev UnscathedParabolicLimit.seqAt (Q : UnscathedParabolicLimit F)
    (s : ℝ) (hs : s ∈ Q.timeInterval) : PointedRiemannianSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) :=
  ⟨fun j =>
    { M := (Q.slice j s hs).stage.Carrier
      topology := inferInstance
      charted := inferInstance
      smooth := inferInstance
      sigmaCompact := inferInstance
      t2 := inferInstance
      t2TangentBundle := inferInstance
      basepoint := Q.point j s hs
      metric := scaleMetric (Q.times j)⁻¹ (inv_pos.mpr (Q.times_pos j)) (Q.slice j s hs).metric }⟩

abbrev UnscathedParabolicLimit.limitAt (Q : UnscathedParabolicLimit F)
    (s : ℝ) : PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) :=
  { M := Q.Carrier
    topology := Q.topology
    charted := Q.charts
    smooth := Q.smooth
    sigmaCompact := Q.sigmaCompact
    t2 := Q.hausdorff
    t2TangentBundle := inferInstance
    basepoint := Q.basepoint
    metric := Q.metric s }

theorem ricci_point_of_defect (Q : UnscathedParabolicLimit F) (s : ℝ)
    (hs : s ∈ Q.timeInterval)
    (Φ : Convergence.PointedRiemannianConvergenceMaps (Q.seqAt s hs) (Q.limitAt s) id)
    (C : Convergence.MetricConvergenceData Φ)
    (hcan : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k)
    (x : Q.Carrier)
    (hdef : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      NormalizedRicciDefect (Q.slice j s hs) (Φ.map j x) < ε) :
    ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      ricciTensor (Q.metric s) x v w = -(2 * s)⁻¹ * (Q.metric s).inner x v w := by
  have hs0 : 0 < s := Q.interval_pos hs
  have h := DifferentialGeometry.Geometry.Metric.Convergence.ricci_eq_of_ricciDefect_tendsto_zero
    (c := s) hs0 (Q.seqAt s hs) (Q.limitAt s) id Φ C hcan x (by
      intro ε hε
      filter_upwards [hdef ε hε] with j hj
      have hscale : scaleMetric s⁻¹ (inv_pos.mpr hs0)
          ((Q.seqAt s hs).obj (id j)).metric = (Q.slice j s hs).normalizedMetric := by
        apply SmoothRiemannianMetric.ext_inner
        intro y v w
        dsimp only [UnscathedParabolicLimit.seqAt, RegularSlice.normalizedMetric]
        simp only [id_eq, scaleMetric_inner]
        rw [Q.slice_time j s hs, mul_inv]
        ring
      rw [hscale]
      exact hj)
  simpa only [one_div] using h


theorem ricci_of_center
    (hcenter : ∀ (S : LatePointSequence F) (a v : ℝ), 0 < a → 0 < v →
      (∀ j, HasNormalizedSeed (S.slices j) (S.point j) a v) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, NormalizedRicciDefect (S.slices j) (S.point j) < ε)
    (Q : UnscathedParabolicLimit F) (s : ℝ) (hs : s ∈ Q.timeInterval)
    (Φ : Convergence.PointedRiemannianConvergenceMaps (Q.seqAt s hs) (Q.limitAt s) id)
    (C : Convergence.MetricConvergenceData Φ)
    (hcan : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k)
    (hseed : ∀ x : Q.Carrier, ∃ a v : ℝ, 0 < a ∧ 0 < v ∧
      ∀ᶠ j in atTop, HasNormalizedSeed (Q.slice j s hs) (Φ.map j x) a v) :
    RicciEqualsMetricMultiple (Q.metric s) (-(2 * s)⁻¹) ∧
      hasConstantSectionalCurvature (Q.metric s) (-(4 * s)⁻¹) := by
  have hs0 : 0 < s := Q.interval_pos hs
  have hric : RicciEqualsMetricMultiple (Q.metric s) (-(2 * s)⁻¹) := by
    intro x
    apply ricci_point_of_defect Q s hs Φ C hcan x
    intro ε hε
    obtain ⟨a, v, ha, hv, hx⟩ := hseed x
    obtain ⟨N, hN⟩ := eventually_atTop.mp hx
    let S' : LatePointSequence F :=
      { slices := fun j => Q.slice (j + N) s hs
        times_tendsto := by
          have h1 : Tendsto (fun j => Q.times (j + N)) atTop atTop :=
            Q.times_tendsto.comp (tendsto_add_atTop_nat N)
          refine (h1.atTop_mul_const hs0).congr fun j => ?_
          exact (Q.slice_time (j + N) s hs).symm
        point := fun j => Φ.map (j + N) x }
    have hseed' : ∀ j, HasNormalizedSeed (S'.slices j) (S'.point j) a v :=
      fun j => hN (j + N) (Nat.le_add_left N j)
    have h := hcenter S' a v ha hv hseed' ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp h
    refine eventually_atTop.mpr ⟨M + N, fun j hj => ?_⟩
    have hjN : j - N + N = j := Nat.sub_add_cancel (by omega)
    have := hM (j - N) (by omega)
    simp only [S'] at this
    rw [hjN] at this
    exact this
  refine ⟨hric, ?_⟩
  have hc := ricciEq_constSec (Q.metric s) _ hric
  have he : -(2 * s)⁻¹ / 2 = -(4 * s)⁻¹ := by
    rw [neg_div, div_eq_mul_inv, ← mul_inv, show 2 * s * 2 = 4 * s by ring]
  rwa [he] at hc

end DifferentialGeometry.RicciFlow.LongTime
