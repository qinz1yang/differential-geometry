module

public import DifferentialGeometry.Topology.LoopSpace.Loops
public import DifferentialGeometry.Geometry.Measure.Area.SpanningArea
public import DifferentialGeometry.Geometry.Metric.CurveVariation.WeakLength

public section

noncomputable section


open Bundle Manifold Set MeasureTheory Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Measure.Area

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [ChartedSpace H P] [ChartedSpace G Q] [IsManifold I ∞ P] [IsManifold J ∞ Q]

theorem _root_.DifferentialGeometry.Topology.LoopSpace.IsLipschitzLoop.postcompose (g : SmoothRiemannianMetric I P)
    (h : SmoothRiemannianMetric J Q) (f : C(P, Q)) (L : ℝ≥0)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (γ : ContinuousFreeLoop P) (hγ : DifferentialGeometry.Topology.LoopSpace.IsLipschitzLoop g γ) :
    DifferentialGeometry.Topology.LoopSpace.IsLipschitzLoop h (f.comp γ) := by
  obtain ⟨V, hV⟩ := hγ
  refine ⟨L * V, fun x y => ?_⟩
  exact (hf (γ x) (γ y)).trans (by
    simpa only [ENNReal.coe_mul, mul_assoc] using
      mul_le_mul' (le_refl (L : ℝ≥0∞)) (hV x y))

variable [finiteDimensionalE : FiniteDimensional ℝ E]
  [finiteDimensionalF : FiniteDimensional ℝ F]
  [boundarylessI : I.Boundaryless] [boundarylessJ : J.Boundaryless]
  [t2P : T2Space P] [t2Q : T2Space Q]
  [compactP : CompactSpace P] [compactQ : CompactSpace Q]
  [connectedP : ConnectedSpace P] [connectedQ : ConnectedSpace Q]

omit connectedP connectedQ in
theorem loopLength_le_of_lipschitz (h : SmoothRiemannianMetric J Q)
    (γ : ContinuousFreeLoop Q) (V : ℝ≥0)
    (hV : ∀ x y, riemannianEDistOf h (γ x) (γ y) ≤ (V : ℝ≥0∞) * edist x y) :
    DifferentialGeometry.Topology.LoopSpace.loopLength h γ ≤ (V : ℝ) := by
  apply (ENNReal.ofReal_le_ofReal_iff V.coe_nonneg).mp
  rw [loopLength_eq_riemannianCurveLength h γ ⟨V, hV⟩,
    ENNReal.ofReal_coe_nnreal]
  unfold Geometry.Metric.CurveVariation.riemannianCurveLength
  refine iSup_le fun p => ?_
  have hstep (i : ℕ) : edist ((p.2.1 (i + 1) : ℝ) : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
      ((p.2.1 i : ℝ) : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) ≤
        ENNReal.ofReal (p.2.1 (i + 1) - p.2.1 i) := by
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm.trans_eq
      (Real.norm_of_nonneg (sub_nonneg.mpr (p.2.2.1 (Nat.le_succ i))))
  calc
    _ ≤ ∑ i ∈ Finset.range p.1,
        (V : ℝ≥0∞) * ENNReal.ofReal (p.2.1 (i + 1) - p.2.1 i) := by
      apply Finset.sum_le_sum
      intro i _
      exact (hV _ _).trans (mul_le_mul' le_rfl (hstep i))
    _ = (V : ℝ≥0∞) * ENNReal.ofReal (p.2.1 p.1 - p.2.1 0) := by
      rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
        (fun i _ => sub_nonneg.mpr (p.2.2.1 (Nat.le_succ i))), Finset.sum_range_sub]
    _ ≤ (V : ℝ≥0∞) * 1 := by
      apply mul_le_mul' le_rfl
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      linarith [(p.2.2.2 p.1).2, (p.2.2.2 0).1]
    _ = _ := mul_one _

omit connectedP connectedQ finiteDimensionalF boundarylessJ in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem eventually_loopUniformDistance_lt {K α : Type*}
    [TopologicalSpace K] [CompactSpace K] [LocallyCompactSpace K]
    (h : SmoothRiemannianMetric J Q) {p : Filter α}
    {S : α → C(K, ContinuousFreeLoop Q)} {Γ : C(K, ContinuousFreeLoop Q)}
    (hS : Filter.Tendsto S p (𝓝 Γ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in p, ∀ k, loopUniformDistance h (Γ k) (S ε k) < δ := by
  let : RiemannianBundle (TangentSpace J : Q → Type _) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle F (TangentSpace J : Q → Type _) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace Q := PseudoEMetricSpace.ofRiemannianMetric J Q
  have hu := ContinuousMap.continuous_uncurry.tendsto Γ |>.comp hS
  have hv := (EMetric.tendstoUniformly_iff.mp
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hu))
      (ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [hv] with ε hε k
  apply lt_of_le_of_lt (show loopUniformDistance h (Γ k) (S ε k) ≤ δ / 2 from ?_)
    (by linarith)
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨θ, rfl⟩
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hε (k, θ)).le

omit connectedP connectedQ in
theorem loopLength_postcompose_le (g : SmoothRiemannianMetric I P)
    (h : SmoothRiemannianMetric J Q) (f : C(P, Q)) (L : ℝ≥0)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (γ : ContinuousFreeLoop P) (hlip : DifferentialGeometry.Topology.LoopSpace.IsLipschitzLoop g γ) :
    DifferentialGeometry.Topology.LoopSpace.loopLength h (f.comp γ) ≤ (L : ℝ) * DifferentialGeometry.Topology.LoopSpace.loopLength g γ := by
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg L.coe_nonneg (DifferentialGeometry.Topology.LoopSpace.loopLength_nonneg g γ))).mp
  rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    loopLength_eq_riemannianCurveLength g γ hlip,
    loopLength_eq_riemannianCurveLength h (f.comp γ)
      (DifferentialGeometry.Topology.LoopSpace.IsLipschitzLoop.postcompose g h f L hf γ hlip)]
  exact Geometry.Metric.CurveVariation.riemannianCurveLength_comp_le g h f L hf (DifferentialGeometry.Topology.LoopSpace.loopLift γ) 0 1

end DifferentialGeometry.Geometry.Measure.Area
