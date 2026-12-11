module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.ModelWindow
public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
public import DifferentialGeometry.Geometry.Neck.StandardCap.NormalizedInsertionNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.QuotientCollapse
public import DifferentialGeometry.Geometry.Curvature.Bounds.ReferenceCurvatureBounds
public import DifferentialGeometry.Geometry.Curvature.EmbeddingCurvatureJets
public import DifferentialGeometry.Topology.Manifold.LocalCompactness
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

public import DifferentialGeometry.Geometry.Curvature.OperatorScaling
public import DifferentialGeometry.Geometry.Neck.StandardCap.InsertionOuterCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.NormalizedInsertion
public import DifferentialGeometry.Geometry.Curvature.HamiltonIveyRegion
public import DifferentialGeometry.Geometry.Curvature.PositiveStability
public import DifferentialGeometry.Geometry.Curvature.SectionalOperator
public import DifferentialGeometry.Geometry.Neck.StandardCapCurvature
public import DifferentialGeometry.Geometry.Neck.InsertionChart
public import DifferentialGeometry.Geometry.Neck.ScalarControl

@[expose] public section

section

noncomputable section

section
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open Set Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Neck.StandardCap
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticThresholds

theorem exists_normalizedDatum_insertedMetric_core_curvature_pos (A : ℝ) (hA : 0 < A) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ hAB : 2 * A < δ⁻¹, ∀ k : ℕ, 2 ≤ k →
        ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k)
          (x : insertionBall δ⁻¹), ‖(x : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3)‖ ≤ conformalRadius (-A) →
          let out : SmoothRiemannianMetric (𝓡 3) (insertionBall δ⁻¹) :=
            insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric
          (∀ u v : TangentSpace (𝓡 3) x,
            out.inner x u u * out.inner x v v - out.inner x u v ^ 2 ≠ 0 →
              0 < sectionalCurvature out x u v) ∧ 0 < metricScalarAt out x := by
  have hr : conformalRadius (-A) < transitionEnd := by
    simpa only [conformalRadius_zero] using strictMono_conformalRadius (neg_neg_of_pos hA)
  have hK : IsCompact {x : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 | ‖x‖ ≤ conformalRadius (-A)} := by
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3) (conformalRadius (-A))
  have hpos : ∀ x ∈ {x : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 | ‖x‖ ≤ conformalRadius (-A)},
      ∀ u v : TangentSpace (𝓡 3) x,
      Neck.metric.inner x u u * Neck.metric.inner x v v - Neck.metric.inner x u v ^ 2 ≠ 0 →
        0 < sectionalCurvature Neck.metric x u v := by
    intro x hx
    exact Neck.sectionalCurvature_pos (lt_of_le_of_lt hx hr)
  obtain ⟨ε, hε, hstable⟩ := exists_pos_sectionalCurvature_of_small_metricDerivENormSupOn Neck.metric hK hpos
  obtain ⟨δ₀, hδ₀, hδ₀half, hmod⟩ :=
    DifferentialGeometry.Geometry.Neck.StandardCap.exists_normalizedDatum_insertedMetric_ball_error_lt A hA 0 (by norm_num) 2 ε hε
  refine ⟨δ₀, hδ₀, hδ₀half, ?_⟩
  intro δ hδ hδle
  obtain ⟨hAB, _, hb⟩ := hmod δ hδ hδle
  refine ⟨hAB, ?_⟩
  intro k hk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d x hx
  dsimp only
  have hsmall := hb k hk g x₀ d
  have hs := hstable (insertionBall δ⁻¹)
    (insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric) ?_ x hx
  · exact ⟨hs, metricScalarAt_pos_of_sectionalCurvature_pos _ x (by simp) hs⟩
  · apply (metricDerivENormSupOn_mono (K := {y : insertionBall δ⁻¹ | ‖(y : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3)‖ ≤ conformalRadius (-A)})
      (fun y hy => (show ‖(y : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3)‖ ≤ conformalRadius (-A) from hy).trans (by simpa using hr.le))
      (le_refl 2) _ _ _).trans_lt hsmall

private theorem core_HamiltonIvey_of_positive {U : Opens RicciFlow.Surgery.StandardCap.InsertionQuotient.E3}
    (out : SmoothRiemannianMetric (𝓡 3) U) (x : U)
    (hs : ∀ u v : TangentSpace (𝓡 3) x,
      out.inner x u u * out.inner x v v - out.inner x u v ^ 2 ≠ 0 →
        0 < sectionalCurvature out x u v) (hR : 0 < metricScalarAt out x) :
    0 ≤ leastCurvatureOperatorEigenvalueAt out x (metricAlgebraicCurvatureTensorAt out x) ∧
      ∀ a L : ℝ, L ≤ 0 →
        (metricScalarAt out x,
          2 * leastCurvatureOperatorEigenvalueAt out x (metricAlgebraicCurvatureTensorAt out x)) ∈
            fixedHamiltonIveyRegion a ∧ L ≤ metricScalarAt out x := by
  obtain ⟨B, hB⟩ := exists_orthonormalBasisAt (I := 𝓡 3) out x
    (show Module.finrank ℝ RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 = 3 by simp)
  have hν : 0 ≤ leastCurvatureOperatorEigenvalueAt out x (metricAlgebraicCurvatureTensorAt out x) :=
    leastCurvatureOperatorEigenvalueAt_nonneg_of_sectionalCurvature_nonneg (I := 𝓡 3) out x B hB
      (fun u v hv => (hs u v hv).le)
  refine ⟨hν, ?_⟩
  intro a L hL
  exact ⟨Or.inl (mul_nonneg (by norm_num) hν), hL.trans hR.le⟩

theorem exists_normalizedDatum_insertedMetric_core_HamiltonIvey (A : ℝ) (hA : 0 < A) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ hAB : 2 * A < δ⁻¹, ∀ k : ℕ, 2 ≤ k →
        ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k)
          (x : insertionBall δ⁻¹), ‖(x : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3)‖ ≤ conformalRadius (-A) →
          let out : SmoothRiemannianMetric (𝓡 3) (insertionBall δ⁻¹) :=
            insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric
          0 ≤ leastCurvatureOperatorEigenvalueAt out x (metricAlgebraicCurvatureTensorAt out x) ∧
          ∀ a L : ℝ, L ≤ 0 →
            (metricScalarAt out x,
              2 * leastCurvatureOperatorEigenvalueAt out x (metricAlgebraicCurvatureTensorAt out x)) ∈
              fixedHamiltonIveyRegion a ∧ L ≤ metricScalarAt out x := by
  obtain ⟨δ₀, hδ₀, hδ₀half, hb⟩ := exists_normalizedDatum_insertedMetric_core_curvature_pos A hA
  refine ⟨δ₀, hδ₀, hδ₀half, ?_⟩
  intro δ hδ hδle
  obtain ⟨hAB, hp⟩ := hb δ hδ hδle
  refine ⟨hAB, ?_⟩
  intro k hk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d x hx
  dsimp only
  let out : SmoothRiemannianMetric (𝓡 3) (insertionBall δ⁻¹) :=
    insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric
  obtain ⟨hs, hR⟩ := hp k hk g x₀ d x hx
  exact core_HamiltonIvey_of_positive out x hs hR

private abbrev EC := EuclideanSpace ℝ (Fin 2) × ℝ
private abbrev S2 := Metric.sphere (0 : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private local instance : NeZero (Module.finrank ℝ EC) := ⟨by simp⟩
private abbrev _root_.DifferentialGeometry.RicciFlow.Surgery.StandardCap.cyl := roundCylinderMetric (E := RicciFlow.Surgery.StandardCap.InsertionQuotient.E3) (n := 2)
private local instance (U : Opens (S2 × ℝ)) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen IC U.isOpen)

section Incoming
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

theorem normalizedDatum_controlledMetric_curvature (d : normalizedDatum g x₀ δ k)
    (q : openCylinder δ⁻¹) :
    metricScalarAt d.controlledMetric q = metricScalarAt g (d.controlledMap q) / metricScalarAt g x₀ ∧
      leastCurvatureOperatorEigenvalueAt d.controlledMetric q
          (metricAlgebraicCurvatureTensorAt d.controlledMetric q) =
        leastCurvatureOperatorEigenvalueAt g (d.controlledMap q)
          (metricAlgebraicCurvatureTensorAt g (d.controlledMap q)) / metricScalarAt g x₀ := by
  have hrange : range d.controlledChart = univ := d.controlledChart.surjective.range_eq
  let : SigmaCompactSpace d.controlledImage := isSigmaCompact_univ_iff.mp
    (hrange ▸ isSigmaCompact_range d.controlledChart.continuous)
  rw [d.controlledMetric_eq_pullback_controlledChart]
  constructor
  · exact metricScalarAt_pullback_scaleMetric_restrictOpenCross g d.controlledImage
      d.controlledChart (metricScalarAt g x₀) d.scalar_pos q
  · rw [leastCurvatureOperatorEigenvalueAt_pullbackMetricCross,
      DifferentialGeometry.Geometry.Curvature.leastCurvatureOperatorEigenvalueAt_scaleMetric,
      leastCurvatureOperatorEigenvalueAt_restrictOpen]
    rfl

private theorem controlled_scalar_pos (d : normalizedDatum g x₀ δ k)
    (hk : 2 ≤ k) (hδ : δ ≤ 1 / 200000000) (q : openCylinder δ⁻¹) :
    0 < metricScalarAt d.controlledMetric q := by
  rw [(normalizedDatum_controlledMetric_curvature d q).1]
  apply div_pos _ d.scalar_pos
  apply d.scalar_pos_of_controlled hk (by linarith)
  exact ⟨q.property.1.le, q.property.2.le⟩

private theorem controlled_HamiltonIvey (d : normalizedDatum g x₀ δ k)
    (a : ℝ) (q : openCylinder δ⁻¹)
    (hin : (metricScalarAt g (d.controlledMap q),
      2 * leastCurvatureOperatorEigenvalueAt g (d.controlledMap q)
        (metricAlgebraicCurvatureTensorAt g (d.controlledMap q))) ∈ fixedHamiltonIveyRegion a) :
    (metricScalarAt d.controlledMetric q,
      2 * leastCurvatureOperatorEigenvalueAt d.controlledMetric q
        (metricAlgebraicCurvatureTensorAt d.controlledMetric q)) ∈
      fixedHamiltonIveyRegion (metricScalarAt g x₀ * a) := by
  obtain ⟨hR, hν⟩ := normalizedDatum_controlledMetric_curvature d q
  rw [hR, hν, ← mul_div_assoc]
  exact (mem_fixedHamiltonIveyRegion_scale_iff d.scalar_pos a _ _).mpr hin
end Incoming

private theorem outer_point {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (x : insertionBall B) (hx : conformalRadius (-A) < ‖(x : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3)‖) :
    ∃ q : insertionCylinder A B, insertionMap hA hAB q = x ∧ -A < q.val.2 := by
  have hxann : x.val ∈ insertionAnnulus A B := by
    constructor
    · exact (strictMono_conformalRadius (by linarith : -2 * A < -A)).trans hx
    · rw [conformalRadius_cylindrical (by linarith : 0 ≤ B)]
      exact x.property
  have hr : x ∈ range (insertionMap hA hAB) := by
    rw [range_insertionMap]
    exact hxann
  obtain ⟨q, hq⟩ := hr
  refine ⟨q, hq, ?_⟩
  have he : ‖(x : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3)‖ = conformalRadius q.val.2 := by
    rw [← hq, insertionMap_apply, StandardCap.conformalMap_norm]
  rw [he] at hx
  exact strictMono_conformalRadius.lt_iff_lt.mp hx

private theorem rounding_gain_nonneg (z : ℝ) (hz : z ≤ 0) :
    0 ≤ (-deriv (deriv StandardCap.conformalFactor) z) / 2 := by
  rcases lt_or_eq_of_le hz with h | rfl
  · exact div_nonneg (neg_nonneg.mpr (StandardCap.conformalFactor_signs_of_neg h).2.2.le) (by norm_num)
  · have hD : deriv (deriv StandardCap.conformalFactor) 0 = 0 := by
      simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one, iteratedDeriv_zero] using StandardCap.iteratedDeriv_conformalFactor_zero 2
    rw [hD, neg_zero, zero_div]

theorem exists_normalizedDatum_insertedMetric_pinching :
    ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ hAB : 2 * A < δ⁻¹, ∀ k : ℕ, 2 ≤ k →
          ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
          [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
          [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
          [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
          ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k),
            let out := scaleMetric (metricScalarAt g x₀)⁻¹ (inv_pos.mpr d.scalar_pos)
              (insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric)
            (∀ x, 0 < metricScalarAt out x) ∧
              ∀ a : ℝ, 0 < a →
                (∀ q : openCylinder δ⁻¹,
                  (metricScalarAt g (d.controlledMap q),
                    2 * leastCurvatureOperatorEigenvalueAt g (d.controlledMap q)
                      (metricAlgebraicCurvatureTensorAt g (d.controlledMap q))) ∈
                    fixedHamiltonIveyRegion a) →
                ∀ x, (metricScalarAt out x,
                  2 * leastCurvatureOperatorEigenvalueAt out x
                    (metricAlgebraicCurvatureTensorAt out x)) ∈ fixedHamiltonIveyRegion a := by
  obtain ⟨A, hA, hsmall, hgain⟩ := exists_insertedMetric_outer_curvature_gain
  obtain ⟨τ, hτ, hτhalf, hcore⟩ := exists_normalizedDatum_insertedMetric_core_curvature_pos A hA
  let δ₀ := min τ (1 / 200000000 : ℝ)
  refine ⟨A, hA, hsmall, δ₀, lt_min hτ (by norm_num),
    (min_le_left _ _).trans_lt hτhalf, ?_⟩
  intro δ hδ hδle
  have hδτ : δ ≤ τ := hδle.trans (min_le_left _ _)
  have hδtiny : δ ≤ 1 / 200000000 := hδle.trans (min_le_right _ _)
  obtain ⟨hAB, hc⟩ := hcore δ hδ hδτ
  refine ⟨hAB, ?_⟩
  intro k hk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  let : IsManifold IC ∞ (S2 × ℝ) := inferInstance
  let : IsManifold IC ∞ (openCylinder δ⁻¹) := inferInstance
  let : IsManifold IC 1 (openCylinder δ⁻¹) := inferInstance
  let : IsManifold IC 2 (openCylinder δ⁻¹) := inferInstance
  let : IsManifold IC 3 (openCylinder δ⁻¹) := inferInstance
  let : T2Space (openCylinder δ⁻¹) := inferInstance
  let : IsManifold (𝓡 3) ∞ (insertionBall δ⁻¹) := inferInstance
  let : IsManifold (𝓡 3) 1 (insertionBall δ⁻¹) := inferInstance
  let : IsManifold (𝓡 3) 2 (insertionBall δ⁻¹) := inferInstance
  let : IsManifold (𝓡 3) 3 (insertionBall δ⁻¹) := inferInstance
  let : T2Space (insertionBall δ⁻¹) := inferInstance
  let : IsManifold I 1 M := inferInstance
  let : IsManifold I 2 M := inferInstance
  let normOut := insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric
  have hclose : metricDerivENormSupOn univ 2 d.controlledMetric
      (RicciFlow.Surgery.StandardCap.cyl.restrictOpen (openCylinder δ⁻¹)) (RicciFlow.Surgery.StandardCap.cyl.restrictOpen (openCylinder δ⁻¹)) <
        ENNReal.ofReal (1 / 100000000 : ℝ) := by
    exact ((metricDerivENormSupOn_mono (subset_refl univ) hk _ _ _).trans_lt
      d.controlledMetric_error_lt).trans
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ.le).mpr (by linarith))
  have hmono (q : insertionCylinder A δ⁻¹) (hq : -A < q.val.2) :
      metricScalarAt d.controlledMetric (Opens.inclusion (insertionCylinder_le_original hAB) q) ≤
          metricScalarAt normOut (insertionMap hA hAB q) ∧
        2 * leastCurvatureOperatorEigenvalueAt d.controlledMetric (Opens.inclusion (insertionCylinder_le_original hAB) q)
            (metricAlgebraicCurvatureTensorAt d.controlledMetric (Opens.inclusion (insertionCylinder_le_original hAB) q)) ≤
          2 * leastCurvatureOperatorEigenvalueAt normOut (insertionMap hA hAB q)
            (metricAlgebraicCurvatureTensorAt normOut (insertionMap hA hAB q)) := by
    by_cases hz : q.val.2 ≤ 0
    · obtain ⟨hR, hν⟩ := hgain δ⁻¹ hAB (1 - Real.sqrt δ)
        d.controlledMetric_cylinder_lower.1 d.controlledMetric hclose q ⟨hq, hz⟩
      have hn := rounding_gain_nonneg q.val.2 hz
      exact ⟨(le_add_of_nonneg_right hn).trans hR, (le_add_of_nonneg_right hn).trans hν⟩
    · obtain ⟨hR, hν⟩ := insertedMetric_retained_curvature hA hAB
        d.controlledMetric_cylinder_lower.1 d.controlledMetric q (le_of_not_ge hz)
      exact ⟨hR.symm.le, (congrArg (fun t : ℝ => 2 * t) hν.symm).le⟩
  have hRpos (x : insertionBall δ⁻¹) : 0 < metricScalarAt normOut x := by
    by_cases hx : ‖(x : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3)‖ ≤ conformalRadius (-A)
    · exact (hc k hk g x₀ d x hx).2
    · obtain ⟨q, rfl, hq⟩ := outer_point hA hAB x (lt_of_not_ge hx)
      exact (controlled_scalar_pos d hk hδtiny _).trans_le (hmono q hq).1
  have hHI (a : ℝ) (ha : 0 < a)
      (hin : ∀ q : openCylinder δ⁻¹,
        (metricScalarAt g (d.controlledMap q),
          2 * leastCurvatureOperatorEigenvalueAt g (d.controlledMap q)
            (metricAlgebraicCurvatureTensorAt g (d.controlledMap q))) ∈ fixedHamiltonIveyRegion a)
      (x : insertionBall δ⁻¹) :
      (metricScalarAt normOut x,
        2 * leastCurvatureOperatorEigenvalueAt normOut x (metricAlgebraicCurvatureTensorAt normOut x)) ∈
          fixedHamiltonIveyRegion (metricScalarAt g x₀ * a) := by
    by_cases hx : ‖(x : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3)‖ ≤ conformalRadius (-A)
    · have hs := (hc k hk g x₀ d x hx).1
      obtain ⟨B, hB⟩ := exists_orthonormalBasisAt (I := 𝓡 3) normOut x
        (show Module.finrank ℝ RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 = 3 by simp)
      exact Or.inl (mul_nonneg (by norm_num)
        (leastCurvatureOperatorEigenvalueAt_nonneg_of_sectionalCurvature_nonneg
          normOut x B hB (fun u v hv => (hs u v hv).le)))
    · obtain ⟨q, rfl, hq⟩ := outer_point hA hAB x (lt_of_not_ge hx)
      exact mem_fixedHamiltonIveyRegion_of_le (mul_pos d.scalar_pos ha)
        (hmono q hq).1 (hmono q hq).2 (hRpos _).le
        (controlled_HamiltonIvey d a _ (hin _))
  dsimp only
  constructor
  · intro x
    rw [DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric, inv_inv]
    exact mul_pos d.scalar_pos (hRpos x)
  · intro a ha hin x
    have ht := (mem_fixedHamiltonIveyRegion_scale_iff (inv_pos.mpr d.scalar_pos)
      (metricScalarAt g x₀ * a) (metricScalarAt normOut x)
      (2 * leastCurvatureOperatorEigenvalueAt normOut x (metricAlgebraicCurvatureTensorAt normOut x))).mpr
        (hHI a ha hin x)
    have hp : (metricScalarAt g x₀)⁻¹ * (metricScalarAt g x₀ * a) = a := by
      rw [← mul_assoc, inv_mul_cancel₀ d.scalar_pos.ne', one_mul]
    rw [hp] at ht
    have hRs : metricScalarAt
        (scaleMetric (metricScalarAt g x₀)⁻¹ (inv_pos.mpr d.scalar_pos) normOut) x =
        metricScalarAt normOut x / (metricScalarAt g x₀)⁻¹ := by
      rw [DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric]
      ring
    rw [hRs,
      DifferentialGeometry.Geometry.Curvature.leastCurvatureOperatorEigenvalueAt_scaleMetric,
      ← mul_div_assoc]
    exact ht

attribute [local instance] RicciFlow.Surgery.StandardCap.InsertionQuotient.quotientChartedSpace RicciFlow.Surgery.StandardCap.InsertionQuotient.quotientIsManifold

section Quotient
open DifferentialGeometry.Topology.Manifold.Attachment
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

private theorem quotient_curvature (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹)
    (x : RicciFlow.Surgery.StandardCap.InsertionQuotient (inv_pos.mpr d.precision_pos)) :
    let out := scaleMetric (metricScalarAt g x₀)⁻¹ (inv_pos.mpr d.scalar_pos)
      (insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric)
    let y := radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos) x
    metricScalarAt (d.positiveSideInsertionMetric hA hAB) x = metricScalarAt out y ∧
      leastCurvatureOperatorEigenvalueAt (d.positiveSideInsertionMetric hA hAB) x
          (metricAlgebraicCurvatureTensorAt (d.positiveSideInsertionMetric hA hAB) x) =
        leastCurvatureOperatorEigenvalueAt out y (metricAlgebraicCurvatureTensorAt out y) := by
  let normOut := insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric
  let out := scaleMetric (metricScalarAt g x₀)⁻¹ (inv_pos.mpr d.scalar_pos) normOut
  let D : RicciFlow.Surgery.StandardCap.InsertionQuotient (inv_pos.mpr d.precision_pos) ≃ₘ⟮𝓡 3, 𝓡 3⟯ insertionBall δ⁻¹ :=
    radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)
  have he : d.positiveSideInsertionMetric hA hAB = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross out D := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v w
    rw [normalizedDatum.positiveSideInsertionMetric, scaleMetric_inner,
      RicciFlow.Surgery.StandardCap.insertedQuotientMetric_inner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    rfl
  dsimp only
  rw [he]
  constructor
  · have hp := metricScalarAt_pullback_scaleMetricCross normOut D
      (metricScalarAt g x₀)⁻¹ (inv_pos.mpr d.scalar_pos) x
    exact hp.trans ((show metricScalarAt normOut (D x) / (metricScalarAt g x₀)⁻¹ =
        ((metricScalarAt g x₀)⁻¹)⁻¹ * metricScalarAt normOut (D x) by ring).trans
      (DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric
        (metricScalarAt g x₀)⁻¹ (inv_pos.mpr d.scalar_pos) normOut (D x)).symm)
  · exact leastCurvatureOperatorEigenvalueAt_pullbackMetricCross out D x
end Quotient

theorem exists_normalizedDatum_positiveSideInsertionMetric_pinching :
    ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ hAB : 2 * A < δ⁻¹, ∀ k : ℕ, 2 ≤ k →
          ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
          [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
          [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
          [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
          ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k),
            (∀ x, 0 < metricScalarAt (d.positiveSideInsertionMetric hA hAB) x) ∧
              ∀ a : ℝ, 0 < a →
                (∀ q : openCylinder δ⁻¹,
                  (metricScalarAt g (d.controlledMap q),
                    2 * leastCurvatureOperatorEigenvalueAt g (d.controlledMap q)
                      (metricAlgebraicCurvatureTensorAt g (d.controlledMap q))) ∈
                    fixedHamiltonIveyRegion a) →
                ∀ x, (metricScalarAt (d.positiveSideInsertionMetric hA hAB) x,
                  2 * leastCurvatureOperatorEigenvalueAt (d.positiveSideInsertionMetric hA hAB) x
                    (metricAlgebraicCurvatureTensorAt (d.positiveSideInsertionMetric hA hAB) x)) ∈
                    fixedHamiltonIveyRegion a := by
  obtain ⟨A, hA, hsmall, δ₀, hδ₀, hhalf, hp⟩ := exists_normalizedDatum_insertedMetric_pinching
  refine ⟨A, hA, hsmall, δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hle
  obtain ⟨hAB, hb⟩ := hp δ hδ hle
  refine ⟨hAB, ?_⟩
  intro k hk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  obtain ⟨hR, hHI⟩ := hb k hk g x₀ d
  constructor
  · intro x
    rw [(quotient_curvature d hA hAB x).1]
    exact hR _
  · intro a ha hin x
    rw [(quotient_curvature d hA hAB x).1, (quotient_curvature d hA hAB x).2]
    exact hHI a ha hin _

end DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticThresholds
end
end
end

noncomputable section

section
open DifferentialGeometry.Geometry.Neck.StandardCap
open Bundle Manifold Set Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric.Tensor
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology BigOperators ENNReal
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticThresholds

theorem exists_normalizedDatum_insertedMetric_cap_derivative_bounds :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧ ∀ (A : ℝ) (hA : 0 < A) (m : ℕ),
      ∃ δ₀ > 0, δ₀ < 1 / 2 ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
        ∃ hAB : 2 * A < δ⁻¹, ∀ k : ℕ, m + 2 ≤ k →
          ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
            [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
            [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
            [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
            ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k)
              (q : insertionBall δ⁻¹), ‖(q : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3)‖ ≤ transitionEnd →
              let G := insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric
              (∀ j ≤ m, Real.sqrt (normSq0S G q (4 + j) (iterCov G 4 (metricRm04 G) j q)) ≤ C j) ∧
                |metricScalarAt G q| ≤ C 0 := by
  choose K hK hKb using fun j : ℕ =>
    exists_pos_bound_intrinsic_curvature_derivative_of_metric_jets_on_opens
      j (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  let C : ℕ → ℝ := fun j => 1 + 9 * K j
  have hC (j : ℕ) : 0 < C j := by dsimp only [C]; linarith [hK j]
  refine ⟨C, hC, ?_⟩
  intro A hA m
  obtain ⟨δ₀, hδ₀, hhalf, hmod⟩ := DifferentialGeometry.Geometry.Neck.StandardCap.exists_normalizedDatum_insertedMetric_ball_error_lt
    A hA 0 le_rfl (m + 2) (1 / 2) (by norm_num)
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hδle
  obtain ⟨hAB, _hfit, herror⟩ := hmod δ hδ hδle
  refine ⟨hAB, ?_⟩
  intro k hmk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d q hq
  dsimp only
  let G := insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric
  let G₀ := Neck.metric.restrictOpen (insertionBall δ⁻¹)
  have he := herror k hmk g x₀ d
  have hq' : q ∈ {q : insertionBall δ⁻¹ | ‖(q : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3)‖ ≤ transitionEnd + 0} := by simpa using hq
  have hj (s : ℕ) (hs : s ≤ m + 2) : Convergence.metricDerivNorm s G G₀ G₀ q ≤ 1 / 2 :=
    (DifferentialGeometry.Geometry.Metric.metricDerivNorm_lt_of_sup_lt _ _ _ _ _ he hs hq').le
  have hl (v : TangentSpace (𝓡 3) q) : (1 / 2 : ℝ) * G₀.inner q v v ≤ G.inner q v v := by
    have h := (inner_bounds_of_metricDerivNorm_le G₀ G q (hj 0 (by omega)) v).1
    norm_num at h ⊢
    exact h
  have hraw (j : ℕ) (hjm : j ≤ m) :
      Real.sqrt (normSq0S G q (4 + j) (iterCov G 4 (metricRm04 G) j q)) ≤ K j :=
    hKb j (insertionBall δ⁻¹) G q hl (fun s hs => hj s (by omega))
  constructor
  · intro j hjm
    exact (hraw j hjm).trans (by dsimp only [C]; linarith [hK j])
  · have hs : |metricScalarAt G q| ≤
        9 * Real.sqrt (normSq0S G q 4 (metricRm04 G q)) := by
      have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) q) = 3 := by
        change Module.finrank ℝ RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 = 3
        simp
      change |metricScalarAt G q| ≤ 9 * Real.sqrt (normSq0S G q 4 (metricRm04At G q))
      simpa only [hdim, Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num] using scalar_abs_le_rm G q
    have hb := hraw 0 (Nat.zero_le _)
    change Real.sqrt (normSq0S G q 4 (metricRm04 G q)) ≤ K 0 at hb
    change |metricScalarAt G q| ≤ 1 + 9 * K 0
    linarith only [hs, hb]

private theorem inverse_scale_curvature_norm (U : Opens RicciFlow.Surgery.StandardCap.InsertionQuotient.E3)
    (G : SmoothRiemannianMetric (𝓡 3) U) (Q : ℝ) (hQ : 0 < Q) (j : ℕ) (q : U) :
    Real.sqrt (normSq0S (scaleMetric Q⁻¹ (inv_pos.mpr hQ) G) q (4 + j)
      (iterCov (scaleMetric Q⁻¹ (inv_pos.mpr hQ) G) 4
        (metricRm04 (scaleMetric Q⁻¹ (inv_pos.mpr hQ) G)) j q)) =
      Q ^ (1 + (j : ℝ) / 2) * Real.sqrt (normSq0S G q (4 + j) (iterCov G 4 (metricRm04 G) j q)) := by
  have h := sqrt_normSq0S_iterCov_metricRm04_scaleMetric_sq G (Real.sqrt Q)⁻¹
    (inv_pos.mpr (Real.sqrt_pos.mpr hQ)) j q
  have hscale : ((Real.sqrt Q)⁻¹) ^ 2 = Q⁻¹ := by rw [inv_pow, Real.sq_sqrt hQ.le]
  have hpow : (Real.sqrt Q) ^ (2 + j) = Q ^ (1 + (j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hQ.le]
    congr 1
    push_cast
    ring
  have hg : scaleMetric ((Real.sqrt Q)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hQ))) G =
      scaleMetric Q⁻¹ (inv_pos.mpr hQ) G := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [scaleMetric_inner, hscale]
  rw [hg, inv_inv, hpow] at h
  exact h

theorem exists_normalizedDatum_physicalInsertedMetric_cap_derivative_bounds :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧ ∀ (A : ℝ) (hA : 0 < A) (m : ℕ),
      ∃ δ₀ > 0, δ₀ < 1 / 2 ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
        ∃ hAB : 2 * A < δ⁻¹, ∀ k : ℕ, m + 2 ≤ k →
          ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
            [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
            [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
            [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
            ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k)
              (q : insertionBall δ⁻¹), ‖(q : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3)‖ ≤ transitionEnd →
              let Q := metricScalarAt g x₀
              let G := scaleMetric Q⁻¹ (inv_pos.mpr d.scalar_pos)
                (insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric)
              (∀ j ≤ m, Real.sqrt (normSq0S G q (4 + j) (iterCov G 4 (metricRm04 G) j q)) ≤
                C j * Q ^ (1 + (j : ℝ) / 2)) ∧ |metricScalarAt G q| ≤ C 0 * Q := by
  obtain ⟨C, hC, hb⟩ := exists_normalizedDatum_insertedMetric_cap_derivative_bounds
  refine ⟨C, hC, ?_⟩
  intro A hA m
  obtain ⟨δ₀, hδ₀, hhalf, hmod⟩ := hb A hA m
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hδle
  obtain ⟨hAB, hbound⟩ := hmod δ hδ hδle
  refine ⟨hAB, ?_⟩
  intro k hmk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d q hq
  obtain ⟨hj, hs⟩ := hbound k hmk g x₀ d q hq
  dsimp only
  constructor
  · intro j hjm
    rw [inverse_scale_curvature_norm (insertionBall δ⁻¹) _ _ d.scalar_pos]
    exact (mul_le_mul_of_nonneg_left (hj j hjm) (Real.rpow_pos_of_pos d.scalar_pos _).le).trans_eq (mul_comm _ _)
  · rw [metricScalarAt_scaleMetric, inv_inv, abs_mul, abs_of_pos d.scalar_pos]
    exact (mul_le_mul_of_nonneg_left hs d.scalar_pos.le).trans_eq (mul_comm _ _)

private theorem sigmaCompactSpace_of_secondCountable
    {M : Type*} [TopologicalSpace M] [ChartedSpace RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 M]
    [hSC : SecondCountableTopology M] : SigmaCompactSpace M :=
  DifferentialGeometry.Topology.Manifold.sigmaCompactSpace_of_chartedSpace (𝓡 3)

section Isometry
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]

private theorem restrict_jet_normSq0S_metricRm04
    (g : SmoothRiemannianMetric (𝓡 3) M) (U : Opens M) (j : ℕ) (x : U) :
    Real.sqrt (normSq0S (g.restrictOpen U) x (4 + j)
      (iterCov (g.restrictOpen U) 4 (metricRm04 (g.restrictOpen U)) j x)) =
    Real.sqrt (normSq0S g (x : M) (4 + j) (iterCov g 4 (metricRm04 g) j (x : M))) := by
  have hr : metricRm04 (g.restrictOpen U) = restrictOpen0S 4 (V := U) (metricRm04 g) := by
    apply DFunLike.ext
    intro q
    apply TensorField.tensor0SSpace_ext (I := 𝓡 3) 4 q
    intro w
    have ht := metricRm04StandardAt_restrictOpen g U q (w 0) (w 1) (w 2) (w 3)
    simp only [mfderiv_subtype_val_apply] at ht
    have hw : vec4 (w 0) (w 1) (w 2) (w 3) = w := by
      funext i
      fin_cases i <;> rfl
    change metricRm04 (g.restrictOpen U) q (vec4 (w 0) (w 1) (w 2) (w 3)) =
      metricRm04 g (q : M) (vec4 (w 0) (w 1) (w 2) (w 3)) at ht
    rw [hw] at ht
    exact ht
  rw [hr, DifferentialGeometry.Geometry.Metric.Tensor.iter_cov_restrict_open,
    TensorInner.Tensor0S.normSq0S_restrictOpen_apply]
  rfl

private theorem curvature_jets_of_injective_local_isometry_of_sigmaCompact
    {M N : Type*} [TopologicalSpace M] [ChartedSpace RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    [hSigma : SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 3) M) (h : SmoothRiemannianMetric (𝓡 3) N)
    (f : M → N) (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (hmetric : ∀ (x : M) (v w : TangentSpace (𝓡 3) x),
      g.inner x v w = h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w))
    (j : ℕ) (x : M) :
    Real.sqrt (normSq0S g x (4 + j) (iterCov g 4 (metricRm04 g) j x)) =
      Real.sqrt (normSq0S h (f x) (4 + j) (iterCov h 4 (metricRm04 h) j (f x))) :=
  curvature_jets_of_injective_local_isometry g h f hf hinj hmetric j x

private theorem actual_isometry_curvature_jets
    (g : SmoothRiemannianMetric (𝓡 3) M) (h : SmoothRiemannianMetric (𝓡 3) N)
    (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hmetric : ∀ (y : M) (v w : TangentSpace (𝓡 3) y),
      g.inner y v w = h.inner (D y) (mfderiv (𝓡 3) (𝓡 3) D y v) (mfderiv (𝓡 3) (𝓡 3) D y w))
    (j : ℕ) (x : M) :
    Real.sqrt (normSq0S g x (4 + j) (iterCov g 4 (metricRm04 g) j x)) =
      Real.sqrt (normSq0S h (D x) (4 + j) (iterCov h 4 (metricRm04 h) j (D x))) ∧
      metricScalarAt g x = metricScalarAt h (D x) := by
  let U : Opens M := ⟨(chartAt RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 x).source, (chartAt RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 x).open_source⟩
  have hxU : x ∈ U := mem_chart_source RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 x
  have hSC : SecondCountableTopology U := (chartAt RicciFlow.Surgery.StandardCap.InsertionQuotient.E3 x).secondCountableTopology_source
  have hSigma : SigmaCompactSpace U := sigmaCompactSpace_of_secondCountable (hSC := hSC)
  have hlocal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun y : U => D (y : M)) :=
    DifferentialGeometry.isLocalDiffeomorph_comp D.isLocalDiffeomorph
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val U)
  have hmf (y : U) (v : TangentSpace (𝓡 3) y) :
      mfderiv (𝓡 3) (𝓡 3) ((D : M → N) ∘ (Subtype.val : U → M)) y v =
        mfderiv (𝓡 3) (𝓡 3) (D : M → N) (y : M) v := by
    rw [mfderiv_comp (f := (Subtype.val : U → M)) (g := (D : M → N)) y
      (D.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓡 3) (n := ∞) (U := U)).mdifferentiableAt (by simp))]
    rw [ContinuousLinearMap.comp_apply, DifferentialGeometry.mfderiv_subtype_val_apply]
  have hmetricU : ∀ (y : U) (v w : TangentSpace (𝓡 3) y),
      (g.restrictOpen U).inner y v w =
        h.inner (D (y : M)) (mfderiv (𝓡 3) (𝓡 3) (fun y : U => D (y : M)) y v)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : U => D (y : M)) y w) := by
    intro y v w
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    change g.inner (y : M) v w =
      h.inner (D (y : M))
        (mfderiv (𝓡 3) (𝓡 3) ((D : M → N) ∘ (Subtype.val : U → M)) y v)
        (mfderiv (𝓡 3) (𝓡 3) ((D : M → N) ∘ (Subtype.val : U → M)) y w)
    rw [hmf y v, hmf y w]
    exact hmetric (y : M) v w
  have hinj : Function.Injective (fun y : U => D (y : M)) := fun a b hab => Subtype.ext (D.injective hab)
  have hjet := curvature_jets_of_injective_local_isometry_of_sigmaCompact
    (hSigma := hSigma) (g.restrictOpen U) h (fun y : U => D (y : M)) hlocal hinj hmetricU j
    ⟨x, hxU⟩
  have hcurv : Real.sqrt (normSq0S g x (4 + j) (iterCov g 4 (metricRm04 g) j x)) =
      Real.sqrt (normSq0S h (D x) (4 + j) (iterCov h 4 (metricRm04 h) j (D x))) := by
    simpa only [restrict_jet_normSq0S_metricRm04 g U j ⟨x, hxU⟩] using hjet
  refine ⟨hcurv, ?_⟩
  have hg : g = DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric h D := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
    exact hmetric y v w
  rw [hg]
  exact metricScalarAt_pullback h D x
end Isometry

attribute [local instance] RicciFlow.Surgery.StandardCap.InsertionQuotient.quotientChartedSpace RicciFlow.Surgery.StandardCap.InsertionQuotient.quotientIsManifold

theorem exists_normalizedDatum_positiveSideInsertionMetric_cap_derivative_bounds :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧ ∀ (A : ℝ) (hA : 0 < A) (m : ℕ),
      ∃ δ₀ > 0, δ₀ < 1 / 2 ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
        ∃ hAB : 2 * A < δ⁻¹, ∀ k : ℕ, m + 2 ≤ k →
          ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
            [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
            [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
            [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
            ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k),
              let hB := inv_pos.mpr d.precision_pos
              letI := radialCapAttachmentChartedSpace transitionEnd_pos hB
              ∀ q : RicciFlow.Surgery.StandardCap.InsertionQuotient hB,
                q ∈ range (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB)) →
                let Q := metricScalarAt g x₀
                let G := d.positiveSideInsertionMetric hA hAB
                (∀ j ≤ m, Real.sqrt (normSq0S G q (4 + j) (iterCov G 4 (metricRm04 G) j q)) ≤
                  C j * Q ^ (1 + (j : ℝ) / 2)) ∧ |metricScalarAt G q| ≤ C 0 * Q := by
  obtain ⟨C, hC, hb⟩ := exists_normalizedDatum_physicalInsertedMetric_cap_derivative_bounds
  refine ⟨C, hC, ?_⟩
  intro A hA m
  obtain ⟨δ₀, hδ₀, hhalf, hmod⟩ := hb A hA m
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hδle
  obtain ⟨hAB, hbound⟩ := hmod δ hδ hδle
  refine ⟨hAB, ?_⟩
  intro k hmk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  dsimp only
  intro q hq
  let D : RicciFlow.Surgery.StandardCap.InsertionQuotient (inv_pos.mpr d.precision_pos) ≃ₘ⟮𝓡 3, 𝓡 3⟯ insertionBall δ⁻¹ :=
    radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)
  have hx : ‖(D q : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3)‖ ≤ transitionEnd := by
    obtain ⟨x, rfl⟩ := hq
    rw [show (D (adjunctionCell (radialCapBoundary transitionEnd_pos)
      (retainedBoundary (inv_pos.mpr d.precision_pos)) x) : RicciFlow.Surgery.StandardCap.InsertionQuotient.E3) = x.val from
        radialCapAttachmentHomeomorph_cap transitionEnd_pos (inv_pos.mpr d.precision_pos) x]
    exact x.property
  obtain ⟨hj, hs⟩ := hbound k hmk g x₀ d (D q) hx
  let out := d.positiveSideCollapseMetric hA hAB
  have hmetric (y : RicciFlow.Surgery.StandardCap.InsertionQuotient (inv_pos.mpr d.precision_pos))
      (v w : TangentSpace (𝓡 3) y) :
      (d.positiveSideInsertionMetric hA hAB).inner y v w =
        out.inner (D y) (mfderiv (𝓡 3) (𝓡 3) D y v) (mfderiv (𝓡 3) (𝓡 3) D y w) := by
    rw [d.positiveSideInsertionMetric_eq_pullback_collapseMetric]
    erw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  constructor
  · intro j hjm
    have hn := actual_isometry_curvature_jets (d.positiveSideInsertionMetric hA hAB) out D hmetric j q
    exact hn.1.le.trans (hj j hjm)
  · have hn := actual_isometry_curvature_jets (d.positiveSideInsertionMetric hA hAB) out D hmetric 0 q
    exact (congrArg abs hn.2).le.trans hs


theorem exists_uniform_positiveCoordinate_static_estimates :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧ ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ (hAB : 2 * A < δ⁻¹) (hfit : D + 1 ≤ transitionEnd + δ⁻¹),
          collapseTip A ∈ Ioo (-δ⁻¹) (-2 * A - transitionEnd) ∧
          ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
            [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
            [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
            [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
            ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ (m + 4)),
              let out := d.positiveSideInsertionMetric hA hAB
              metricDerivENormSupOn
                {x : RicciFlow.Surgery.StandardCap.modelWindow (D + 1) | (riemannianEDistOf metric 0 x.val).toReal < D} m
                (RicciFlow.Surgery.StandardCap.modelWindowPullback (inv_pos.mpr d.precision_pos) hfit
                  (scaleMetric (metricScalarAt g x₀) d.scalar_pos out))
                (metric.restrictOpen (RicciFlow.Surgery.StandardCap.modelWindow (D + 1))) (metric.restrictOpen (RicciFlow.Surgery.StandardCap.modelWindow (D + 1))) <
                ENNReal.ofReal ε ∧
              (∀ x, 0 < metricScalarAt out x) ∧
              (∀ a : ℝ, 0 < a →
                (∀ q : openCylinder δ⁻¹,
                  (metricScalarAt g (d.controlledMap q),
                    2 * leastCurvatureOperatorEigenvalueAt g (d.controlledMap q)
                      (metricAlgebraicCurvatureTensorAt g (d.controlledMap q))) ∈ fixedHamiltonIveyRegion a) →
                ∀ x, (metricScalarAt out x,
                  2 * leastCurvatureOperatorEigenvalueAt out x (metricAlgebraicCurvatureTensorAt out x)) ∈
                  fixedHamiltonIveyRegion a) ∧
              ∀ q : RicciFlow.Surgery.StandardCap.InsertionQuotient (inv_pos.mpr d.precision_pos),
                q ∈ range (adjunctionCell (radialCapBoundary transitionEnd_pos)
                  (retainedBoundary (inv_pos.mpr d.precision_pos))) →
                (∀ j ≤ m, Real.sqrt (normSq0S out q (4 + j) (iterCov out 4 (metricRm04 out) j q)) ≤
                  C j * (metricScalarAt g x₀) ^ (1 + (j : ℝ) / 2)) ∧
                  |metricScalarAt out q| ≤ C 0 * metricScalarAt g x₀ := by
  obtain ⟨C, hC, hder⟩ := exists_normalizedDatum_positiveSideInsertionMetric_cap_derivative_bounds
  obtain ⟨A, hA, hAsmall, δp, hδp, hδphalf, hpin⟩ :=
    exists_normalizedDatum_positiveSideInsertionMetric_pinching
  refine ⟨C, hC, A, hA, hAsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δw, hδw, _, hwin⟩ := RicciFlow.Surgery.StandardCap.exists_normalizedDatum_modelWindow_error_lt A hA D hD m ε hε
  obtain ⟨δc, hδc, _, hcurv⟩ := hder A hA m
  let δt := (2 * A + 5 * transitionEnd / 2 + 3)⁻¹
  have hδt : 0 < δt := inv_pos.mpr (by linarith [transitionEnd_pos])
  let δ₀ := min δp (min δw (min δc δt))
  have hδ₀ : 0 < δ₀ := lt_min hδp (lt_min hδw (lt_min hδc hδt))
  refine ⟨δ₀, hδ₀, (min_le_left _ _).trans_lt hδphalf, ?_⟩
  intro δ hδ hle
  have hp : δ ≤ δp := hle.trans (min_le_left _ _)
  have hw : δ ≤ δw := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc : δ ≤ δc := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht : δ ≤ δt := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hAB, hb⟩ := hpin δ hδ hp
  obtain ⟨_, hfit, hwbound⟩ := hwin δ hδ hw
  obtain ⟨_, hcbound⟩ := hcurv δ hδ hc
  refine ⟨hAB, hfit, collapseTip_mem_buffer hA hδ ht, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  obtain ⟨hR, hHI⟩ := hb (m + 4) (by omega) g x₀ d
  exact ⟨hwbound (m + 4) (by omega) g x₀ d, hR, hHI,
    hcbound (m + 4) (by omega) g x₀ d⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticThresholds
end
