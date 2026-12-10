module

public import DifferentialGeometry.Analysis.FiniteDimensional.OfFactFinrank
public import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.CompactBall
public import DifferentialGeometry.Geometry.Curvature.RoundCylinder
public import DifferentialGeometry.Geometry.Metric.CylinderRotation
public import DifferentialGeometry.Geometry.Metric.Product.Completeness
public import DifferentialGeometry.Geometry.Metric.Pullback.Completeness
public import DifferentialGeometry.Geometry.Measure.Isometry

@[expose] public section

noncomputable section

open Set Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
private local instance : MeasurableSpace (Metric.sphere (0 : E) 1 × ℝ) := borel _
private local instance : BorelSpace (Metric.sphere (0 : E) 1 × ℝ) := ⟨rfl⟩

omit [FiniteDimensional ℝ E] in
private theorem roundCylinder_ball_isOpen (p : Metric.sphere (0 : E) 1 × ℝ) (r : ℝ) :
    IsOpen (riemannianBallOf (roundCylinderMetric (E := E) (n := n)) p r) :=
  isOpen_lt (by
    unfold riemannianEDistOf
    exact Comparison.Distance.continuous_riemannianEDist _ p) continuous_const

theorem riemannianVolumeMeasure_roundCylinder_ball_eq
    (p q : Metric.sphere (0 : E) 1 × ℝ) (r : ℝ) :
    riemannianVolumeMeasure ((𝓡 n).prod 𝓘(ℝ)) (Metric.sphere (0 : E) 1 × ℝ)
        (roundCylinderMetric (E := E) (n := n))
        (riemannianBallOf (roundCylinderMetric (E := E) (n := n)) p r) =
      riemannianVolumeMeasure ((𝓡 n).prod 𝓘(ℝ)) (Metric.sphere (0 : E) 1 × ℝ)
        (roundCylinderMetric (E := E) (n := n))
        (riemannianBallOf (roundCylinderMetric (E := E) (n := n)) q r) := by
  let I := (𝓡 n).prod 𝓘(ℝ)
  let M := Metric.sphere (0 : E) 1 × ℝ
  let g := roundCylinderMetric (E := E) (n := n)
  let G := (E ≃ₗᵢ[ℝ] E) × Multiplicative ℝ
  let μ := riemannianVolumeMeasure I M g
  let smulFun : G → M → M :=
    fun a x => (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) a.1 x.1, a.2.toAdd + x.2)
  let action : MulAction G M :=
    { toSMul := ⟨smulFun⟩
      one_smul := by
        intro x
        change smulFun 1 x = x
        apply Prod.ext
        · apply Subtype.ext
          change (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (1 : E ≃ₗᵢ[ℝ] E) x.1 : E) = (x.1 : E)
          rw [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe]
          simp
        · change (0 : ℝ) + x.2 = x.2
          simp
      mul_smul := by
        intro a b x
        change smulFun (a * b) x = smulFun a (smulFun b x)
        apply Prod.ext
        · apply Subtype.ext
          change (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (a.1 * b.1) x.1 : E) =
            (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) a.1 (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) b.1 x.1) : E)
          simp only [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe, LinearIsometryEquiv.coe_mul, Function.comp_apply]
        · change (a.2 * b.2).toAdd + x.2 = a.2.toAdd + (b.2.toAdd + x.2)
          rw [toAdd_mul, add_assoc] }
  have hiso : ∀ a : G, ∀ y z : M,
      riemannianEDistOf g (action.smul a y) (action.smul a z) =
        riemannianEDistOf g y z := by
    intro a y z
    let Φ := roundCylinderDiffeomorph (n := n) a.1 a.2.toAdd
    have hy : action.smul a y = Φ y := by
      change (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) a.1 y.1, a.2.toAdd + y.2) = Φ y
      rw [roundCylinderDiffeomorph_apply]
    have hz : action.smul a z = Φ z := by
      change (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) a.1 z.1, a.2.toAdd + z.2) = Φ z
      rw [roundCylinderDiffeomorph_apply]
    rw [hy, hz]
    have h := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_edist (I := I) (M := M) g Φ y z
    rw [pullback_roundCylinderMetric_roundCylinderDiffeomorph] at h
    exact h.symm
  have hvol : ∀ a : G, MeasurePreserving (fun y : M => action.smul a y) μ μ := by
    intro a
    let Φ := roundCylinderDiffeomorph (n := n) a.1 a.2.toAdd
    have hfun : (fun y : M => action.smul a y) = ⇑Φ := by
      funext y
      change (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) a.1 y.1, a.2.toAdd + y.2) = Φ y
      rw [roundCylinderDiffeomorph_apply]
    rw [hfun]
    exact measurePreserving_diffeomorph_of_riemannian_distance_eq g g Φ (fun y z => by
      have h := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_edist (I := I) (M := M) g Φ y z
      rw [pullback_roundCylinderMetric_roundCylinderDiffeomorph] at h
      exact h.symm)
  have htrans : ∀ x y : M, ∃ a : G, action.smul a x = y := by
    intro x y
    let e := (ℝ ∙ ((x.1 : E) - y.1))ᗮ.reflection
    refine ⟨(e, Multiplicative.ofAdd (y.2 - x.2)), ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e x.1 : E) = (y.1 : E)
      rw [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe]
      exact Submodule.reflection_sub
        ((mem_sphere_zero_iff_norm.mp x.1.property).trans
          (mem_sphere_zero_iff_norm.mp y.1.property).symm)
    · change (y.2 - x.2) + x.2 = y.2
      ring
  change μ (riemannianBallOf g p r) = μ (riemannianBallOf g q r)
  obtain ⟨a, ha⟩ := htrans p q
  obtain ⟨b, hb⟩ := htrans q p
  have hpreA : (fun y : M => action.smul a y) ⁻¹' riemannianBallOf g q r =
      riemannianBallOf g p r := by
    ext y
    change riemannianEDistOf g q (action.smul a y) < ENNReal.ofReal r ↔
      riemannianEDistOf g p y < ENNReal.ofReal r
    rw [← ha, hiso a p y]
  have hpreB : (fun y : M => action.smul b y) ⁻¹' riemannianBallOf g p r =
      riemannianBallOf g q r := by
    ext y
    change riemannianEDistOf g p (action.smul b y) < ENNReal.ofReal r ↔
      riemannianEDistOf g q y < ENNReal.ofReal r
    rw [← hb, hiso b q y]
  apply le_antisymm
  · rw [← hpreA]
    exact MeasurePreserving.measure_preimage_le (hvol a) _
  · rw [← hpreB]
    exact MeasurePreserving.measure_preimage_le (hvol b) _

theorem exists_pos_le_riemannianVolumeMeasure_roundCylinder_ball
    {r : ℝ} (hr : 0 < r) :
    ∃ v : ℝ, 0 < v ∧ ∀ p : Metric.sphere (0 : E) 1 × ℝ,
      ENNReal.ofReal v ≤
        riemannianVolumeMeasure ((𝓡 n).prod 𝓘(ℝ)) (Metric.sphere (0 : E) 1 × ℝ)
          (roundCylinderMetric (E := E) (n := n))
          (riemannianBallOf (roundCylinderMetric (E := E) (n := n)) p r) := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℝ E by rw [show Module.finrank ℝ E = n + 1 from Fact.out]; omega)
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  let p : Metric.sphere (0 : E) 1 × ℝ := (⟨u, hu⟩, 0)
  let g := roundCylinderMetric (E := E) (n := n)
  let μ := riemannianVolumeMeasure ((𝓡 n).prod 𝓘(ℝ)) (Metric.sphere (0 : E) 1 × ℝ) g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hpos : 0 < μ (riemannianBallOf g p r) := by
    apply (roundCylinder_ball_isOpen p r).measure_pos μ
    refine ⟨p, ?_⟩
    change riemannianEDistOf g p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨v, _, hv, hbound⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
  refine ⟨v, ENNReal.ofReal_pos.mp hv, ?_⟩
  intro q
  exact hbound.le.trans_eq (riemannianVolumeMeasure_roundCylinder_ball_eq p q r)

end DifferentialGeometry.Geometry.Measure

namespace DifferentialGeometry.Geometry.Measure

open _root_.Bundle

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2 + 1)]

open scoped FiniteDimensional

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem roundCylinder_ball_volume_mul_cube_le
    (p : Metric.sphere (0 : E) 1 × ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    riemannianVolumeMeasure ((𝓡 2).prod 𝓘(ℝ)) (Metric.sphere (0 : E) 1 × ℝ)
        (roundCylinderMetric (E := E) (n := 2))
        (riemannianBallOf (roundCylinderMetric (E := E) (n := 2)) p 1) * ENNReal.ofReal (r ^ 3) ≤
      riemannianVolumeMeasure ((𝓡 2).prod 𝓘(ℝ)) (Metric.sphere (0 : E) 1 × ℝ)
        (roundCylinderMetric (E := E) (n := 2))
        (riemannianBallOf (roundCylinderMetric (E := E) (n := 2)) p r) := by
  let I := (𝓡 2).prod 𝓘(ℝ)
  let M := Metric.sphere (0 : E) 1 × ℝ
  let _ : IsManifold I ∞ M := inferInstance
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) := ⟨by simp⟩
  have hbound {N : Type _} [TopologicalSpace N]
      [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) N]
      [IsManifold I ∞ N] [TopologicalSpace.MetrizableSpace N] [T3Space N]
      [SecondCountableTopology N] [SigmaCompactSpace N] (g : SmoothRiemannianMetric I N) (hcomplete : RiemannianMetricComplete g)
      (hRicci : ∀ (y : N) (v : TangentSpace I y), 0 ≤ ricciTensor g y v v) (p : N) :
      riemannianVolumeMeasure I N g (riemannianBallOf g p 1) * ENNReal.ofReal (r ^ 3) ≤
        riemannianVolumeMeasure I N g (riemannianBallOf g p r) := by
    let _ : RiemannianBundle (TangentSpace I : N → Type _) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2) × ℝ)
        (TangentSpace I : N → Type _) := ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
    let _ : PseudoEMetricSpace N := PseudoEMetricSpace.ofRiemannianMetric I N
    let _ : EMetricSpace N := EMetricSpace.ofT0PseudoEMetricSpace N
    let _ : IsRiemannianManifold I N := ⟨fun _ _ => rfl⟩
    have hcompact : IsCompact (Metric.closedEBall p (ENNReal.ofReal (1 : ℝ))) := by
      have hset : Metric.closedEBall p (ENNReal.ofReal (1 : ℝ)) =
          {x : N | riemannianEDistOf (I := I) g p x ≤ ENNReal.ofReal 1} := by
        ext x
        rw [Metric.mem_closedEBall', IsRiemannianManifold.out (I := I) p x]
        rfl
      rw [hset]
      exact hcomplete.closedEBall_isCompact p 1
    have hEnorm : IsMetricNorm (I := I) g :=
      fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
    have hbg := bishop_gromov_of_isCompact_closedEBall g hEnorm p
      (q := 0) (R := 1) (s := r) le_rfl hr hr1 hcompact (by
        intro y v _
        simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, neg_zero, zero_mul]
          using hRicci y v)
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
    rw [hdim, show (3 : ℕ) - 1 = 2 by decide, hyperbolicRadialVolume_zero,
      hyperbolicRadialVolume_zero] at hbg
    simp only [Nat.cast_ofNat, show (2 : ℕ) + 1 = 3 by decide,
      show (2 : ℝ) + 1 = 3 by norm_num, one_pow] at hbg
    have hmul := mul_le_mul' hbg (le_rfl : ENNReal.ofReal (3 : ℝ) ≤ ENNReal.ofReal (3 : ℝ))
    have hcoef : ENNReal.ofReal (r ^ 3 / 3) * ENNReal.ofReal (3 : ℝ) = ENNReal.ofReal (r ^ 3) := by
      rw [← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hr.le _) (by norm_num))]
      congr 1
      exact div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)
    have hthird : ENNReal.ofReal (1 / 3 : ℝ) * ENNReal.ofReal (3 : ℝ) = 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      norm_num
    rw [mul_assoc, hcoef] at hmul
    have hrhs (v : ℝ≥0∞) : ENNReal.ofReal (1 / 3 : ℝ) * v * ENNReal.ofReal (3 : ℝ) = v := by
      calc
        _ = (ENNReal.ofReal (1 / 3 : ℝ) * ENNReal.ofReal (3 : ℝ)) * v := mul_right_comm _ _ _
        _ = v := by rw [hthird, one_mul]
    rw [hrhs] at hmul
    exact hmul
  let g : SmoothRiemannianMetric I M := roundCylinderMetric (E := E) (n := 2)
  have hmetric : g = (scaleMetric 2 (by norm_num) (Geometry.roundMetric (E := E) (n := 2))).prod
      (euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    dsimp only [g]
    rw [roundCylinderMetric, cylinderMetric_inner, SmoothRiemannianMetric.prod_inner]
    congr 1
    change v.2 * w.2 = w.2 * v.2
    exact mul_comm _ _
  have hcomplete : RiemannianMetricComplete g := by
    rw [hmetric]
    exact (RiemannianMetricComplete.of_compact _).prod euclideanMetric_complete
  have hRicci : ∀ (y : M) (v : TangentSpace I y), 0 ≤ ricciTensor g y v v := by
    intro y v
    rw [ricciTensor_roundCylinder]
    simp only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
    exact metric_inner_self_nonneg (Geometry.roundMetric (E := E) (n := 2)) y.1 v.1
  exact hbound (N := M) g hcomplete hRicci p

theorem exists_pos_mul_cube_le_riemannianVolumeMeasure_roundCylinder_ball :
    ∃ ν : ℝ, 0 < ν ∧ ∀ p : Metric.sphere (0 : E) 1 × ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (ν * r ^ 3) ≤
        riemannianVolumeMeasure ((𝓡 2).prod 𝓘(ℝ)) (Metric.sphere (0 : E) 1 × ℝ)
          (roundCylinderMetric (E := E) (n := 2))
          (riemannianBallOf (roundCylinderMetric (E := E) (n := 2)) p r) := by
  obtain ⟨ν, hν, hvol⟩ := exists_pos_le_riemannianVolumeMeasure_roundCylinder_ball
    (E := E) (n := 2) (by norm_num : (0 : ℝ) < 1)
  refine ⟨ν, hν, fun p r hr hr1 => ?_⟩
  rw [ENNReal.ofReal_mul hν.le]
  exact (mul_le_mul' (hvol p) le_rfl).trans (roundCylinder_ball_volume_mul_cube_le p hr hr1)

end DifferentialGeometry.Geometry.Measure
