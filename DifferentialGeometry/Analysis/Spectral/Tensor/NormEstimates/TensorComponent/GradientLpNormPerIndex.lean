import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.Gradient.PartitionOfUnityWeightedBound
import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.GradientL2Atoms.Basic
import DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj.ChartTwistIdentity
import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.ChartTwistBound
import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.Gradient.ChartBound
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart.GradientProduct
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

open DifferentialGeometry.TensorMetric
  (tensorInnerPointwise
    tensorInnerPointwise_nonneg)

open DifferentialGeometry.Analysis.Sobolev.HebeyBlock
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance tensorRSRiemannianNormedAddCommGroup
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h_sum_nn : 0 ≤ a + b := add_nonneg ha hb
  have h_sa_nn : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have h_sb_nn : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
  have h_sum_sq_nn : 0 ≤ Real.sqrt a + Real.sqrt b := add_nonneg h_sa_nn h_sb_nn
  have h_lhs_sq : Real.sqrt (a + b) ^ 2 = a + b := Real.sq_sqrt h_sum_nn
  have h_rhs_sq : (Real.sqrt a + Real.sqrt b) ^ 2 =
      a + b + 2 * (Real.sqrt a * Real.sqrt b) := by
    rw [add_pow_two, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
  have h_cross_nn : 0 ≤ 2 * (Real.sqrt a * Real.sqrt b) := by positivity
  have h_sq_le : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [h_lhs_sq, h_rhs_sq]; linarith
  exact (abs_le_of_sq_le_sq' h_sq_le h_sum_sq_nn).2

lemma sqrt_add3_le_sum {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  have h_ab_nn : 0 ≤ a + b := add_nonneg ha hb
  have h_step1 : Real.sqrt (a + b + c) ≤ Real.sqrt (a + b) + Real.sqrt c :=
    sqrt_add_le_sqrt_add_sqrt h_ab_nn hc
  have h_step2 : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
    sqrt_add_le_sqrt_add_sqrt ha hb
  linarith

lemma coe_nnnorm_eq_ofReal_norm {X : Type*} [SeminormedAddCommGroup X]
    (x : X) :
    (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖x‖ := by
  rw [show ((‖x‖₊ : ℝ≥0∞)) = ‖x‖ₑ from (enorm_eq_nnnorm x).symm,
    ← ofReal_norm x]

lemma sum_norm_sq_le_card_mul_sum_norm_sq
    {ι : Type*} {X : Type*} [SeminormedAddCommGroup X]
    (s : Finset ι) (x : ι → X) :
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 := by
  classical
  have h_tri : ‖∑ i ∈ s, x i‖ ≤ ∑ i ∈ s, ‖x i‖ := norm_sum_le _ _
  have h_lhs_nn : 0 ≤ ‖∑ i ∈ s, x i‖ := norm_nonneg _
  have h_rhs_nn : 0 ≤ ∑ i ∈ s, ‖x i‖ :=
    Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have h_sq_tri : ‖∑ i ∈ s, x i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖) ^ 2 := by
    have := mul_self_le_mul_self h_lhs_nn h_tri
    rw [← sq, ← sq] at this
    exact this
  have h_pmi : (∑ i ∈ s, ‖x i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  exact h_sq_tri.trans h_pmi

lemma norm_sq_neg_sum_add_sum_le_two_mul
    {r' s' : ℕ} {X : Type*} [SeminormedAddCommGroup X]
    (x : Fin r' → X) (y : Fin s' → X) :
    ‖- (∑ i : Fin r', x i) + (∑ l : Fin s', y l)‖ ^ 2 ≤
      2 * (‖∑ i : Fin r', x i‖ ^ 2 + ‖∑ l : Fin s', y l‖ ^ 2) := by
  classical
  set u : X := ∑ i : Fin r', x i with hu_def
  set v : X := ∑ l : Fin s', y l with hv_def
  have h_tri : ‖- u + v‖ ≤ ‖u‖ + ‖v‖ := by
    calc ‖- u + v‖ ≤ ‖- u‖ + ‖v‖ := norm_add_le _ _
      _ = ‖u‖ + ‖v‖ := by rw [norm_neg]
  have h_lhs_nn : 0 ≤ ‖- u + v‖ := norm_nonneg _
  have h_rhs_nn : 0 ≤ ‖u‖ + ‖v‖ := by positivity
  have h_sq : ‖- u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
    have := mul_self_le_mul_self h_lhs_nn h_tri
    rw [← sq, ← sq] at this
    exact this
  have h_abc : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h_id : (‖u‖ + ‖v‖) ^ 2 + (‖u‖ - ‖v‖) ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      ring
    have h_diff_nn : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
    linarith
  exact h_sq.trans h_abc

lemma sqrt_sum_le_sum_sqrt_fin {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ k, 0 ≤ a k) :
    Real.sqrt (∑ k : Fin n, a k) ≤ ∑ k : Fin n, Real.sqrt (a k) := by
  classical
  suffices h : ∀ (s : Finset (Fin n)),
      Real.sqrt (∑ k ∈ s, a k) ≤ ∑ k ∈ s, Real.sqrt (a k) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert k₀ s' hk_notin ih =>
      rw [Finset.sum_insert hk_notin, Finset.sum_insert hk_notin]
      have h_a_nn : 0 ≤ a k₀ := ha k₀
      have h_sum_nn : 0 ≤ ∑ k ∈ s', a k :=
        Finset.sum_nonneg (fun k _ => ha k)
      have h_sqrt_add :=
        sqrt_add_le_sqrt_add_sqrt h_a_nn h_sum_nn
      have h_sqrt_ind : Real.sqrt (∑ k ∈ s', a k) ≤ ∑ k ∈ s', Real.sqrt (a k) := ih
      linarith

private lemma norm_sq_map_neg_sum_add_sum_le
    {r' s' : ℕ} {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (F : X → Y) (C M t : ℝ)
    (hF : ∀ x, ‖F x‖ ≤ C * ‖x‖)
    (a : Fin r' → X) (c : Fin s' → X)
    (ha : ∀ i, ‖a i‖ ≤ M * t) (hc : ∀ l, ‖c l‖ ≤ M * t) :
    ‖F (- (∑ i : Fin r', a i) + (∑ l : Fin s', c l))‖ ^ 2 ≤
      C ^ 2 * (2 * ((r' : ℝ) + (s' : ℝ))) * ((r' : ℝ) + (s' : ℝ)) *
        M ^ 2 * t ^ 2 := by
  classical
  set u : X := - (∑ i : Fin r', a i) + (∑ l : Fin s', c l) with hu_def
  have hFu_sq : ‖F u‖ ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2 := by
    calc
      ‖F u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        simpa only [pow_two] using
          mul_self_le_mul_self (norm_nonneg (F u)) (hF u)
      _ = C ^ 2 * ‖u‖ ^ 2 := mul_pow C ‖u‖ 2
  have hu_split : ‖u‖ ^ 2 ≤
      2 * (‖∑ i : Fin r', a i‖ ^ 2 + ‖∑ l : Fin s', c l‖ ^ 2) := by
    simpa [hu_def] using norm_sq_neg_sum_add_sum_le_two_mul a c
  have ha_sum : ‖∑ i : Fin r', a i‖ ^ 2 ≤
      (r' : ℝ) * ∑ i : Fin r', ‖a i‖ ^ 2 := by
    simpa using sum_norm_sq_le_card_mul_sum_norm_sq
      (s := (Finset.univ : Finset (Fin r'))) a
  have hc_sum : ‖∑ l : Fin s', c l‖ ^ 2 ≤
      (s' : ℝ) * ∑ l : Fin s', ‖c l‖ ^ 2 := by
    simpa using sum_norm_sq_le_card_mul_sum_norm_sq
      (s := (Finset.univ : Finset (Fin s'))) c
  have ha_each : ∀ i, ‖a i‖ ^ 2 ≤ M ^ 2 * t ^ 2 := by
    intro i
    calc
      ‖a i‖ ^ 2 ≤ (M * t) ^ 2 := by
        simpa only [pow_two] using
          mul_self_le_mul_self (norm_nonneg (a i)) (ha i)
      _ = M ^ 2 * t ^ 2 := mul_pow M t 2
  have hc_each : ∀ l, ‖c l‖ ^ 2 ≤ M ^ 2 * t ^ 2 := by
    intro l
    calc
      ‖c l‖ ^ 2 ≤ (M * t) ^ 2 := by
        simpa only [pow_two] using
          mul_self_le_mul_self (norm_nonneg (c l)) (hc l)
      _ = M ^ 2 * t ^ 2 := mul_pow M t 2
  have ha_total : ∑ i : Fin r', ‖a i‖ ^ 2 ≤
      (r' : ℝ) * (M ^ 2 * t ^ 2) := by
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r')))
      (fun i _ => ha_each i)
    simpa using hle
  have hc_total : ∑ l : Fin s', ‖c l‖ ^ 2 ≤
      (s' : ℝ) * (M ^ 2 * t ^ 2) := by
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s')))
      (fun l _ => hc_each l)
    simpa using hle
  have hMt : 0 ≤ M ^ 2 * t ^ 2 := mul_nonneg (sq_nonneg M) (sq_nonneg t)
  have hu_bound : ‖u‖ ^ 2 ≤
      2 * ((r' : ℝ) + (s' : ℝ)) * (((r' : ℝ) + (s' : ℝ)) * M ^ 2 * t ^ 2) := by
    have hr : 0 ≤ (r' : ℝ) := Nat.cast_nonneg r'
    have hs : 0 ≤ (s' : ℝ) := Nat.cast_nonneg s'
    have ha_bound := ha_sum.trans (mul_le_mul_of_nonneg_left ha_total hr)
    have hc_bound := hc_sum.trans (mul_le_mul_of_nonneg_left hc_total hs)
    have h_card_sq : (r' : ℝ) ^ 2 + (s' : ℝ) ^ 2 ≤
        ((r' : ℝ) + (s' : ℝ)) ^ 2 := by
      calc
        (r' : ℝ) ^ 2 + (s' : ℝ) ^ 2 ≤
            (r' : ℝ) ^ 2 + (s' : ℝ) ^ 2 + 2 * (r' : ℝ) * (s' : ℝ) :=
          le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hr) hs)
        _ = ((r' : ℝ) + (s' : ℝ)) ^ 2 := by ring
    calc
      ‖u‖ ^ 2 ≤ 2 * (‖∑ i : Fin r', a i‖ ^ 2 + ‖∑ l : Fin s', c l‖ ^ 2) :=
        hu_split
      _ ≤ 2 * ((r' : ℝ) * ((r' : ℝ) * (M ^ 2 * t ^ 2)) +
          (s' : ℝ) * ((s' : ℝ) * (M ^ 2 * t ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add ha_bound hc_bound) (by norm_num)
      _ = 2 * (((r' : ℝ) ^ 2 + (s' : ℝ) ^ 2) * (M ^ 2 * t ^ 2)) := by ring
      _ ≤ 2 * (((r' : ℝ) + (s' : ℝ)) ^ 2 * (M ^ 2 * t ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h_card_sq hMt) (by norm_num)
      _ = 2 * ((r' : ℝ) + (s' : ℝ)) *
          (((r' : ℝ) + (s' : ℝ)) * M ^ 2 * t ^ 2) := by ring
  calc
    ‖F (- (∑ i : Fin r', a i) + (∑ l : Fin s', c l))‖ ^ 2
        = ‖F u‖ ^ 2 := by rw [hu_def]
    _ ≤ C ^ 2 * ‖u‖ ^ 2 := hFu_sq
    _ ≤ C ^ 2 * (2 * ((r' : ℝ) + (s' : ℝ)) *
          (((r' : ℝ) + (s' : ℝ)) * M ^ 2 * t ^ 2)) :=
      mul_le_mul_of_nonneg_left hu_bound (sq_nonneg C)
    _ = C ^ 2 * (2 * ((r' : ℝ) + (s' : ℝ))) * ((r' : ℝ) + (s' : ℝ)) *
          M ^ 2 * t ^ 2 := by ring

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace
  Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem tchr_model_triv_per_direction_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : SmoothCcTensor g r s) {b : M}
    (k : Fin (Module.finrank ℝ E)) (Cto M_F : ℝ) :
    letI : Bundle.RiemannianBundle (fun y : M => TensorRSSpace r s I y) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
    letI : NormedAddCommGroup (TensorRSSpace r s I b) :=
      tensorRSRiemannianNormedAddCommGroup r s b
    (∀ X : TensorRSSpace r s I b,
        ‖(trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b X‖ ≤
          Cto * ‖X‖) →
    (∀ i : Fin r,
        ‖chartTensorRSInputSlotCorrection (I := I) r s g α
            (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i‖ ≤
          M_F * ‖T.toSection b‖) →
    (∀ l : Fin s,
        ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
            (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l‖ ≤
          M_F * ‖T.toSection b‖) →
      ‖(trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (- (∑ i : Fin r,
            chartTensorRSInputSlotCorrection (I := I) r s g α
              (fun b' => T.toSection b')
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
          + (∑ l : Fin s,
              chartTensorRSOutputSlotCorrection (I := I) r s g α
                (fun b' => T.toSection b')
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2 ≤
        Cto ^ 2 * (2 * ((r : ℝ) + (s : ℝ))) * ((r : ℝ) + (s : ℝ)) *
          M_F ^ 2 * ‖T.toSection b‖ ^ 2 := by
  classical
  let : Bundle.RiemannianBundle (fun y : M => TensorRSSpace r s I y) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
  let : NormedAddCommGroup (TensorRSSpace r s I b) :=
    tensorRSRiemannianNormedAddCommGroup r s b
  intro hCto hinput houtput
  exact norm_sq_map_neg_sum_add_sum_le
    (F := fun X =>
      (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b X)
    Cto M_F ‖T.toSection b‖ hCto
    (fun i => chartTensorRSInputSlotCorrection (I := I) r s g α
      (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
    (fun l => chartTensorRSOutputSlotCorrection (I := I) r s g α
      (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l)
    hinput houtput

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace
  Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace in
omit [CompleteSpace E] in
private theorem tchr_model_triv_sum_le_const_mul_tensorInnerPointwise_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g r s) {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        (∑ k : Fin (Module.finrank ℝ E),
            ‖(trivializationAt (TensorRSModel r s ℝ E)
                (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              (- (∑ i : Fin r,
                  chartTensorRSInputSlotCorrection (I := I) r s g α
                    (fun b' => T.toSection b')
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
                + (∑ l : Fin s,
                    chartTensorRSOutputSlotCorrection (I := I) r s g α
                      (fun b' => T.toSection b')
                      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2) ≤
          C * tensorInnerPointwise (I := I) (M := M) g r s b (T.toFun b) (T.toFun b) := by
  classical
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
  set n : ℕ := Module.finrank ℝ E with hn_def
  obtain ⟨M_F_in, hM_F_in_nn, hM_F_in_le⟩ :=
    chartTensorRSInputSlotCorrection_riemannian_norm_le_on_pouTsupport_local
      (I := I) (M := M) g r s α
  obtain ⟨M_F_out, hM_F_out_nn, hM_F_out_le⟩ :=
    chartTensorRSOutputSlotCorrection_riemannian_norm_le_on_pouTsupport_local
      (I := I) (M := M) g r s α
  set M_F : ℝ := max M_F_in M_F_out with hM_F_def
  have hM_F_nn : 0 ≤ M_F := le_max_of_le_left hM_F_in_nn
  have hK_compact : IsCompact (tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
    pouTsupport_isCompact (I := I) (M := M) α
  have hK_sub : tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆ (chartAt H α).source :=
    fun x hx => chartAtlasPOU_isSubordinate (I := I) (M := M) α hx
  obtain ⟨Cto, hCto_pos, hCto_bound⟩ :=
    tensorRSChartFiberToModel_opNorm_isBounded_on_compact
      (I := I) (M := M) g r s α hK_compact hK_sub
  have hCto_nn : 0 ≤ Cto := le_of_lt hCto_pos
  refine ⟨Cto ^ 2 * (2 * ((r : ℝ) + (s : ℝ))) * (n : ℝ) *
      ((r : ℝ) + (s : ℝ)) * M_F ^ 2, by positivity, ?_⟩
  intro T b hb
  let tensorNorm : NormedAddCommGroup (TensorRSSpace r s I b) :=
    tensorRSRiemannianNormedAddCommGroup r s b
  have h_sec_iso : ‖T.toSection b‖ ^ 2 =
      tensorInnerPointwise (I := I) (M := M) g r s b (T.toFun b) (T.toFun b) := by
    have h_inner : (⟪T.toSection b, T.toSection b⟫_ℝ : ℝ) =
        tensorInnerPointwise (I := I) (M := M) g r s b (T.toFun b) (T.toFun b) := by
      change DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g r s b (T.toSection b) (T.toSection b) = _
      rw [DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM_apply]
      rfl
    rw [← h_inner, real_inner_self_eq_norm_sq]
  have h_per_k : ∀ k : Fin n,
      ‖(trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (- (∑ i : Fin r,
            chartTensorRSInputSlotCorrection (I := I) r s g α
              (fun b' => T.toSection b')
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
          + (∑ l : Fin s,
              chartTensorRSOutputSlotCorrection (I := I) r s g α
                (fun b' => T.toSection b')
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2 ≤
        Cto ^ 2 * (2 * ((r : ℝ) + (s : ℝ))) * ((r : ℝ) + (s : ℝ)) *
          M_F ^ 2 * ‖T.toSection b‖ ^ 2 := by
    intro k
    apply tchr_model_triv_per_direction_le (I := I) (M := M) g r s α T k Cto M_F
    · exact hCto_bound b hb
    · intro i
      exact (hM_F_in_le (fun b' => T.toSection b') (b := b) hb k i).trans
        (mul_le_mul_of_nonneg_right (le_max_left M_F_in M_F_out)
          (norm_nonneg (T.toSection b)))
    · intro l
      exact (hM_F_out_le (fun b' => T.toSection b') (b := b) hb k l).trans
        (mul_le_mul_of_nonneg_right (le_max_right M_F_in M_F_out)
          (norm_nonneg (T.toSection b)))
  calc (∑ k : Fin n,
          ‖(trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            (- (∑ i : Fin r,
                chartTensorRSInputSlotCorrection (I := I) r s g α
                  (fun b' => T.toSection b')
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
              + (∑ l : Fin s,
                  chartTensorRSOutputSlotCorrection (I := I) r s g α
                    (fun b' => T.toSection b')
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2)
      ≤ ∑ _k : Fin n,
          (Cto ^ 2 * (2 * ((r : ℝ) + (s : ℝ))) * ((r : ℝ) + (s : ℝ)) *
            M_F ^ 2 * ‖T.toSection b‖ ^ 2) :=
        Finset.sum_le_sum (fun k _ => h_per_k k)
    _ = Cto ^ 2 * (2 * ((r : ℝ) + (s : ℝ))) * (n : ℝ) * ((r : ℝ) + (s : ℝ)) *
          M_F ^ 2 * ‖T.toSection b‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = Cto ^ 2 * (2 * ((r : ℝ) + (s : ℝ))) * (n : ℝ) * ((r : ℝ) + (s : ℝ)) *
          M_F ^ 2 *
          tensorInnerPointwise (I := I) (M := M) g r s b (T.toFun b) (T.toFun b) := by
        rw [h_sec_iso]

private lemma lintegral_ofReal_mul_sq_le_of_eLpNorm_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ)
    (A D N : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hle : eLpNorm f 2 μ ≤ ENNReal.ofReal D * ENNReal.ofReal N) :
    ∫⁻ x, ENNReal.ofReal (A * (f x) ^ 2) ∂μ ≤
      ENNReal.ofReal (A * D ^ 2 * N ^ 2) := by
  have hf : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  have h_lint : ∫⁻ x, (‖f x‖ₑ : ℝ≥0∞) ^ 2 ∂μ ≤
      ENNReal.ofReal (D ^ 2 * N ^ 2) := by
    rw [← DifferentialGeometry.Analysis.Integration.eLpNorm_two_sq_eq_lintegral_enorm_sq
      f hf]
    have hpow := pow_le_pow_left' hle 2
    rwa [mul_pow, ← ENNReal.ofReal_pow hD, ← ENNReal.ofReal_pow hN,
      ← ENNReal.ofReal_mul (sq_nonneg D)] at hpow
  have h_fun : (fun x => ENNReal.ofReal (A * (f x) ^ 2)) =
      (fun x => ENNReal.ofReal A * (‖f x‖ₑ : ℝ≥0∞) ^ 2) := by
    funext x
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      sq_abs, ENNReal.ofReal_mul hA]
  rw [h_fun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal A * (∫⁻ x, (‖f x‖ₑ : ℝ≥0∞) ^ 2 ∂μ)
      ≤ ENNReal.ofReal A * ENNReal.ofReal (D ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_left h_lint zero_le
    _ = ENNReal.ofReal (A * (D ^ 2 * N ^ 2)) := (ENNReal.ofReal_mul hA).symm
    _ = ENNReal.ofReal (A * D ^ 2 * N ^ 2) := by congr 1; ring

private lemma eLpNorm_sqrt_sq_le_of_three_atoms
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (t f h q : X → ℝ)
    (A B C D F N : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hF : 0 ≤ F) (hN : 0 ≤ N)
    (ht : ∀ x, 0 ≤ t x)
    (htae : AEStronglyMeasurable (fun x => Real.sqrt (t x)) μ)
    (hfbound : eLpNorm f 2 μ ≤ ENNReal.ofReal D * ENNReal.ofReal N)
    (hhbound : eLpNorm h 2 μ ≤ ENNReal.ofReal F * ENNReal.ofReal N)
    (hqint : Integrable q μ) (hqnn : ∀ x, 0 ≤ q x)
    (hqle : ∫ x, q x ∂μ ≤ N ^ 2)
    (hpt : ∀ x, t x ≤ A * (f x) ^ 2 + B * (h x) ^ 2 + C * q x) :
    (eLpNorm (fun x => Real.sqrt (t x)) 2 μ) ^ 2 ≤
      ENNReal.ofReal ((A * D ^ 2 + B * F ^ 2 + C) * N ^ 2) := by
  have hf : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (hfbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  have hh : AEStronglyMeasurable h μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (hhbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  let f1 : X → ℝ≥0∞ := fun x => ENNReal.ofReal (A * (f x) ^ 2)
  let f2 : X → ℝ≥0∞ := fun x => ENNReal.ofReal (B * (h x) ^ 2)
  let f3 : X → ℝ≥0∞ := fun x => ENNReal.ofReal (C * q x)
  have hf1 : AEMeasurable f1 μ :=
    (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
      (((continuous_pow 2).comp_aestronglyMeasurable hf).const_mul A)).aemeasurable
  have hf2 : AEMeasurable f2 μ :=
    (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
      (((continuous_pow 2).comp_aestronglyMeasurable hh).const_mul B)).aemeasurable
  have hptenn : ∀ x, (‖Real.sqrt (t x)‖ₑ : ℝ≥0∞) ^ 2 ≤
      f1 x + f2 x + f3 x := by
    intro x
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      sq_abs, Real.sq_sqrt (ht x)]
    have h1 : 0 ≤ A * (f x) ^ 2 := mul_nonneg hA (sq_nonneg _)
    have h2 : 0 ≤ B * (h x) ^ 2 := mul_nonneg hB (sq_nonneg _)
    have h3 : 0 ≤ C * q x := mul_nonneg hC (hqnn x)
    change ENNReal.ofReal (t x) ≤ ENNReal.ofReal (A * (f x) ^ 2) +
      ENNReal.ofReal (B * (h x) ^ 2) + ENNReal.ofReal (C * q x)
    rw [← ENNReal.ofReal_add h1 h2,
      ← ENNReal.ofReal_add (add_nonneg h1 h2) h3]
    exact ENNReal.ofReal_le_ofReal (hpt x)
  have h1int : ∫⁻ x, f1 x ∂μ ≤ ENNReal.ofReal (A * D ^ 2 * N ^ 2) :=
    lintegral_ofReal_mul_sq_le_of_eLpNorm_le μ f A D N hA hD hN hfbound
  have h2int : ∫⁻ x, f2 x ∂μ ≤ ENNReal.ofReal (B * F ^ 2 * N ^ 2) :=
    lintegral_ofReal_mul_sq_le_of_eLpNorm_le μ h B F N hB hF hN hhbound
  have h3int : ∫⁻ x, f3 x ∂μ ≤ ENNReal.ofReal (C * N ^ 2) := by
    have hCqint : Integrable (fun x => C * q x) μ := hqint.const_mul C
    have hCqnn : 0 ≤ᵐ[μ] (fun x => C * q x) :=
      Filter.Eventually.of_forall (fun x => mul_nonneg hC (hqnn x))
    change (∫⁻ x, ENNReal.ofReal (C * q x) ∂μ) ≤ _
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hCqint hCqnn,
      integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hqle hC)
  rw [DifferentialGeometry.Analysis.Integration.eLpNorm_two_sq_eq_lintegral_enorm_sq
    _ htae]
  calc (∫⁻ x, (‖Real.sqrt (t x)‖ₑ : ℝ≥0∞) ^ 2 ∂μ)
      ≤ ∫⁻ x, f1 x + f2 x + f3 x ∂μ := lintegral_mono hptenn
    _ = (∫⁻ x, f1 x ∂μ) + (∫⁻ x, f2 x ∂μ) + ∫⁻ x, f3 x ∂μ := by
      simp_rw [add_assoc]
      rw [lintegral_add_left' hf1 _, lintegral_add_left' hf2 _]
    _ ≤ ENNReal.ofReal (A * D ^ 2 * N ^ 2) + ENNReal.ofReal (B * F ^ 2 * N ^ 2) +
        ENNReal.ofReal (C * N ^ 2) := add_le_add (add_le_add h1int h2int) h3int
    _ = ENNReal.ofReal ((A * D ^ 2 + B * F ^ 2 + C) * N ^ 2) := by
      have h1 : 0 ≤ A * D ^ 2 * N ^ 2 :=
        mul_nonneg (mul_nonneg hA (sq_nonneg _)) (sq_nonneg _)
      have h2 : 0 ≤ B * F ^ 2 * N ^ 2 :=
        mul_nonneg (mul_nonneg hB (sq_nonneg _)) (sq_nonneg _)
      have h3 : 0 ≤ C * N ^ 2 := mul_nonneg hC (sq_nonneg _)
      rw [← ENNReal.ofReal_add h1 h2,
        ← ENNReal.ofReal_add (add_nonneg h1 h2) h3]
      congr 1
      ring

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace
  Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace in
omit [CompleteSpace E] in
theorem exists_eLpNorm_sqrt_g_inner_gradFun_tensorChartComponentScalar_le_const_mul_h1Norm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensorH1 g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm (fun b : M => Real.sqrt
            (g.inner b
              (gradFun (I := I) g
                (tensorChartComponentScalar (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx) b)
              (gradFun (I := I) g
                (tensorChartComponentScalar (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx) b))) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  classical
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
  obtain ⟨A, B, hA_nn, hB_nn, h_G1⟩ :=
    g_inner_gradFun_le_pou_weighted_atoms_on_pouTsupport_h1
      (I := I) (M := M) g r s α
  obtain ⟨C₂, hC₂_nn, h_G2⟩ :=
    exists_eLpNorm_sq_pou_mul_sum_triv_chart_cov_le_const_mul_h1NormSq
      (I := I) (M := M) g r s α
  obtain ⟨C₄, hC₄_nn, h_G4⟩ :=
    exists_integral_indicator_tsupp_raw_sq_le_const_mul_h1NormSq
      (I := I) (M := M) g r s α
  obtain ⟨Cchr, hCchr_nn, h_Tchr_TIP⟩ :=
    tchr_model_triv_sum_le_const_mul_tensorInnerPointwise_on_pouTsupport
      (I := I) (M := M) g r s α
  let C₃ : ℝ := B * Cchr
  have hC₃_nn : 0 ≤ C₃ := mul_nonneg hB_nn hCchr_nn
  let C_sq : ℝ := A * C₄ ^ 2 + B * C₂ ^ 2 + C₃
  have hC_sq_nn : 0 ≤ C_sq :=
    add_nonneg (add_nonneg (mul_nonneg hA_nn (sq_nonneg C₄))
      (mul_nonneg hB_nn (sq_nonneg C₂))) hC₃_nn
  let C : ℝ := Real.sqrt C_sq
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨C, hC_nn, ?_⟩
  intro S Idx Jdx
  let μ : MeasureTheory.Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let u : M → ℝ := tensorChartComponentScalar (I := I) (M := M)
      g r s S.toCcTensor α Idx Jdx
  let ρ : M → ℝ := fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x
  let Tinner : M → ℝ := fun b : M =>
      g.inner b (gradFun (I := I) g u b) (gradFun (I := I) g u b)
  let TinnerSqrt : M → ℝ := fun b : M => Real.sqrt (Tinner b)
  have hTinner_nn : ∀ b, 0 ≤ Tinner b := fun b =>
    DifferentialGeometry.metric_inner_self_nonneg (I := I) (M := M) g b _
  change eLpNorm TinnerSqrt 2 μ ≤ ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞)
  let rawZ : M → ℝ := fun b : M =>
      scalarOnE (I := I) α
        (tensorChartComponentRaw (I := I) (M := M)
          g r s S.toCcTensor α Idx Jdx) (extChartAt I α b)
  let rawInd : M → ℝ := fun b : M =>
      (tsupport ρ).indicator rawZ b
  let Tcov : M → ℝ := fun b : M => ∑ k : Fin (Module.finrank ℝ E),
      ‖(trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (chartTensorRSCovariantDerivative (I := I) r s g α
          (fun b' => S.toCcTensor.toSection b')
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b)‖ ^ 2
  let Tchr : M → ℝ := fun b : M => ∑ k : Fin (Module.finrank ℝ E),
      ‖(trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (- (∑ i : Fin r,
            chartTensorRSInputSlotCorrection (I := I) r s g α
              (fun b' => S.toCcTensor.toSection b')
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
          + (∑ l : Fin s,
              chartTensorRSOutputSlotCorrection (I := I) r s g α
                (fun b' => S.toCcTensor.toSection b')
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2
  have hρ_nn : ∀ b, 0 ≤ ρ b := fun b => (chartAtlasPOU I M).nonneg α b
  have hTcov_nn : ∀ b, 0 ≤ Tcov b := fun b =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hTchr_nn : ∀ b, 0 ≤ Tchr b := fun b =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h_ptbound : ∀ b : M, Tinner b ≤
      A * (rawInd b) ^ 2 + B * (ρ b) ^ 2 * Tcov b + B * (ρ b) ^ 2 * Tchr b := by
    intro b
    by_cases hb : b ∈ tsupport ρ
    · have h_G1_b := h_G1 S Idx Jdx b hb
      have h_G1' : Tinner b ≤
          A * rawZ b ^ 2 + B * (ρ b) ^ 2 * (Tcov b + Tchr b) := h_G1_b
      have h_rawInd_eq : rawInd b = rawZ b := by
        change (tsupport ρ).indicator rawZ b = rawZ b
        exact Set.indicator_of_mem hb _
      calc Tinner b
          ≤ A * rawZ b ^ 2 + B * (ρ b) ^ 2 * (Tcov b + Tchr b) := h_G1'
        _ = A * rawInd b ^ 2 + B * (ρ b) ^ 2 * Tcov b + B * (ρ b) ^ 2 * Tchr b := by
            rw [h_rawInd_eq, mul_add, add_assoc]
    · have h_sqrt_zero :
          Real.sqrt (g.inner b
            (gradFun (I := I) g
              (tensorChartComponentScalar (I := I) (M := M)
                g r s S.toCcTensor α Idx Jdx) b)
            (gradFun (I := I) g
              (tensorChartComponentScalar (I := I) (M := M)
                g r s S.toCcTensor α Idx Jdx) b)) = 0 :=
        sqrt_g_inner_gradFun_tensorChartComponentScalar_eq_zero_outside_pouTsupport
          (I := I) (M := M) g r s S.toCcTensor α Idx Jdx hb
      have h_Tinner_zero : Tinner b = 0 :=
        (Real.sqrt_eq_zero (hTinner_nn b)).mp h_sqrt_zero
      rw [h_Tinner_zero]
      have h_rawInd_zero : rawInd b = 0 := by
        change (tsupport ρ).indicator rawZ b = 0
        exact Set.indicator_of_notMem hb _
      have h_ρ_zero : ρ b = 0 := by
        by_contra hne; exact hb (subset_tsupport _ hne)
      rw [h_rawInd_zero, h_ρ_zero]; simp
  let h2 : M → ℝ := fun b => ρ b * Real.sqrt (Tcov b)
  have hh2_sq : ∀ b, (ρ b) ^ 2 * Tcov b = (h2 b) ^ 2 := by
    intro b
    change (ρ b) ^ 2 * Tcov b = (ρ b * Real.sqrt (Tcov b)) ^ 2
    rw [mul_pow, Real.sq_sqrt (hTcov_nn b)]
  let TIP : M → ℝ := fun b =>
    tensorInnerPointwise (I := I) (M := M) g r s b
      (S.toCcTensor.toFun b) (S.toCcTensor.toFun b)
  have hTIP_nn : ∀ b, 0 ≤ TIP b := fun b =>
    tensorInnerPointwise_nonneg (I := I) (M := M) g r s b _
  have h_Tchr_part : ∀ b, B * (ρ b) ^ 2 * Tchr b ≤ C₃ * TIP b := by
    intro b
    by_cases hb : b ∈ tsupport ρ
    · have h_rho_le_one : ρ b ≤ 1 := (chartAtlasPOU I M).le_one α b
      have h_rho_sq_le_one : (ρ b) ^ 2 ≤ 1 := by
        rw [sq]
        simpa only [one_mul] using
          mul_le_mul h_rho_le_one h_rho_le_one (hρ_nn b) zero_le_one
      have h_Tchr_TIP_b : Tchr b ≤ Cchr * TIP b := h_Tchr_TIP S.toCcTensor hb
      have h_B_rho_sq_le : B * (ρ b) ^ 2 ≤ B := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h_rho_sq_le_one hB_nn
      calc B * (ρ b) ^ 2 * Tchr b
          ≤ B * Tchr b := mul_le_mul_of_nonneg_right h_B_rho_sq_le (hTchr_nn b)
        _ ≤ B * (Cchr * TIP b) := mul_le_mul_of_nonneg_left h_Tchr_TIP_b hB_nn
        _ = C₃ * TIP b := (mul_assoc B Cchr (TIP b)).symm
    · have h_ρ_zero : ρ b = 0 := by
        by_contra hne
        exact hb (subset_tsupport _ hne)
      rw [h_ρ_zero]
      simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using
        mul_nonneg hC₃_nn (hTIP_nn b)
  have h_pt3 : ∀ b, Tinner b ≤
      A * (rawInd b) ^ 2 + B * (h2 b) ^ 2 + C₃ * TIP b := by
    intro b
    calc Tinner b
        ≤ A * (rawInd b) ^ 2 + B * (ρ b) ^ 2 * Tcov b + B * (ρ b) ^ 2 * Tchr b :=
          h_ptbound b
      _ ≤ A * (rawInd b) ^ 2 + B * (ρ b) ^ 2 * Tcov b + C₃ * TIP b :=
          add_le_add le_rfl (h_Tchr_part b)
      _ = A * (rawInd b) ^ 2 + B * (h2 b) ^ 2 + C₃ * TIP b := by
          rw [← hh2_sq]
          simp only [mul_assoc]
  have h_TIP_int : Integrable TIP μ :=
    SmoothCcTensor.integrable_inner_cross (I := I) (M := M) S.toCcTensor S.toCcTensor
  have h_int_TIP_le : ∫ b, TIP b ∂μ ≤ ‖S‖ ^ 2 := by
    have h_l2_eq : ∫ b, TIP b ∂μ = ‖S.toCcTensor‖ ^ 2 := by
      change tensorL2Inner (I := I) (M := M) g r s
        S.toCcTensor.toFun S.toCcTensor.toFun = _
      exact (SmoothCcTensor.norm_sq_eq_inner_self
        (I := I) (M := M) S.toCcTensor).symm
    rw [h_l2_eq]
    exact SmoothCcTensorH1.l2NormSq_le_h1NormSq S
  have h_G4_S : eLpNorm rawInd 2 μ ≤ ENNReal.ofReal C₄ * ENNReal.ofReal ‖S‖ := by
    rw [← coe_nnnorm_eq_ofReal_norm S]
    exact h_G4 S Idx Jdx
  have h_G2_S : eLpNorm h2 2 μ ≤ ENNReal.ofReal C₂ * ENNReal.ofReal ‖S‖ := by
    rw [← coe_nnnorm_eq_ofReal_norm S]
    exact h_G2 S
  have h_sq_bound : (eLpNorm TinnerSqrt 2 μ) ^ 2 ≤
      ENNReal.ofReal (C_sq * ‖S‖ ^ 2) := by
    exact eLpNorm_sqrt_sq_le_of_three_atoms μ Tinner rawInd h2 TIP
      A B C₃ C₄ C₂ ‖S‖ hA_nn hB_nn hC₃_nn hC₄_nn hC₂_nn (norm_nonneg S)
      hTinner_nn
      (Sobolev.EquivalenceReverse.continuous_sqrt_g_inner_gradFun_self g
        (tensorChartComponentScalar_contMDiff g r s S.toCcTensor α Idx Jdx)).aestronglyMeasurable
      h_G4_S h_G2_S h_TIP_int hTIP_nn h_int_TIP_le h_pt3
  have h_eLpNorm_le := eLpNorm_two_le_ofReal_sqrt
    (μ := μ) (f := TinnerSqrt) (mul_nonneg hC_sq_nn (sq_nonneg _)) h_sq_bound
  refine h_eLpNorm_le.trans ?_
  have hS_nn : 0 ≤ ‖S‖ := norm_nonneg _
  have h_sqrt_fact : Real.sqrt (C_sq * ‖S‖ ^ 2) = C * ‖S‖ := by
    change Real.sqrt (C_sq * ‖S‖ ^ 2) = Real.sqrt C_sq * ‖S‖
    rw [Real.sqrt_mul hC_sq_nn, pow_two, Real.sqrt_mul_self hS_nn]
  rw [h_sqrt_fact, ENNReal.ofReal_mul hC_nn,
    show ENNReal.ofReal ‖S‖ = (‖S‖₊ : ℝ≥0∞) from
      (coe_nnnorm_eq_ofReal_norm S).symm]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
