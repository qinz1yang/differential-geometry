module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.IntegratedSecondOrder
public import DifferentialGeometry.Geometry.Operator.ConnectionLaplacian.PointwiseCurvatureBound
public import DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset
public import DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.Cm
public import DifferentialGeometry.Analysis.Estimates.IteratedCovariant.Sums

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


def Order2GardingFamily (g : SmoothRiemannianMetric I M) (Cg : ℝ) : Prop :=
  0 ≤ Cg ∧ ∀ (s : ℕ) (S : SmoothCcTensor g 0 s),
    ‖covGrad (I := I) (M := M) g 0 (s + 1) (covGrad (I := I) (M := M) g 0 s S)‖ ^ 2 ≤
      Cg * (‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S‖ ^ 2 + ‖S‖ ^ 2)

def Order1ControlFamily (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (s : ℕ) (S : SmoothCcTensor g 0 s),
    ‖covGrad (I := I) (M := M) g 0 s S‖ ^ 2 ≤
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S‖ * ‖S‖

def CommutatorDefectBound (g : SmoothRiemannianMetric I M) (Cc : ℝ) : Prop :=
  0 ≤ Cc ∧ ∀ (U : SmoothCcTensor g 0 2) (p : ℕ),
    ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (2 + p)
          (iteratedCovGrad g 0 2 p U) -
        iteratedCovGrad g 0 2 p (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 U)‖ ≤
      Cc * ∑ i ∈ Finset.range (p + 2),
        ‖iteratedCovGrad g 0 2 i U‖

def CurvatureCrossTermBound (g : SmoothRiemannianMetric I M) (Ccross : ℝ) : Prop :=
  0 ≤ Ccross ∧ ∀ (s : ℕ) (S : SmoothCcTensor g 0 s),
    - Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1)
              (covGrad (I := I) (M := M) g 0 s S) -
            covGrad (I := I) (M := M) g 0 s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)).toFun
          (covGrad (I := I) (M := M) g 0 s S).toFun ≤
      Ccross *
        (Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 (s + 1)
            (covGrad (I := I) (M := M) g 0 s S).toFun ^ 2 +
          Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 s S.toFun *
            Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 (s + 1)
              (covGrad (I := I) (M := M) g 0 s S).toFun)

omit [BoundarylessManifold I M] in
theorem order2GardingFamily_of_curvatureCrossTermBound
    (g : SmoothRiemannianMetric I M) (Ccross : ℝ)
    (hcross : CurvatureCrossTermBound (I := I) (M := M) g Ccross) :
    Order2GardingFamily (I := I) (M := M) g (2 + 2 * Ccross) := by
  obtain ⟨hCcross, hcrossS⟩ := hcross
  refine ⟨by linarith, fun s S => ?_⟩
  simpa only [SmoothCcTensor.norm_def] using
    secondCovGrad_l2NormSq_le_of_cross_bound (I := I) (M := M) g s S Ccross hCcross
      (hcrossS s S)

omit [I.Boundaryless] in
omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma iteratedCovGrad_norm_eq_tensorL2Norm
    (g : SmoothRiemannianMetric I M) (j : ℕ) (U : SmoothCcTensor g 0 2) :
    ‖iteratedCovGrad g 0 2 j U‖ =
      Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 (2 + j)
        (iteratedCovGrad g 0 2 j U).toFun :=
  rfl

omit [BoundarylessManifold I M] in
omit [CompactSpace M] [I.Boundaryless] in
private lemma rawTensorConnLapIter_norm_eq_toL2
    (g : SmoothRiemannianMetric I M) (i : ℕ) (U : SmoothCcTensor g 0 2) :
    ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i U‖ =
      ‖SmoothCcTensor.toL2 (g := g) (r := 0) (s := 2)
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i U)‖ :=
  (SmoothCcTensor.norm_toL2 (I := I) (M := M)
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i U)).symm

theorem exists_nonnegative_gardingBootstrapCoeff
    (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∃ B : ℕ → ℝ, (∀ p, 0 ≤ B p) ∧ B 0 = 1 ∧ B 1 = 1 ∧
      ∀ m, a * (B m + c * (∑ i ∈ Finset.range (m + 2), B i) + B m) + 1 ≤ B (m + 2) := by
  let K : ℝ := a * (2 + c)
  have hK : 0 ≤ K := mul_nonneg ha (by linarith)
  let Bpair : ℕ → ℝ × ℝ := fun n => Nat.rec (motive := fun _ => ℝ × ℝ)
    (1, 1)
    (fun n prev =>
      let s := prev.2
      let b : ℝ := if n = 0 then 1 else K * s + 1
      (b, s + b))
    n
  let B : ℕ → ℝ := fun n => (Bpair n).1
  have hBfst_succ : ∀ n, (Bpair (n + 1)).1 =
      (if n = 0 then 1 else K * (Bpair n).2 + 1) := fun _ => rfl
  have hBsnd_succ : ∀ n, (Bpair (n + 1)).2 =
      (Bpair n).2 + (Bpair (n + 1)).1 := fun _ => rfl
  have hBsnd_zero : (Bpair 0).2 = 1 := rfl
  have hB_fst : ∀ n, B n = (Bpair n).1 := fun _ => rfl
  have hB0 : B 0 = 1 := rfl
  have hB1 : B 1 = 1 := rfl
  have hBpair_sum : ∀ n, (Bpair n).2 = ∑ i ∈ Finset.range (n + 1), B i := by
    intro n
    induction n with
    | zero => rw [hBsnd_zero, Finset.sum_range_one, hB0]
    | succ m ihm =>
        rw [Finset.sum_range_succ, ← ihm, hBsnd_succ m, hB_fst (m + 1)]
  have hBsucc : ∀ n, B (n + 2) = K * (∑ i ∈ Finset.range (n + 2), B i) + 1 := by
    intro n
    rw [show B (n + 2) = (Bpair (n + 2)).1 from rfl, hBfst_succ (n + 1)]
    simp only [Nat.succ_ne_zero, ite_false]
    rw [hBpair_sum (n + 1)]
  have hB_nonneg : ∀ p, 0 ≤ B p := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => rw [hB0]; norm_num
      | 1 => rw [hB1]; norm_num
      | m + 2 =>
          rw [hBsucc m]
          exact add_nonneg (mul_nonneg hK
            (Finset.sum_nonneg (fun i hi => ih i (Finset.mem_range.mp hi)))) zero_le_one
  refine ⟨B, hB_nonneg, hB0, hB1, fun m => ?_⟩
  rw [hBsucc m]
  have hBm_le : B m ≤ ∑ i ∈ Finset.range (m + 2), B i := by
    apply Finset.single_le_sum (f := B) (fun i _ => hB_nonneg i)
    rw [Finset.mem_range]
    omega
  have hsum : 0 ≤ ∑ i ∈ Finset.range (m + 2), B i :=
    Finset.sum_nonneg (fun i _ => hB_nonneg i)
  have hinner : B m + c * (∑ i ∈ Finset.range (m + 2), B i) + B m ≤
      (2 + c) * (∑ i ∈ Finset.range (m + 2), B i) := by
    have hexp : (2 + c) * (∑ i ∈ Finset.range (m + 2), B i) =
        2 * (∑ i ∈ Finset.range (m + 2), B i) +
          c * (∑ i ∈ Finset.range (m + 2), B i) := by ring
    linarith
  calc
    a * (B m + c * (∑ i ∈ Finset.range (m + 2), B i) + B m) + 1
        ≤ a * ((2 + c) * (∑ i ∈ Finset.range (m + 2), B i)) + 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hinner ha) le_rfl
    _ = K * (∑ i ∈ Finset.range (m + 2), B i) + 1 := by
      rw [show K = a * (2 + c) from rfl]
      ring

private lemma sqrt_mul_le_add_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ b + a := by
  rw [← Real.sqrt_sq (add_nonneg hb ha)]
  exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (a - b)])

omit [I.Boundaryless] [BoundarylessManifold I M] in
omit [CompactSpace M] in
private lemma gradOrder_zero_l2Norm_le
    (g : SmoothRiemannianMetric I M) (U : SmoothCcTensor g 0 2) :
    ‖iteratedCovGrad g 0 2 0 U‖ ≤
      ∑ i ∈ Finset.range ((0 + 1) / 2 + 1),
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i U‖ := by
  rw [iteratedCovGrad_zero]
  norm_num [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_zero]

omit [I.Boundaryless] [BoundarylessManifold I M] in
omit [CompactSpace M] in
private lemma gradOrder_one_l2Norm_le
    (g : SmoothRiemannianMetric I M)
    (hgrad1 : Order1ControlFamily (I := I) (M := M) g)
    (U : SmoothCcTensor g 0 2) :
    ‖iteratedCovGrad g 0 2 1 U‖ ≤
      ∑ i ∈ Finset.range ((1 + 1) / 2 + 1),
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i U‖ := by
  rw [show iteratedCovGrad g 0 2 1 U = covGrad (I := I) (M := M) g 0 2 U by
    rw [iteratedCovGrad_succ, iteratedCovGrad_zero]]
  have htwo : (1 + 1) / 2 + 1 = 2 := by norm_num
  rw [htwo, Finset.sum_range_succ, Finset.sum_range_one,
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_zero, DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_one]
  set a : ℝ := ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 U‖
  set b : ℝ := ‖U‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hgrad : 0 ≤ ‖covGrad (I := I) (M := M) g 0 2 U‖ := norm_nonneg _
  have hsqrt : ‖covGrad (I := I) (M := M) g 0 2 U‖ ≤ Real.sqrt (a * b) := by
    rw [← Real.sqrt_sq hgrad]
    exact Real.sqrt_le_sqrt (hgrad1 2 U)
  exact hsqrt.trans (sqrt_mul_le_add_of_nonneg ha hb)

private lemma garding_sum_range_mono {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Finset.range a, f i) ≤ ∑ i ∈ Finset.range b, f i := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    (fun i _ _ => hf i)

private lemma garding_lt_add_two (m : ℕ) : m < m + 2 := by
  omega

private lemma garding_half_range_mono (i m : ℕ) (hi : i < m + 2) :
    (i + 1) / 2 + 1 ≤ ((m + 2) + 1) / 2 + 1 := by
  omega

private lemma garding_half_range_shift (m : ℕ) :
    (m + 1) / 2 + 1 + 1 = ((m + 2) + 1) / 2 + 1 := by
  omega

private lemma garding_half_range_le (j k : ℕ) (hj : j < 2 * k + 1) :
    (j + 1) / 2 + 1 ≤ k + 1 := by
  omega

private lemma garding_sqrt_bound {a x y z : ℝ} (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ^ 2 ≤ a * (y ^ 2 + z ^ 2)) :
    x ≤ Real.sqrt a * (y + z) := by
  rw [← Real.sqrt_sq hx]
  calc Real.sqrt (x ^ 2)
      ≤ Real.sqrt (a * (y ^ 2 + z ^ 2)) := Real.sqrt_le_sqrt h
    _ = Real.sqrt a * Real.sqrt (y ^ 2 + z ^ 2) := Real.sqrt_mul ha _
    _ ≤ Real.sqrt a * (y + z) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq (add_nonneg hy hz)]
      apply Real.sqrt_le_sqrt
      nlinarith only [mul_nonneg hy hz]

omit [I.Boundaryless] [BoundarylessManifold I M] in
omit [CompactSpace M] in
private lemma gradOrder_l2Norm_le_lapIter_sum
    (g : SmoothRiemannianMetric I M) (Cg Cc : ℝ)
    (hgard : Order2GardingFamily (I := I) (M := M) g Cg)
    (hgrad1 : Order1ControlFamily (I := I) (M := M) g)
    (hcomm : CommutatorDefectBound (I := I) (M := M) g Cc) :
    ∃ Cmix : ℕ → ℝ, (∀ p, 0 ≤ Cmix p) ∧
      ∀ (p : ℕ) (U : SmoothCcTensor g 0 2),
        ‖iteratedCovGrad g 0 2 p U‖ ≤
          Cmix p * ∑ i ∈ Finset.range ((p + 1) / 2 + 1),
            ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i U‖ := by
  classical
  obtain ⟨hCg, hgardS⟩ := hgard
  obtain ⟨hCc, hcommU⟩ := hcomm
  set sg : ℝ := Real.sqrt Cg with hsg_def
  have hsg_nn : 0 ≤ sg := Real.sqrt_nonneg _
  obtain ⟨B, hB_nn, hB0, hB1, hBstep⟩ :=
    exists_nonnegative_gardingBootstrapCoeff sg Cc hsg_nn hCc
  refine ⟨B, hB_nn, ?_⟩
  intro p
  induction p using Nat.strong_induction_on with
  | _ n ih =>
      match n with
      | 0 =>
          intro U
          rw [hB0, one_mul]
          exact gradOrder_zero_l2Norm_le g U
      | 1 =>
          intro U
          rw [hB1, one_mul]
          exact gradOrder_one_l2Norm_le g hgrad1 U
      | (m + 2) =>
        intro U
        set S : SmoothCcTensor g 0 (2 + m) := iteratedCovGrad g 0 2 m U with hS_def
        have hgrad2_eq :
            iteratedCovGrad g 0 2 (m + 2) U =
              covGrad (I := I) (M := M) g 0 (2 + m + 1)
                (covGrad (I := I) (M := M) g 0 (2 + m) S) :=
          rfl
        have hgard2 := hgardS (2 + m) S
        set nHess : ℝ := ‖covGrad (I := I) (M := M) g 0 (2 + m + 1)
          (covGrad (I := I) (M := M) g 0 (2 + m) S)‖ with hnHess_def
        set nLapS : ℝ := ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (2 + m) S‖ with hnLapS_def
        set nS : ℝ := ‖S‖ with hnS_def
        have hnHess_nn : 0 ≤ nHess := norm_nonneg _
        have hnLapS_nn : 0 ≤ nLapS := norm_nonneg _
        have hnS_nn : 0 ≤ nS := norm_nonneg _
        have hgard_fp : nHess ≤ sg * (nLapS + nS) :=
          garding_sqrt_bound hCg hnHess_nn hnLapS_nn hnS_nn hgard2
        have hcomm_m := hcommU U m
        have hnLapS_eq : nLapS =
            ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (2 + m) (iteratedCovGrad g 0 2 m U)‖ :=
          rfl
        set DefM : SmoothCcTensor g 0 (2 + m) :=
          iteratedCovGrad g 0 2 m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 U) with hDefM_def
        have htri :=
          norm_le_norm_add_norm_sub'
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (2 + m) (iteratedCovGrad g 0 2 m U)) DefM
        have hdef_bound :
            ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (2 + m)
                  (iteratedCovGrad g 0 2 m U) - DefM‖ ≤
              Cc * ∑ i ∈ Finset.range (m + 2), ‖iteratedCovGrad g 0 2 i U‖ :=
          hcomm_m
        have hih_base :
            ‖DefM‖ ≤ B m * ∑ i ∈ Finset.range ((m + 1) / 2 + 1),
              ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 U)‖ :=
          ih m (garding_lt_add_two m) (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 U)
        have hlapiter_shift : ∀ i,
            DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 U) =
              DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 (i + 1) U := by
          intro i
          induction i with
          | zero => rfl
          | succ n ihn =>
              rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_succ, ihn, ← DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_succ]
        have hih_low := fun i hi => ih i hi U
        set Rfull : ℕ := ((m + 2) + 1) / 2 + 1 with hRfull_def
        set Sfull : ℝ := ∑ i ∈ Finset.range Rfull,
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i U‖ with hSfull_def
        have hSfull_nn : 0 ≤ Sfull :=
          Finset.sum_nonneg (fun i _ => norm_nonneg _)
        have hbase_le_full :
            ∑ i ∈ Finset.range ((m + 1) / 2 + 1),
                ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 U)‖ ≤ Sfull := by
          rw [hSfull_def]
          have hrw : ∑ i ∈ Finset.range ((m + 1) / 2 + 1),
                ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 U)‖ =
              ∑ i ∈ Finset.range ((m + 1) / 2 + 1),
                ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 (i + 1) U‖ := by
            apply Finset.sum_congr rfl
            intro i _; rw [hlapiter_shift i]
          rw [hrw]
          calc
            (∑ i ∈ Finset.range ((m + 1) / 2 + 1),
                ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 (i + 1) U‖)
                ≤ ∑ i ∈ Finset.range ((m + 1) / 2 + 1 + 1),
                    ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i U‖ :=
              Estimates.IteratedCovariant.sum_range_comp_succ_le_sum_range_succ
                (N := fun i => ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i U‖)
                (fun i => norm_nonneg _) _
            _ = ∑ i ∈ Finset.range Rfull,
                ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i U‖ := by
              rw [garding_half_range_shift m]
        have hlow_sub_le_full : ∀ i, i < m + 2 →
            ∑ j ∈ Finset.range ((i + 1) / 2 + 1),
                ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j U‖ ≤ Sfull :=
          fun i hi => garding_sum_range_mono (fun j => norm_nonneg _)
            (garding_half_range_mono i m hi)
        have hnLapS_le :
            nLapS ≤ B m * Sfull
              + Cc * ∑ i ∈ Finset.range (m + 2), ‖iteratedCovGrad g 0 2 i U‖ := by
          rw [hnLapS_eq]
          calc ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (2 + m) (iteratedCovGrad g 0 2 m U)‖
              ≤ ‖DefM‖ + ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (2 + m)
                    (iteratedCovGrad g 0 2 m U) - DefM‖ := htri
            _ ≤ (B m * ∑ i ∈ Finset.range ((m + 1) / 2 + 1),
                    ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i
                      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 U)‖)
                  + Cc * ∑ i ∈ Finset.range (m + 2), ‖iteratedCovGrad g 0 2 i U‖ :=
                add_le_add hih_base hdef_bound
            _ ≤ B m * Sfull
                  + Cc * ∑ i ∈ Finset.range (m + 2), ‖iteratedCovGrad g 0 2 i U‖ := by
                have hb := mul_le_mul_of_nonneg_left hbase_le_full (hB_nn m)
                exact add_le_add hb le_rfl
        have hSlow_le :
            ∑ i ∈ Finset.range (m + 2), ‖iteratedCovGrad g 0 2 i U‖ ≤
              (∑ i ∈ Finset.range (m + 2), B i) * Sfull := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_range] at hi
          calc ‖iteratedCovGrad g 0 2 i U‖
              ≤ B i * ∑ j ∈ Finset.range ((i + 1) / 2 + 1),
                  ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j U‖ := hih_low i hi
            _ ≤ B i * Sfull :=
                mul_le_mul_of_nonneg_left (hlow_sub_le_full i hi) (hB_nn i)
        have hnS_le : nS ≤ B m * Sfull := by
          rw [hnS_def, hS_def]
          calc ‖iteratedCovGrad g 0 2 m U‖
              ≤ B m * ∑ j ∈ Finset.range ((m + 1) / 2 + 1),
                  ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j U‖ := ih m (garding_lt_add_two m) U
            _ ≤ B m * Sfull :=
                mul_le_mul_of_nonneg_left (hlow_sub_le_full m (garding_lt_add_two m)) (hB_nn m)
        have hcombine : nLapS + nS ≤
            (B m + Cc * (∑ i ∈ Finset.range (m + 2), B i) + B m) * Sfull := by
          have h1 : nLapS ≤ B m * Sfull + Cc * ((∑ i ∈ Finset.range (m + 2), B i) * Sfull) := by
            calc nLapS ≤ B m * Sfull
                  + Cc * ∑ i ∈ Finset.range (m + 2), ‖iteratedCovGrad g 0 2 i U‖ := hnLapS_le
              _ ≤ B m * Sfull + Cc * ((∑ i ∈ Finset.range (m + 2), B i) * Sfull) := by
                  have hc := mul_le_mul_of_nonneg_left hSlow_le hCc
                  exact add_le_add le_rfl hc
          calc
            nLapS + nS ≤
                (B m * Sfull + Cc * ((∑ i ∈ Finset.range (m + 2), B i) * Sfull)) +
                  B m * Sfull := add_le_add h1 hnS_le
            _ = (B m + Cc * (∑ i ∈ Finset.range (m + 2), B i) + B m) * Sfull := by
              rw [add_mul, add_mul, mul_assoc]
        have hfinal : nHess ≤ B (m + 2) * Sfull := by
          have hstep := hBstep m
          calc nHess ≤ sg * (nLapS + nS) := hgard_fp
            _ ≤ sg * ((B m + Cc * (∑ i ∈ Finset.range (m + 2), B i) + B m) * Sfull) := by
                exact mul_le_mul_of_nonneg_left hcombine hsg_nn
            _ = (sg * (B m + Cc * (∑ i ∈ Finset.range (m + 2), B i) + B m)) * Sfull :=
                (mul_assoc sg _ Sfull).symm
            _ ≤ B (m + 2) * Sfull := by
                have hle : sg * (B m + Cc * (∑ i ∈ Finset.range (m + 2), B i) + B m) ≤
                    B (m + 2) :=
                  (le_add_of_nonneg_right zero_le_one).trans hstep
                exact mul_le_mul_of_nonneg_right hle hSfull_nn
        have hLHS : ‖iteratedCovGrad g 0 2 (m + 2) U‖ = nHess := by
          rw [hgrad2_eq, hnHess_def]
        have hRHS : (B (m + 2) * ∑ i ∈ Finset.range (((m + 2) + 1) / 2 + 1),
              ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i U‖) = B (m + 2) * Sfull := by
          rw [hSfull_def, hRfull_def]
        rw [hLHS, hRHS]
        exact hfinal

omit [I.Boundaryless] [BoundarylessManifold I M] in
omit [CompactSpace M] in
theorem allOrder_covGrad_l2Norm_le_lapIter_sum
    (g : SmoothRiemannianMetric I M) (Cg Cc : ℝ) (k : ℕ)
    (hgard : Order2GardingFamily (I := I) (M := M) g Cg)
    (hgrad1 : Order1ControlFamily (I := I) (M := M) g)
    (hcomm : CommutatorDefectBound (I := I) (M := M) g Cc) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g 0 2),
        ∑ j ∈ Finset.range (2 * k + 1),
            Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 (2 + j)
              (iteratedCovGrad g 0 2 j T).toFun ≤
          C * ∑ i ∈ Finset.range (k + 1),
            ‖SmoothCcTensor.toL2 (g := g) (r := 0) (s := 2)
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i T)‖ := by
  classical
  obtain ⟨Cmix, hCmix_nn, hmix⟩ :=
    gradOrder_l2Norm_le_lapIter_sum (I := I) (M := M) g Cg Cc hgard hgrad1 hcomm
  set Cmax : ℝ := ∑ j ∈ Finset.range (2 * k + 1), Cmix j with hCmax_def
  have hCmax_nn : 0 ≤ Cmax :=
    Finset.sum_nonneg (fun j _ => hCmix_nn j)
  refine ⟨Cmax, hCmax_nn, fun T => ?_⟩
  have hLHS_eq : ∀ j,
      Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 (2 + j) (iteratedCovGrad g 0 2 j T).toFun =
        ‖iteratedCovGrad g 0 2 j T‖ :=
    fun j => (iteratedCovGrad_norm_eq_tensorL2Norm (I := I) (M := M) g j T).symm
  have hRHS_eq : ∀ i,
      ‖SmoothCcTensor.toL2 (g := g) (r := 0) (s := 2)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i T)‖ =
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i T‖ :=
    fun i => (rawTensorConnLapIter_norm_eq_toL2 (I := I) (M := M) g i T).symm
  rw [Finset.sum_congr rfl (fun j _ => hLHS_eq j),
      Finset.sum_congr rfl (fun i _ => hRHS_eq i)]
  set Sk : ℝ := ∑ i ∈ Finset.range (k + 1), ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i T‖
    with hSk_def
  have hSk_nn : 0 ≤ Sk := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hper : ∀ j ∈ Finset.range (2 * k + 1),
      ‖iteratedCovGrad g 0 2 j T‖ ≤ Cmix j * Sk := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hsub_le : ∑ i ∈ Finset.range ((j + 1) / 2 + 1),
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i T‖ ≤ Sk :=
      garding_sum_range_mono (fun i => norm_nonneg _) (garding_half_range_le j k hj)
    calc ‖iteratedCovGrad g 0 2 j T‖
        ≤ Cmix j * ∑ i ∈ Finset.range ((j + 1) / 2 + 1),
            ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 i T‖ := hmix j T
      _ ≤ Cmix j * Sk := mul_le_mul_of_nonneg_left hsub_le (hCmix_nn j)
  calc ∑ j ∈ Finset.range (2 * k + 1), ‖iteratedCovGrad g 0 2 j T‖
      ≤ ∑ j ∈ Finset.range (2 * k + 1), Cmix j * Sk := Finset.sum_le_sum hper
    _ = (∑ j ∈ Finset.range (2 * k + 1), Cmix j) * Sk := by rw [Finset.sum_mul]
    _ = Cmax * Sk := by rw [hCmax_def]

omit [BoundarylessManifold I M] in
theorem order1Control_rank_two
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2) :
    ‖covGrad (I := I) (M := M) g 0 2 S‖ ^ 2 ≤
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 S‖ * ‖S‖ := by
  simpa only [SmoothCcTensor.norm_def] using
    covGrad_l2NormSq_le_rawConnLap_mul_self (I := I) (M := M) g S

omit [BoundarylessManifold I M] in
theorem order1ControlFamily_holds (g : SmoothRiemannianMetric I M) :
    Order1ControlFamily (I := I) (M := M) g := by
  intro s S
  simpa only [SmoothCcTensor.norm_def] using
    covGrad_l2NormSq_le_rawConnLap_mul_self_covariantTensor (I := I) (M := M) g s S

omit [BoundarylessManifold I M] in
theorem order2Garding_rank_two_of_pointwise_curv_bound
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((covGradRoughLapCurv (I := I) (M := M) g S).toSection x) ≤
        C₀ ^ 2 *
          (riemannianFiberNormSq (I := I) (M := M) g 0 2 x (S.toSection x) +
            riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((covGrad (I := I) (M := M) g 0 2 S).toSection x) +
            riemannianFiberNormSq (I := I) (M := M) g 0 (3 + 1) x
              ((covGrad (I := I) (M := M) g 0 3
                (covGrad (I := I) (M := M) g 0 2 S)).toSection x))) :
    ‖covGrad (I := I) (M := M) g 0 (2 + 1) (covGrad (I := I) (M := M) g 0 2 S)‖ ^ 2 ≤
      (2 + 3 * C₀ + 2 * C₀ ^ 2) *
        (‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 S‖ ^ 2 + ‖S‖ ^ 2) := by
  simpa only [SmoothCcTensor.norm_def] using
    DifferentialGeometry.Geometry.Operator.ConnectionLaplacian.secondCovGrad_l2NormSq_le_rawConnLap_of_pointwise_curv_bound
      (I := I) (M := M) g S C₀ hC₀ hpt

end Spectral
end Analysis
end DifferentialGeometry

end
