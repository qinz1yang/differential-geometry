module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Late.Piece
public import DifferentialGeometry.Analysis.Integration.FiniteCover
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [Nontrivial V] in
theorem kochLammTail_union {R : ℝ} {S U : Set V} (hSU : Disjoint S U)
    (hUm : MeasurableSet U) :
    kochLammTailMeasure (V := V) R (S ∪ U) =
      kochLammTailMeasure (V := V) R S + kochLammTailMeasure (V := V) R U := by
  unfold kochLammTailMeasure
  rw [Measure.restrict_union hSU hUm, Measure.prod_add]

omit [CompleteSpace F] in
theorem kochLammLatePiece_int {T R : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (x c : V)
    (hR : 0 < R) (hRT : R ^ 2 ≤ T) {S : Set V}
    (hS : S ⊆ Metric.ball c R) :
    Integrable (fun z : ℝ × V ↦ kochLammTermKernel (R ^ 2) x z • f z)
      (kochLammTailMeasure (V := V) R S) := by
  let μ := kochLammTailMeasure (V := V) R S
  have hk : MemLp (kochLammTermKernel (R ^ 2) x)
      (ENNReal.ofReal (kochLammQDual V)) μ :=
    (kochLammTermKernel_memLp (V := V) (t := R ^ 2) x).mono_measure
      (kochLammTailTerm_le (V := V) R S)
  have hf : MemLp f (ENNReal.ofReal (kochLammQReal V)) μ := by
    simpa only [kochLammQReal_ofReal] using
      (kochLammPieceSource_memLp (V := V) h c hR hRT hS)
  let : ENNReal.HolderConjugate
      (ENNReal.ofReal (kochLammQDual V)) (ENNReal.ofReal (kochLammQReal V)) :=
    (kochLammQ_holder (V := V)).ennrealOfReal
  exact memLp_one_iff_integrable.mp (hk.smul hf)

omit [CompleteSpace F] in
theorem kochLammLatePiece_abs {T R k : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (x c : V)
    (hR : 0 < R) (hk : 0 ≤ k) (hRT : R ^ 2 ≤ T)
    {S : Set V} (hSm : MeasurableSet S)
    (hS : S ⊆ Metric.ball c R)
    (hfar : ∀ y ∈ S, k * R ≤ ‖x - y‖) :
    (∫ z : ℝ × V, ‖kochLammTermKernel (R ^ 2) x z • f z‖
      ∂kochLammTailMeasure (V := V) R S) ≤
      Real.exp (-(k ^ 2) / 4) * (kochLammLateTailC V * (A_q : ℝ)) := by
  let μ := kochLammTailMeasure (V := V) R S
  have hkMem : MemLp (kochLammTermKernel (R ^ 2) x)
      (ENNReal.ofReal (kochLammQDual V)) μ :=
    (kochLammTermKernel_memLp (V := V) (t := R ^ 2) x).mono_measure
      (kochLammTailTerm_le (V := V) R S)
  have hfMem : MemLp f (ENNReal.ofReal (kochLammQReal V)) μ := by
    simpa only [kochLammQReal_ofReal] using
      (kochLammPieceSource_memLp (V := V) h c hR hRT hS)
  have hhold :
      (∫ z : ℝ × V, ‖kochLammTermKernel (R ^ 2) x z • f z‖ ∂μ) ≤
        (kochLammTermTailPow (V := V) R x S) ^ (1 / kochLammQDual V) *
          (∫ z : ℝ × V, ‖f z‖ ^ kochLammQReal V ∂μ) ^
            (1 / kochLammQReal V) := by
    calc
      (∫ z : ℝ × V, ‖kochLammTermKernel (R ^ 2) x z • f z‖ ∂μ) =
          ∫ z : ℝ × V, ‖kochLammTermKernel (R ^ 2) x z‖ *
            ‖(fun w : ℝ × V ↦ ‖f w‖) z‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards with z
        simp only [norm_smul, norm_norm]
      _ ≤ (kochLammTermTailPow (V := V) R x S) ^ (1 / kochLammQDual V) *
          (∫ z : ℝ × V, ‖f z‖ ^ kochLammQReal V ∂μ) ^
            (1 / kochLammQReal V) := by
        simpa only [kochLammTermTailPow, μ, norm_norm] using
          (integral_mul_norm_le_Lp_mul_Lq (kochLammQ_holder (V := V))
            hkMem hfMem.norm)
  have hkern := kochLammTailKernel_integral_rpow_le (V := V) hR hk x hSm hfar
  have hsrc := kochLammPieceSource_integral_rpow_le (V := V) h c hR hRT hS
  have hs : 0 < kochLammLqScaleR (V := V) R :=
    Real.rpow_pos_of_pos hR _
  have hc : 0 < kochLammLateTailC V := by
    unfold kochLammLateTailC kochLammTailRoot
    exact Real.rpow_pos_of_pos (kochLammTailCore_pos (V := V) one_pos) _
  calc
    (∫ z : ℝ × V, ‖kochLammTermKernel (R ^ 2) x z • f z‖
        ∂kochLammTailMeasure (V := V) R S) ≤
        (kochLammTermTailPow (V := V) R x S) ^ (1 / kochLammQDual V) *
          (∫ z : ℝ × V, ‖f z‖ ^ kochLammQReal V
            ∂kochLammTailMeasure (V := V) R S) ^ (1 / kochLammQReal V) := hhold
    _ ≤ (Real.exp (-(k ^ 2) / 4) *
          (kochLammLateTailC V * kochLammLqScaleR (V := V) R)) *
        ((kochLammLqScaleR (V := V) R)⁻¹ * (A_q : ℝ)) :=
      mul_le_mul hkern hsrc
        (Real.rpow_nonneg
          (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg hc.le hs.le))
    _ = Real.exp (-(k ^ 2) / 4) *
        (kochLammLateTailC V * (A_q : ℝ)) := by
      calc
        Real.exp (-(k ^ 2) / 4) *
              (kochLammLateTailC V * kochLammLqScaleR (V := V) R) *
              ((kochLammLqScaleR (V := V) R)⁻¹ * (A_q : ℝ)) =
            Real.exp (-(k ^ 2) / 4) * kochLammLateTailC V *
              (kochLammLqScaleR (V := V) R *
                (kochLammLqScaleR (V := V) R)⁻¹) * (A_q : ℝ) := by ring
        _ = Real.exp (-(k ^ 2) / 4) *
            (kochLammLateTailC V * (A_q : ℝ)) := by
          rw [mul_inv_cancel₀ hs.ne']
          ring

omit [Nontrivial V] [CompleteSpace F] in
theorem kochLammTail_integral_eq_integral {R : ℝ} {S : Set V}
    {h : ℝ × V → F} (hh : Integrable h (kochLammTailMeasure (V := V) R S)) :
    (∫ z : ℝ × V, h z ∂kochLammTailMeasure (V := V) R S) =
      ∫ x in S, ∫ t in Ioc (R ^ 2 / 2) (R ^ 2), h (t, x) ∂volume ∂volume := by
  unfold kochLammTailMeasure
  rw [integral_prod_symm h hh]

omit [CompleteSpace F] in
theorem kochLammLateCover_est {T R k : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (x : V)
    (hR : 0 < R) (hk : 0 ≤ k) (hRT : R ^ 2 ≤ T)
    (s : Finset V) {S : Set V} (hSm : MeasurableSet S)
    (hcover : S ⊆ ⋃ c ∈ s, Metric.ball c R)
    (hfar : ∀ y ∈ S, k * R ≤ ‖x - y‖) :
    Integrable (fun z : ℝ × V ↦ kochLammTermKernel (R ^ 2) x z • f z)
        (kochLammTailMeasure (V := V) R S) ∧
      ‖kochLammLatePiece0 R f x S‖ ≤
        (s.card : ℝ) *
          (Real.exp (-(k ^ 2) / 4) * (kochLammLateTailC V * (A_q : ℝ))) := by
  classical
  let H : ℝ × V → ℝ := fun z =>
    ‖kochLammTermKernel (R ^ 2) x z • f z‖
  let D : ℝ :=
    Real.exp (-(k ^ 2) / 4) * (kochLammLateTailC V * (A_q : ℝ))
  have hc : 0 < kochLammLateTailC V := by
    unfold kochLammLateTailC kochLammTailRoot
    exact Real.rpow_pos_of_pos (kochLammTailCore_pos (V := V) one_pos) _
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg hc.le (NNReal.coe_nonneg A_q))
  have hInt : Integrable
      (fun z : ℝ × V ↦ kochLammTermKernel (R ^ 2) x z • f z)
      (kochLammTailMeasure (V := V) R S) := by
    induction s using Finset.induction_on generalizing S with
    | empty =>
        have hS0 : S = ∅ := by
          simpa using hcover
        subst S
        simp [kochLammTailMeasure]
    | @insert c s hcMem ih =>
        let S₀ : Set V := S ∩ Metric.ball c R
        let S₁ : Set V := S \ Metric.ball c R
        have hS₀m : MeasurableSet S₀ :=
          hSm.inter Metric.isOpen_ball.measurableSet
        have hS₁m : MeasurableSet S₁ :=
          hSm.diff Metric.isOpen_ball.measurableSet
        have hdisj : Disjoint S₀ S₁ := by
          apply Set.disjoint_left.mpr
          intro y hy₀ hy₁
          exact hy₁.2 hy₀.2
        have hsplit : S₀ ∪ S₁ = S := by
          ext y
          simp only [S₀, S₁, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
          tauto
        have hS₀ball : S₀ ⊆ Metric.ball c R := Set.inter_subset_right
        have hcover' : S ⊆
            Metric.ball c R ∪ ⋃ d ∈ s, Metric.ball d R := by
          simpa only [Finset.set_biUnion_insert] using hcover
        have hcover₁ : S₁ ⊆ ⋃ d ∈ s, Metric.ball d R := by
          intro y hy
          exact (hcover' hy.1).resolve_left hy.2
        have hfar₁ : ∀ y ∈ S₁, k * R ≤ ‖x - y‖ :=
          fun y hy ↦ hfar y hy.1
        have hint₀ := kochLammLatePiece_int (V := V) h x c hR hRT hS₀ball
        have hint₁ := ih hS₁m hcover₁ hfar₁
        have hμ : kochLammTailMeasure (V := V) R S =
            kochLammTailMeasure (V := V) R S₀ +
              kochLammTailMeasure (V := V) R S₁ := by
          rw [← hsplit]
          exact kochLammTail_union (V := V) hdisj hS₁m
        rw [hμ]
        exact hint₀.add_measure hint₁
  refine ⟨hInt, ?_⟩
  let g : V → ℝ := fun y =>
    ∫ t in Ioc (R ^ 2 / 2) (R ^ 2), H (t, y) ∂volume
  have hg_nonneg : ∀ y, 0 ≤ g y :=
    fun y => integral_nonneg fun t => norm_nonneg _
  have hnormg : ∀ y, ‖(1 : ℝ) • g y‖ = g y := by
    intro y
    rw [one_smul, Real.norm_eq_abs, abs_of_nonneg (hg_nonneg y)]
  have hpiece : ∀ c ∈ s,
      ∫ y in S ∩ Metric.ball c R, ‖(1 : ℝ) • g y‖ ∂volume ≤ D := by
    intro c hcMem
    let S₀ : Set V := S ∩ Metric.ball c R
    have hS₀m : MeasurableSet S₀ :=
      hSm.inter Metric.isOpen_ball.measurableSet
    have hS₀ball : S₀ ⊆ Metric.ball c R := Set.inter_subset_right
    have hfar₀ : ∀ y ∈ S₀, k * R ≤ ‖x - y‖ :=
      fun y hy ↦ hfar y hy.1
    have hint₀ := kochLammLatePiece_int (V := V) h x c hR hRT hS₀ball
    have habs : (∫ z : ℝ × V, H z
        ∂kochLammTailMeasure (V := V) R S₀) ≤ D := by
      simpa only [D, H] using
        (kochLammLatePiece_abs (V := V) h x c hR hk hRT
          hS₀m hS₀ball hfar₀)
    have hfub := kochLammTail_integral_eq_integral (V := V)
      (R := R) (S := S₀) hint₀.norm
    calc
      ∫ y in S₀, ‖(1 : ℝ) • g y‖ ∂volume =
          ∫ y in S₀, g y ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        exact hnormg y
      _ = ∫ z : ℝ × V, H z ∂kochLammTailMeasure (V := V) R S₀ :=
        hfub.symm
      _ ≤ D := habs
  have hbound :=
    DifferentialGeometry.Analysis.Integration.integral_norm_le_card_mul_of_finite_ball_cover
      (μ := (volume : Measure V)) (K := fun _ => (1 : ℝ)) (f := g)
      hSm hcover hD hpiece
  have hbound' : ∫ y in S, g y ∂volume ≤ s.card * D := by
    simpa only [hnormg] using hbound
  have hnorm_le : ‖kochLammLatePiece0 R f x S‖ ≤ ∫ y in S, g y ∂volume := by
    calc
      ‖kochLammLatePiece0 R f x S‖ ≤
          ∫ z : ℝ × V, H z ∂kochLammTailMeasure (V := V) R S := by
        simpa only [kochLammLatePiece0, H] using
          norm_integral_le_integral_norm
            (fun z : ℝ × V ↦ kochLammTermKernel (R ^ 2) x z • f z)
      _ = ∫ y in S, g y ∂volume :=
        kochLammTail_integral_eq_integral (V := V) (R := R) (S := S) hInt.norm
  exact hnorm_le.trans (by simpa only [D] using hbound')

omit [CompleteSpace F] in
theorem kochLammLateCover_norm {T R k : ℝ} {A₁ A_q : ℝ≥0}
    {f : ℝ × V → F} (h : KochLammSourceZero T A₁ A_q f) (x : V)
    (hR : 0 < R) (hk : 0 ≤ k) (hRT : R ^ 2 ≤ T)
    (s : Finset V) {S : Set V} (hSm : MeasurableSet S)
    (hcover : S ⊆ ⋃ c ∈ s, Metric.ball c R)
    (hfar : ∀ y ∈ S, k * R ≤ ‖x - y‖) :
    ‖kochLammLatePiece0 R f x S‖ ≤
      (s.card : ℝ) *
        (Real.exp (-(k ^ 2) / 4) * (kochLammLateTailC V * (A_q : ℝ))) :=
  (kochLammLateCover_est (V := V) h x hR hk hRT s hSm hcover hfar).2

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
