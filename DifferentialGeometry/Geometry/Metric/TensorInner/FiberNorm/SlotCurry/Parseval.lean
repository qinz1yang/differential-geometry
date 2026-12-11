module

public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Bound
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.CotangentNorm
public import DifferentialGeometry.Analysis.InnerProductSpace.TensorProduct
public import DifferentialGeometry.Geometry.TensorField.Reindexing.CovariantSlot

@[expose] public section


noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry


open DifferentialGeometry.Geometry.TensorField

theorem tensorNormSq_eq_sum_sliceNormSq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {s : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin (s + 1) => V) ℝ)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) :
    DifferentialGeometry.Analysis.InnerProductSpace.tensorNormSq (innerSL ℝ) T =
      ∑ a : ι, DifferentialGeometry.Analysis.InnerProductSpace.tensorNormSq (innerSL ℝ)
        (T.curryLeft (e a)) := by
  classical
  rw [DifferentialGeometry.Analysis.InnerProductSpace.tensorNormSq_innerSL_eq_sum_apply_orthonormalBasis e]
  simp_rw [DifferentialGeometry.Analysis.InnerProductSpace.tensorNormSq_innerSL_eq_sum_apply_orthonormalBasis e,
    ContinuousMultilinearMap.curryLeft_apply]
  let f : ι × (Fin s → ι) → ℝ :=
    fun p => T (Fin.cons (e p.1) (fun k => e (p.2 k))) ^ 2
  have hR : (∑ x : ι, ∑ J : Fin s → ι,
      T (Fin.cons (e x) (fun k => e (J k))) ^ 2) = ∑ p, f p := by
    simpa only [f] using (Fintype.sum_prod_type f).symm
  rw [hR]
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => ι)).symm
    (fun J : Fin (s + 1) → ι => T (fun k => e (J k)) ^ 2)
    f ?_
  intro J
  dsimp only [f]
  congr 2
  funext k
  refine Fin.cases ?_ ?_ k <;> simp [Fin.tail]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def tensor0SToTensorRS {s : ℕ} (x : M) (C : Tensor0SSpace s I x) :
    TensorRSSpace 0 s I x :=
  (OrthonormalFrame.tensor00Scalar (I := I) (M := M) x).smulRight C

lemma tensor0SAsRS_apply {s : ℕ} (x : M) (C : Tensor0SSpace s I x)
    (τ : Tensor0SSpace 0 I x) :
    (tensor0SToTensorRS (I := I) (M := M) x C :
        Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x) τ =
      OrthonormalFrame.tensor00Scalar (I := I) (M := M) x τ • C := by
  change ((OrthonormalFrame.tensor00Scalar (I := I) (M := M) x).smulRight C) τ = _
  rw [ContinuousLinearMap.smulRight_apply]

lemma coframeS_zero_eq_unitZeroSec
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K₀ : Fin 0 → Fin n) :
    OrthonormalFrame.coframeS (I := I) (M := M) g x 0 e K₀ = TensorRS.unitZeroSec (I := I) (M := M) x := by
  classical
  apply tensor0SSpace_ext (𝕜 := ℝ) 0 x
  intro u
  rw [OrthonormalFrame.coframeS_apply (I := I) (M := M) g x 0 e K₀ u]
  rw [Fin.prod_univ_zero]
  change 1 = Tensor0SSpace.toModel (TensorRS.unitZeroSec (I := I) (M := M) x)
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (u i))
  rw [TensorRS.unitZeroSec_apply (I := I) (M := M) x, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.constOfIsEmpty_apply]

private lemma tensor01_comp
    (g : SmoothRiemannianMetric I M) (x : M)
    (W : TensorRSSpace 0 1 I x) {n : ℕ}
    (e : Fin n → TangentSpace I x) (J : Fin 1 → Fin n)
    (K₀ : Fin 0 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x 0 1 W n e K₀ J =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from W)
          (TensorRS.unitZeroSec (I := I) (M := M) x))
        (fun i : Fin 1 ↦ e (J i)) := by
  classical
  unfold fiberNormSqComponent
  rw [show ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
        (fun l : Fin 0 ↦ g.inner x (e (K₀ l))) : Tensor0SSpace 0 I x) =
      OrthonormalFrame.coframeS (I := I) (M := M) g x 0 e K₀ from rfl]
  rw [coframeS_zero_eq_unitZeroSec (I := I) (M := M) g x e K₀]
  rfl

private lemma riemannianFiberNormSq_zero_one_eq_normSq0S
    (g : SmoothRiemannianMetric I M) (x : M) (W : TensorRSSpace 0 1 I x) :
    riemannianFiberNormSq (I := I) (M := M) g 0 1 x W =
      FiberMetric.normSq0S (I := I) g x 1
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from W)
          (TensorRS.unitZeroSec (I := I) (M := M) x)) := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g 0 1 x W,
    TensorRS.tensorInnerPointwise_eq_inner0S (I := I) (M := M) g 1 x W W,
    FiberMetric.normSq0S_eq_inner]

theorem sq_unit_eval_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (W : TensorRSSpace 0 1 I x) (X : TangentSpace I x) :
    (Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from W)
          (TensorRS.unitZeroSec (I := I) (M := M) x))
        (fun _ : Fin 1 ↦ X)) ^ 2 ≤
      g.inner x X X *
        riemannianFiberNormSq (I := I) (M := M) g 0 1 x W := by
  classical
  let α : Tensor0SSpace 1 I x :=
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from W)
      (TensorRS.unitZeroSec (I := I) (M := M) x))
  change (α (fun _ : Fin 1 => X)) ^ 2 ≤
    g.inner x X X * riemannianFiberNormSq (I := I) (M := M) g 0 1 x W
  have hnorm : riemannianFiberNormSq (I := I) (M := M) g 0 1 x W =
      FiberMetric.normSq0S (I := I) g x 1 α := by
    dsimp only [α]
    exact riemannianFiberNormSq_zero_one_eq_normSq0S (I := I) (M := M) g x W
  have hα : 0 ≤ FiberMetric.normSq0S (I := I) g x 1 α :=
    FiberMetric.normSq0S_nonneg (I := I) g x 1 α
  have hbound : |α (fun _ : Fin 1 => X)| ≤
      Real.sqrt (FiberMetric.normSq0S (I := I) g x 1 α) * Real.sqrt (g.inner x X X) :=
    (DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.normSq0S_one_le_iff (I := I) g x α
      (C := Real.sqrt (FiberMetric.normSq0S (I := I) g x 1 α)) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt hα]) X
  rw [hnorm, ← sq_abs]
  calc
    |α (fun _ : Fin 1 => X)| ^ 2
        ≤ (Real.sqrt (FiberMetric.normSq0S (I := I) g x 1 α) *
            Real.sqrt (g.inner x X X)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hbound 2
    _ = g.inner x X X * FiberMetric.normSq0S (I := I) g x 1 α := by
      rw [mul_pow, Real.sq_sqrt hα, Real.sq_sqrt (metric_inner_self_nonneg g x X)]
      ring

lemma slot0Curry_eq_tensor0SToTensorRS_curry_unitZeroSec
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K₀ : Fin 0 → Fin n)
    (T : TensorRSSpace 0 (s + 1) I x) (a : Fin n) :
    slot0Curry (I := I) (M := M) g x s e K₀ T a =
      tensor0SToTensorRS (I := I) (M := M) x
        (tensor0SCurry (I := I) (M := M) s x
          ((T : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x)
            (TensorRS.unitZeroSec (I := I) (M := M) x)) (e a)) := by
  unfold slot0Curry tensor0SToTensorRS
  rw [coframeS_zero_eq_unitZeroSec (I := I) (M := M) g x e K₀]

section Parseval

variable [NeZero (Module.finrank ℝ E)]

lemma riemannianFiberNormSq_eq_sum_fiberNormSqSummand_of_orthoFrame
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (S : TensorRSSpace 0 s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hn : n = Module.finrank ℝ (TangentSpace I x))
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x S =
      ∑ K : Fin 0 → Fin n, ∑ J : Fin s → Fin n,
        fiberNormSqSummand (I := I) (M := M) g x 0 s S n e K J := by
  classical
  subst hn
  have : Nonempty (Fin (Module.finrank ℝ (TangentSpace I x))) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))⟩⟩
  have he_li : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk_mem
    have h_zero : g.inner x (e k) (∑ j ∈ fs, c j • e j) = 0 := by rw [hsum]; simp
    rw [map_sum] at h_zero
    have h_pull : ∀ j ∈ fs, g.inner x (e k) (c j • e j) = c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [(g.inner x (e k)).map_smul (c j) (e j), smul_eq_mul, horth k j]
    rw [Finset.sum_congr rfl h_pull, Finset.sum_eq_single_of_mem k hk_mem] at h_zero
    · rwa [ite_eq_left rfl, mul_one] at h_zero
    · intro j _ hjk; rw [ite_eq_right (fun h => hjk h.symm), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) =
      Module.finrank ℝ (TangentSpace I x) := Fintype.card_fin _
  set bse : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank he_li hcard with hbse_def
  have hbse : ∀ i, bse i = e i := fun i => by
    rw [hbse_def, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hrepr := OrthonormalFrame.riemannianFiberNormSq_eq_sum_component_sq_of_basis
    (I := I) (M := M) g 0 s x S e bse (by rfl) hbse horth
  rw [hrepr]
  refine Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun J _ => ?_))
  rw [fiberNormSqSummand_eq_component_sq]

theorem riemannianFiberNormSq_eq_sum_sliceNormSq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (T : TensorRSSpace 0 (s + 1) I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hn : n = Module.finrank ℝ (TangentSpace I x))
    (horth : ∀ a b : Fin n, g.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x T =
      ∑ a : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (tensor0SToTensorRS (I := I) (M := M) x
            (tensor0SCurry (I := I) (M := M) s x
              ((T : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x)
                (TensorRS.unitZeroSec (I := I) (M := M) x)) (e a))) := by
  classical
  set K₀ : Fin 0 → Fin n := fun k => k.elim0 with hK₀
  have hreprS : ∀ S : TensorRSSpace 0 s I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 s S n e K J :=
    fun S => riemannianFiberNormSq_eq_sum_fiberNormSqSummand_of_orthoFrame
      (I := I) (M := M) g s x S e hn horth
  have hreprSucc : ∀ S : TensorRSSpace 0 (s + 1) I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin (s + 1) → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 (s + 1) S n e K J :=
    fun S => riemannianFiberNormSq_eq_sum_fiberNormSqSummand_of_orthoFrame
      (I := I) (M := M) g (s + 1) x S e hn horth
  rw [riemannianFiberNormSq_succ_eq_sum_slot0Curry_of_frame (I := I) (M := M) g s x e K₀
    hreprS hreprSucc T]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [slot0Curry_eq_tensor0SToTensorRS_curry_unitZeroSec (I := I) (M := M) g x s e K₀ T a]

omit [NeZero (Module.finrank ℝ E)] in
private lemma fiberNormSqComponent_covGradBundleEquivSymm_slice_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (T : TensorRSSpace r (s + 1) I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (K : Fin r → Fin n) (J : Fin s → Fin n) (a : Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x r s
        ((Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) r s x).symm T (e a)) n e K J =
      fiberNormSqComponent (I := I) (M := M) g x r (s + 1) T n e K (Fin.cons a J) := by
  unfold fiberNormSqComponent
  set ωK : ContinuousMultilinearMap ℝ (fun _ : Fin r => TangentSpace I x) ℝ :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
      (fun k => g.inner x (e (K k))) with hωK
  change Tensor0SSpace.eval
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        ((Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) r s x).symm T) (e a))
          ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r x).symm ωK))
        (fun k => e (J k)) =
    Tensor0SSpace.eval
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from T)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r x).symm ωK))
      (fun k => e ((Fin.cons a J : Fin (s + 1) → Fin n) k))
  rw [Reindexing.covGradBundleEquiv_symm_apply_eval (I := I) (M := M) r s x T (e a)
    ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r x).symm ωK) (fun k => e (J k))]
  congr 1
  exact (Fin.comp_cons e a J).symm

theorem riemannianFiberNormSq_covGradBundleEquiv_symm_eq_sum_slice
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (T : TensorRSSpace r (s + 1) I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hn : n = Module.finrank ℝ (TangentSpace I x))
    (horth : ∀ a b : Fin n, g.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + 1) x T =
      ∑ a : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g r s x
          ((Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) r s x).symm T (e a)) := by
  classical
  subst hn
  have : Nonempty (Fin (Module.finrank ℝ (TangentSpace I x))) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))⟩⟩
  have he_li : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk_mem
    have h_zero : g.inner x (e k) (∑ j ∈ fs, c j • e j) = 0 := by rw [hsum]; simp
    rw [map_sum] at h_zero
    have h_pull : ∀ j ∈ fs,
        g.inner x (e k) (c j • e j) = c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [map_smul, horth k j, smul_eq_mul]
    rw [Finset.sum_congr rfl h_pull] at h_zero
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), mul_zero])
      (fun hk => absurd hk_mem hk)] at h_zero
    rwa [ite_eq_left rfl, mul_one] at h_zero
  have hcard : Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) =
      Module.finrank ℝ (TangentSpace I x) := Fintype.card_fin _
  set bse : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank he_li hcard with hbse_def
  have hbse : ∀ i, bse i = e i := fun i => by
    rw [hbse_def, coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [OrthonormalFrame.riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g r (s + 1) x
    T e bse (by rfl) hbse horth]
  calc
    (∑ K : Fin r → Fin (Module.finrank ℝ (TangentSpace I x)),
        ∑ J' : Fin (s + 1) → Fin (Module.finrank ℝ (TangentSpace I x)),
          (fiberNormSqComponent (I := I) (M := M) g x r (s + 1) T
            (Module.finrank ℝ (TangentSpace I x)) e K J') ^ 2)
        = ∑ K : Fin r → Fin (Module.finrank ℝ (TangentSpace I x)),
            ∑ p : Fin (Module.finrank ℝ (TangentSpace I x)) ×
                (Fin s → Fin (Module.finrank ℝ (TangentSpace I x))),
              (fiberNormSqComponent (I := I) (M := M) g x r (s + 1) T
                (Module.finrank ℝ (TangentSpace I x)) e K (Fin.cons p.1 p.2)) ^ 2 := by
          refine Finset.sum_congr rfl (fun K _ => ?_)
          rw [← Fintype.sum_equiv
            (Fin.consEquiv (fun _ : Fin (s + 1) => Fin (Module.finrank ℝ (TangentSpace I x))))
            (fun p : Fin (Module.finrank ℝ (TangentSpace I x)) ×
                (Fin s → Fin (Module.finrank ℝ (TangentSpace I x))) =>
              (fiberNormSqComponent (I := I) (M := M) g x r (s + 1) T
                (Module.finrank ℝ (TangentSpace I x)) e K (Fin.cons p.1 p.2)) ^ 2)
            (fun J' => (fiberNormSqComponent (I := I) (M := M) g x r (s + 1) T
              (Module.finrank ℝ (TangentSpace I x)) e K J') ^ 2)
            (fun p => by simp [Fin.consEquiv])]
    _ = ∑ K : Fin r → Fin (Module.finrank ℝ (TangentSpace I x)),
          ∑ a : Fin (Module.finrank ℝ (TangentSpace I x)),
            ∑ J : Fin s → Fin (Module.finrank ℝ (TangentSpace I x)),
              (fiberNormSqComponent (I := I) (M := M) g x r (s + 1) T
                (Module.finrank ℝ (TangentSpace I x)) e K (Fin.cons a J)) ^ 2 := by
          refine Finset.sum_congr rfl (fun K _ => ?_)
          exact Fintype.sum_prod_type (fun p : Fin (Module.finrank ℝ (TangentSpace I x)) ×
            (Fin s → Fin (Module.finrank ℝ (TangentSpace I x))) =>
            (fiberNormSqComponent (I := I) (M := M) g x r (s + 1) T
              (Module.finrank ℝ (TangentSpace I x)) e K (Fin.cons p.1 p.2)) ^ 2)
    _ = ∑ a : Fin (Module.finrank ℝ (TangentSpace I x)),
          ∑ K : Fin r → Fin (Module.finrank ℝ (TangentSpace I x)),
            ∑ J : Fin s → Fin (Module.finrank ℝ (TangentSpace I x)),
              (fiberNormSqComponent (I := I) (M := M) g x r (s + 1) T
                (Module.finrank ℝ (TangentSpace I x)) e K (Fin.cons a J)) ^ 2 := by
          rw [Finset.sum_comm]
    _ = ∑ a : Fin (Module.finrank ℝ (TangentSpace I x)),
          ∑ K : Fin r → Fin (Module.finrank ℝ (TangentSpace I x)),
            ∑ J : Fin s → Fin (Module.finrank ℝ (TangentSpace I x)),
              (fiberNormSqComponent (I := I) (M := M) g x r s
                ((Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) r s x).symm T (e a))
                (Module.finrank ℝ (TangentSpace I x)) e K J) ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ =>
            Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun J _ => ?_)))
          rw [fiberNormSqComponent_covGradBundleEquivSymm_slice_eq
            (I := I) (M := M) g r s x T e K J a]
    _ = ∑ a : Fin (Module.finrank ℝ (TangentSpace I x)),
          riemannianFiberNormSq (I := I) (M := M) g r s x
            ((Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) r s x).symm T (e a)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [OrthonormalFrame.riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g r s x
            ((Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) r s x).symm T (e a)) e bse
            (by rfl) hbse horth]

end Parseval

theorem riemannianFiberNormSq_succ_eq_sum_tensor0SCurry
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (T : TensorRSSpace 0 (s + 1) I x) :
    ∃ (n : ℕ) (e : Fin n → TangentSpace I x),
      n = Module.finrank ℝ (TangentSpace I x) ∧
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x T =
        ∑ a : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (tensor0SToTensorRS (I := I) (M := M) x
              (tensor0SCurry (I := I) (M := M) s x
                ((T : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x)
                  (TensorRS.unitZeroSec (I := I) (M := M) x)) (e a))) := by
  classical
  obtain ⟨n, e, K₀, hn, hsplit⟩ :=
    riemannianFiberNormSq_succ_eq_sum_slot0Curry (I := I) (M := M) g s x T
  refine ⟨n, e, hn, ?_⟩
  rw [hsplit]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [slot0Curry_eq_tensor0SToTensorRS_curry_unitZeroSec (I := I) (M := M) g x s e K₀ T a]

theorem riemannianFiberNormSq_three_eq_sum_tensor0SCurry
    (g : SmoothRiemannianMetric I M) (x : M)
    (T : TensorRSSpace 0 3 I x) :
    ∃ (n : ℕ) (e : Fin n → TangentSpace I x),
      n = Module.finrank ℝ (TangentSpace I x) ∧
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x T =
        ∑ a : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (tensor0SToTensorRS (I := I) (M := M) x
              (tensor0SCurry (I := I) (M := M) 2 x
                ((T : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x)
                  (TensorRS.unitZeroSec (I := I) (M := M) x)) (e a))) :=
  riemannianFiberNormSq_succ_eq_sum_tensor0SCurry (I := I) (M := M) g 2 x T


end DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry

namespace DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry

open DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

abbrev tensor0SAsRS {s : ℕ} (x : M) (C : Tensor0SSpace s I x) :
    TensorRSSpace 0 s I x :=
  tensor0SToTensorRS (I := I) (M := M) x C

lemma slot0Curry_eq_tensor0SAsRS_curry_unitZeroSec
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K₀ : Fin 0 → Fin n)
    (T : TensorRSSpace 0 (s + 1) I x) (a : Fin n) :
    slot0Curry (I := I) (M := M) g x s e K₀ T a =
      tensor0SAsRS (I := I) (M := M) x
        (tensor0SCurry (I := I) (M := M) s x
          ((T : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x)
            (TensorRS.unitZeroSec (I := I) (M := M) x)) (e a)) :=
  slot0Curry_eq_tensor0SToTensorRS_curry_unitZeroSec
    (I := I) (M := M) g x s e K₀ T a

end DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry

end
