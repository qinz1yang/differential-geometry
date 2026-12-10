module

public import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
public import DifferentialGeometry.Geometry.Connection.MetricTrace.NormBound
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ProductLeibniz
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Components
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ParametricComponents
public import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Coordinates
open Bundle Filter Topology
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "TF " k => TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

def IterCovCtl (g : ℝ → SmoothRiemannianMetric I M) (ρ : ℝ → ℝ) (J : Set ℝ)
    (U : ℕ → ℝ → M → ℝ) (w m : ℕ) {k : ℕ} (A : ℝ → TF k) : Prop :=
  ∀ p : ℕ, ∃ K : ℝ, ∀ t ∈ J, ∀ x : M,
    ρ t ^ (w + p) * normSq0S (g t) x (k + p) (iterCov (g t) k (A t) p x) ≤ K * U (m + p) t x

theorem covStep_heq (g : SmoothRiemannianMetric I M) {a b : ℕ} (h : a = b) {A : TF a}
    {B : TF b} (hAB : HEq A B) : HEq (covStep g a A) (covStep g b B) := by
  subst h
  cases hAB
  rfl

theorem iterCov_covStep_heq (g : SmoothRiemannianMetric I M) {k : ℕ} (A : TF k) :
    ∀ p : ℕ, HEq (iterCov g (k + 1) (covStep g k A) p) (iterCov g k A (p + 1))
  | 0 => HEq.rfl
  | p + 1 => covStep_heq g (by omega) (iterCov_covStep_heq g A p)

omit [T2Space M] in
theorem normSq0S_heq (g : SmoothRiemannianMetric I M) (x : M) {a b : ℕ} (h : a = b) {A : TF a}
    {B : TF b} (hAB : HEq A B) : normSq0S g x a (A x) = normSq0S g x b (B x) := by
  subst h
  cases hAB
  rfl

theorem normSq0S_iterCov_covStep (g : SmoothRiemannianMetric I M) (x : M) {k : ℕ} (A : TF k)
    (p : ℕ) : normSq0S g x (k + 1 + p) (iterCov g (k + 1) (covStep g k A) p x) =
      normSq0S g x (k + (p + 1)) (iterCov g k A (p + 1) x) :=
  normSq0S_heq g x (by omega) (iterCov_covStep_heq g A p)

theorem iterCov_const_smul (g : SmoothRiemannianMetric I M) {k : ℕ} (c : ℝ) (A : TF k) :
    ∀ p : ℕ, iterCov g k (c • A) p = c • iterCov g k A p
  | 0 => rfl
  | p + 1 => by rw [iterCov_succ, iterCov_succ, iterCov_const_smul g c A p, covStep_smul]

theorem iterCov_zero_field (g : SmoothRiemannianMetric I M) {k : ℕ} :
    ∀ p : ℕ, iterCov g k (0 : TF k) p = 0
  | 0 => rfl
  | p + 1 => by rw [iterCov_succ, iterCov_zero_field g p, covStep_zero]

theorem covStep_domDomCongr_frontExtend (g : SmoothRiemannianMetric I M) {s s' : ℕ}
    (e : Fin s ≃ Fin s') (Z : TF s) :
    covStep g s' (TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e Z) =
      TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Naturality.frontExtendEquiv e) (covStep g s Z) := by
  refine DFunLike.ext _ _ fun x => ?_
  rw [covStep_apply, TensorField.Coordinates.Field.Tensor0SField.domDomCongr_apply, covStep_apply,
    TensorNabla.Naturality.totalNabla0SFun_domDomCongr]

def iterFrontExtend {s s' : ℕ} (e : Fin s ≃ Fin s') : (p : ℕ) → (Fin (s + p) ≃ Fin (s' + p))
  | 0 => e
  | p + 1 => TensorNabla.Naturality.frontExtendEquiv (iterFrontExtend e p)

theorem iterCov_domDomCongr_iterFrontExtend (g : SmoothRiemannianMetric I M) {s s' : ℕ}
    (e : Fin s ≃ Fin s') (Z : TF s) :
    ∀ p : ℕ, iterCov g s' (TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e Z) p =
      TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (iterFrontExtend e p) (iterCov g s Z p)
  | 0 => rfl
  | p + 1 => by
    rw [iterCov_succ, iterCov_succ, iterCov_domDomCongr_iterFrontExtend g e Z p,
      covStep_domDomCongr_frontExtend]
    rfl

omit [T2Space M] in
theorem normSq0S_domDomCongr' (g : SmoothRiemannianMetric I M) (x : M) {s s' : ℕ}
    (e : Fin s ≃ Fin s')
    (A : TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s x) :
    normSq0S g x s' (A.domDomCongr e) = normSq0S g x s A := by
  obtain ⟨b, hb⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis g x
  exact DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.normSq0S_domDomCongr g x b (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal g b hb) e A

omit [T2Space M] in
theorem normSq0S_product' (g : SmoothRiemannianMetric I M) (x : M) {s q : ℕ} (A : TF s)
    (B : TF q) :
    normSq0S g x (s + q) (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x) =
      normSq0S g x s (A x) * normSq0S g x q (B x) := by
  obtain ⟨b, hb⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis g x
  exact DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.normSq0S_product g x b (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal g b hb) A B

theorem covStep_product (g : SmoothRiemannianMetric I M) {s q : ℕ} (A : TF s) (B : TF q) :
    covStep g (s + q) (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A B) =
      TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv s q)
          (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (covStep g s A) B) +
        TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv s q)
          (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A (covStep g q B)) :=
  TensorNabla.Naturality.totalNabla0SRealizes_unique (Metric.Convergence.iterCov_realizes g (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A B) 0)
    (TensorNabla.Tensor0S.Algebra.nabla0S_product_realizes _ A B _ _ (Metric.Convergence.iterCov_realizes g A 0) (Metric.Convergence.iterCov_realizes g B 0))

def traceShiftEquiv (s : ℕ) : Fin (s + 2 + 1) ≃ Fin (s + 1 + 2) :=
  (Equiv.swap (0 : Fin (s + 2 + 1)) (Fin.succ 0)).trans
    (Equiv.swap (Fin.succ (0 : Fin (s + 2))) (Fin.succ (Fin.succ (0 : Fin (s + 1)))))

theorem traceShiftEquiv_comp {α : Type*} {s : ℕ} (X Y Z : α) (tail : Fin s → α) :
    (Fin.cons Y (Fin.cons Z (Fin.cons X tail)) : Fin (s + 1 + 2) → α) ∘ traceShiftEquiv s =
      Fin.cons X (Fin.cons Y (Fin.cons Z tail)) := by
  have h01 : (0 : Fin (s + 2 + 1)) ≠ Fin.succ 0 := (Fin.succ_ne_zero _).symm
  have h02 : (0 : Fin (s + 2 + 1)) ≠ Fin.succ (Fin.succ (0 : Fin (s + 1))) :=
    (Fin.succ_ne_zero _).symm
  have h12 : (Fin.succ (0 : Fin (s + 2)) : Fin (s + 2 + 1)) ≠
      Fin.succ (Fin.succ (0 : Fin (s + 1))) := fun h =>
    Fin.succ_ne_zero (0 : Fin (s + 1)) (Fin.succ_injective _ h).symm
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i) i
  · simp only [Function.comp_apply, traceShiftEquiv, Equiv.trans_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_left]
    rfl
  · simp only [Function.comp_apply, traceShiftEquiv, Equiv.trans_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h01 h02]
    rfl
  · simp only [Function.comp_apply, traceShiftEquiv, Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right]
    rfl
  · have h0 : (i.succ.succ.succ : Fin (s + 2 + 1)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (i.succ.succ.succ : Fin (s + 2 + 1)) ≠ Fin.succ 0 := fun h =>
      Fin.succ_ne_zero _ (Fin.succ_injective _ h)
    have h2 : (i.succ.succ.succ : Fin (s + 2 + 1)) ≠ Fin.succ (Fin.succ (0 : Fin (s + 1))) :=
      fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ h))
    simp only [Function.comp_apply, traceShiftEquiv, Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rfl

theorem covStep_metricTrace (g : SmoothRiemannianMetric I M) {s : ℕ} (C : TF (s + 2)) :
    covStep g s (metricTraceFirstTwoField g C) =
      metricTraceFirstTwoField g (TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (traceShiftEquiv s)
        (covStep g (s + 2) C)) := by
  classical
  refine DFunLike.ext _ _ fun x => TensorField.tensor0SSpace_ext (s + 1) x fun v => ?_
  obtain ⟨b, hb⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis g x
  have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal g b hb
  rw [← Fin.cons_self_tail v, covStep_apply,
    nabla_metricTraceFirstTwo0S _ g (leviCivitaConnection_isMetricCompatible g) C b _ hinv,
    metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g b _ hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [TensorField.Coordinates.Field.Tensor0SField.domDomCongr_apply, TensorField.Tensor0SSpace.domDomCongr_apply, covStep_apply]
  congr 2
  have h := traceShiftEquiv_comp (v 0) (b i) (b j) (Fin.tail v)
  simp only [metricTraceInput]
  exact (congrFun h ·) |> funext |>.symm ▸ rfl

theorem iterCov_metricTrace (g : SmoothRiemannianMetric I M) {s : ℕ} (C : TF (s + 2)) :
    ∀ p : ℕ, ∃ σ : Fin (s + 2 + p) ≃ Fin (s + p + 2),
      iterCov g s (metricTraceFirstTwoField g C) p =
        metricTraceFirstTwoField g (TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) σ
          (iterCov g (s + 2) C p))
  | 0 => ⟨Equiv.refl _, by rw [TensorField.Coordinates.Field.Tensor0SField.domDomCongr_refl]; rfl⟩
  | p + 1 => by
    obtain ⟨σ, hσ⟩ := iterCov_metricTrace g C p
    refine ⟨(TensorNabla.Naturality.frontExtendEquiv σ).trans (traceShiftEquiv (s + p)), ?_⟩
    rw [iterCov_succ, hσ, covStep_metricTrace, covStep_domDomCongr_frontExtend,
      TensorField.Coordinates.Field.Tensor0SField.domDomCongr_trans]
    rfl

omit [T2Space M] in
theorem smulByFun_eq_domDomCongr_product {k : ℕ} (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (A : TF k) :
    TensorField.Coordinates.tensor0SFieldSmulByFun (∞ : WithTop ℕ∞) φ hφ A =
      TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (finCongr (Nat.zero_add k))
        (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (TensorField.Coordinates.Field.Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) φ hφ)
          A) := by
  refine DFunLike.ext _ _ fun x => TensorField.tensor0SSpace_ext k x fun v => ?_
  rw [TensorField.Coordinates.tensor0SField_smulByFun_apply, TensorField.Coordinates.Field.Tensor0SField.domDomCongr_apply,
    TensorField.Tensor0SSpace.domDomCongr_apply, TensorNabla.Tensor0S.Algebra.tensor0SField_product_apply,
    TensorField.Coordinates.Field.Tensor0SField.fromScalarField_apply, TensorField.Tensor0SSpace.smul_apply, smul_eq_mul]
  congr 2
  funext j
  simp only [Function.comp_apply, finCongr_apply]
  congr 1
  ext
  simp

namespace IterCovCtl

variable {g : ℝ → SmoothRiemannianMetric I M} {ρ : ℝ → ℝ} {J : Set ℝ} {U : ℕ → ℝ → M → ℝ}

theorem cov {w m k : ℕ} {A : ℝ → TF k} (h : IterCovCtl g ρ J U w m A) :
    IterCovCtl g ρ J U (w + 1) (m + 1) (fun t => covStep (g t) k (A t)) := by
  intro p
  obtain ⟨K, hK⟩ := h (p + 1)
  refine ⟨K, fun t ht x => ?_⟩
  rw [normSq0S_iterCov_covStep, show w + 1 + p = w + (p + 1) by omega,
    show m + 1 + p = m + (p + 1) by omega]
  exact hK t ht x

theorem add (hρ : ∀ t ∈ J, 0 ≤ ρ t) {w m k : ℕ} {A B : ℝ → TF k}
    (hA : IterCovCtl g ρ J U w m A) (hB : IterCovCtl g ρ J U w m B) :
    IterCovCtl g ρ J U w m (fun t => A t + B t) := by
  intro p
  obtain ⟨K₁, hK₁⟩ := hA p
  obtain ⟨K₂, hK₂⟩ := hB p
  refine ⟨2 * K₁ + 2 * K₂, fun t ht x => ?_⟩
  have hw : 0 ≤ ρ t ^ (w + p) := pow_nonneg (hρ t ht) _
  rw [iterCov_add]
  calc ρ t ^ (w + p) * normSq0S (g t) x (k + p)
        ((iterCov (g t) k (A t) p + iterCov (g t) k (B t) p) x)
      ≤ ρ t ^ (w + p) * (2 * normSq0S (g t) x (k + p) (iterCov (g t) k (A t) p x) +
          2 * normSq0S (g t) x (k + p) (iterCov (g t) k (B t) p x)) :=
        mul_le_mul_of_nonneg_left (normSq0S_add_le _ _ _ _ _) hw
    _ = 2 * (ρ t ^ (w + p) * normSq0S (g t) x (k + p) (iterCov (g t) k (A t) p x)) +
          2 * (ρ t ^ (w + p) * normSq0S (g t) x (k + p) (iterCov (g t) k (B t) p x)) := by
        ring
    _ ≤ 2 * (K₁ * U (m + p) t x) + 2 * (K₂ * U (m + p) t x) := by
        linarith [hK₁ t ht x, hK₂ t ht x]
    _ = (2 * K₁ + 2 * K₂) * U (m + p) t x := by ring

theorem sub (hρ : ∀ t ∈ J, 0 ≤ ρ t) {w m k : ℕ} {A B : ℝ → TF k}
    (hA : IterCovCtl g ρ J U w m A) (hB : IterCovCtl g ρ J U w m B) :
    IterCovCtl g ρ J U w m (fun t => A t - B t) := by
  intro p
  obtain ⟨K₁, hK₁⟩ := hA p
  obtain ⟨K₂, hK₂⟩ := hB p
  refine ⟨2 * K₁ + 2 * K₂, fun t ht x => ?_⟩
  have hw : 0 ≤ ρ t ^ (w + p) := pow_nonneg (hρ t ht) _
  rw [iterCov_sub]
  calc ρ t ^ (w + p) * normSq0S (g t) x (k + p)
        ((iterCov (g t) k (A t) p - iterCov (g t) k (B t) p) x)
      ≤ ρ t ^ (w + p) * (2 * normSq0S (g t) x (k + p) (iterCov (g t) k (A t) p x) +
          2 * normSq0S (g t) x (k + p) (iterCov (g t) k (B t) p x)) :=
        mul_le_mul_of_nonneg_left (normSq0S_sub_le _ _ _ _ _) hw
    _ = 2 * (ρ t ^ (w + p) * normSq0S (g t) x (k + p) (iterCov (g t) k (A t) p x)) +
          2 * (ρ t ^ (w + p) * normSq0S (g t) x (k + p) (iterCov (g t) k (B t) p x)) := by
        ring
    _ ≤ 2 * (K₁ * U (m + p) t x) + 2 * (K₂ * U (m + p) t x) := by
        linarith [hK₁ t ht x, hK₂ t ht x]
    _ = (2 * K₁ + 2 * K₂) * U (m + p) t x := by ring

theorem smul {w m k : ℕ} {A : ℝ → TF k} (c : ℝ) (hA : IterCovCtl g ρ J U w m A) :
    IterCovCtl g ρ J U w m (fun t => c • A t) := by
  intro p
  obtain ⟨K, hK⟩ := hA p
  refine ⟨c ^ 2 * K, fun t ht x => ?_⟩
  rw [iterCov_const_smul, ContMDiffSection.coe_smul, Pi.smul_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul]
  calc ρ t ^ (w + p) * (c ^ 2 * normSq0S (g t) x (k + p) (iterCov (g t) k (A t) p x))
      = c ^ 2 * (ρ t ^ (w + p) * normSq0S (g t) x (k + p) (iterCov (g t) k (A t) p x)) := by
        ring
    _ ≤ c ^ 2 * (K * U (m + p) t x) := mul_le_mul_of_nonneg_left (hK t ht x) (sq_nonneg c)
    _ = c ^ 2 * K * U (m + p) t x := by ring

theorem zero {w m k : ℕ} : IterCovCtl g ρ J U w m (fun _ => (0 : TF k)) := by
  intro p
  refine ⟨0, fun t _ x => ?_⟩
  rw [iterCov_zero_field]
  have h0 : normSq0S (g t) x (k + p) ((0 : TF (k + p)) x) = 0 := by
    rw [normSq0S_eq_zero_iff]
    rfl
  rw [h0]
  simp

protected theorem congr {w m k : ℕ} {A B : ℝ → TF k} (hA : IterCovCtl g ρ J U w m A)
    (h : ∀ t ∈ J, A t = B t) : IterCovCtl g ρ J U w m B := by
  intro p
  obtain ⟨K, hK⟩ := hA p
  exact ⟨K, fun t ht x => by rw [← h t ht]; exact hK t ht x⟩

theorem sum (hρ : ∀ t ∈ J, 0 ≤ ρ t) {w m k : ℕ} {ι : Type*} (s : Finset ι)
    {A : ι → ℝ → TF k} (hA : ∀ i ∈ s, IterCovCtl g ρ J U w m (A i)) :
    IterCovCtl g ρ J U w m (fun t => ∑ i ∈ s, A i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : IterCovCtl g ρ J U w m (fun _ => (0 : TF k)))
  | insert a s ha ih =>
    have h1 := hA a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
    refine (add hρ h1 h2).congr fun t _ => ?_
    rw [Finset.sum_insert ha]

theorem mono_m (hU0 : ∀ n t x, 0 ≤ U n t x) (hUm : ∀ n t x, U n t x ≤ U (n + 1) t x)
    {w m m' k : ℕ} {A : ℝ → TF k} (hmm : m ≤ m') (hA : IterCovCtl g ρ J U w m A) :
    IterCovCtl g ρ J U w m' A := by
  have hmono : ∀ a b, a ≤ b → ∀ t x, U a t x ≤ U b t x := by
    intro a b hab t x
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases Nat.lt_or_ge a (b + 1) with hlt | hge
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (hUm b t x)
      · rw [le_antisymm hab hge]
  intro p
  obtain ⟨K, hK⟩ := hA p
  refine ⟨max K 0, fun t ht x => ?_⟩
  calc _ ≤ K * U (m + p) t x := hK t ht x
    _ ≤ max K 0 * U (m + p) t x := mul_le_mul_of_nonneg_right (le_max_left _ _) (hU0 _ _ _)
    _ ≤ max K 0 * U (m' + p) t x :=
        mul_le_mul_of_nonneg_left (hmono _ _ (by omega) t x) (le_max_right _ _)

theorem timeSmul (hρ : ∀ t ∈ J, 0 ≤ ρ t) (hU0 : ∀ n t x, 0 ≤ U n t x) {w m k : ℕ}
    {A : ℝ → TF k} (a : ℝ → ℝ) {L : ℝ}
    (ha : ∀ t ∈ J, |a t| * ρ t ≤ L) (hA : IterCovCtl g ρ J U w m A) :
    IterCovCtl g ρ J U (w + 2) m (fun t => a t • A t) := by
  intro p
  obtain ⟨K, hK⟩ := hA p
  refine ⟨L ^ 2 * max K 0, fun t ht x => ?_⟩
  have hw : 0 ≤ ρ t ^ (w + p) := pow_nonneg (hρ t ht) _
  have hn := normSq0S_nonneg (g t) x (k + p) (iterCov (g t) k (A t) p x)
  have hL : (a t * ρ t) ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs, abs_mul, abs_of_nonneg (hρ t ht)]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (hρ t ht)) (ha t ht) 2
  have hK' : ρ t ^ (w + p) * normSq0S (g t) x (k + p) (iterCov (g t) k (A t) p x) ≤
      max K 0 * U (m + p) t x := by
    exact (hK t ht x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hU0 _ _ _))
  rw [iterCov_const_smul, ContMDiffSection.coe_smul, Pi.smul_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul,
    show w + 2 + p = (w + p) + 2 by omega, pow_add]
  calc ρ t ^ (w + p) * ρ t ^ 2 * (a t ^ 2 * normSq0S (g t) x (k + p) (iterCov (g t) k (A t) p x))
      = (a t * ρ t) ^ 2 * (ρ t ^ (w + p) *
          normSq0S (g t) x (k + p) (iterCov (g t) k (A t) p x)) := by ring
    _ ≤ L ^ 2 * (max K 0 * U (m + p) t x) :=
        mul_le_mul hL hK' (mul_nonneg hw hn) (sq_nonneg L)
    _ = L ^ 2 * max K 0 * U (m + p) t x := by ring

theorem domDomCongr {w m s s' : ℕ} {A : ℝ → TF s} (e : Fin s ≃ Fin s')
    (hA : IterCovCtl g ρ J U w m A) :
    IterCovCtl g ρ J U w m (fun t => TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e (A t)) := by
  intro p
  obtain ⟨K, hK⟩ := hA p
  refine ⟨K, fun t ht x => ?_⟩
  rw [iterCov_domDomCongr_iterFrontExtend, TensorField.Coordinates.Field.Tensor0SField.domDomCongr_apply, normSq0S_domDomCongr']
  exact hK t ht x

theorem trace (hρ : ∀ t ∈ J, 0 ≤ ρ t) {w m s : ℕ} {A : ℝ → TF (s + 2)}
    (hA : IterCovCtl g ρ J U w m A) :
    IterCovCtl g ρ J U w m (fun t => metricTraceFirstTwoField (g t) (A t)) := by
  intro p
  obtain ⟨K, hK⟩ := hA p
  refine ⟨(Module.finrank ℝ E : ℝ) ^ (s + p + 2) * K, fun t ht x => ?_⟩
  obtain ⟨σ, hσ⟩ := iterCov_metricTrace (g t) (A t) p
  have hw : 0 ≤ ρ t ^ (w + p) := pow_nonneg (hρ t ht) _
  have hN : 0 ≤ (Module.finrank ℝ E : ℝ) ^ (s + p + 2) := pow_nonneg (Nat.cast_nonneg _) _
  rw [hσ, metricTraceFirstTwoField_apply]
  have htr := trace_normSq_rank_le (g t)
    ((TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) σ (iterCov (g t) (s + 2) (A t) p)) x)
  rw [TensorField.Coordinates.Field.Tensor0SField.domDomCongr_apply, normSq0S_domDomCongr'] at htr
  calc ρ t ^ (w + p) * normSq0S (g t) x (s + p) (metricTraceFirstTwo0STensor (g t)
        ((TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) σ (iterCov (g t) (s + 2) (A t) p)) x))
      ≤ ρ t ^ (w + p) * ((Module.finrank ℝ E : ℝ) ^ (s + p + 2) *
          normSq0S (g t) x (s + 2 + p) (iterCov (g t) (s + 2) (A t) p x)) :=
        mul_le_mul_of_nonneg_left htr hw
    _ = (Module.finrank ℝ E : ℝ) ^ (s + p + 2) *
          (ρ t ^ (w + p) * normSq0S (g t) x (s + 2 + p) (iterCov (g t) (s + 2) (A t) p x)) := by
        ring
    _ ≤ (Module.finrank ℝ E : ℝ) ^ (s + p + 2) * (K * U (m + p) t x) :=
        mul_le_mul_of_nonneg_left (hK t ht x) hN
    _ = _ := by ring

theorem one_m {w m m' k : ℕ} {A : ℝ → TF k}
    (hA : IterCovCtl g ρ J (fun _ _ _ => (1 : ℝ)) w m A) :
    IterCovCtl g ρ J (fun _ _ _ => (1 : ℝ)) w m' A := fun p => hA p

private theorem product_aux (hρ : ∀ t ∈ J, 0 ≤ ρ t) (hU0 : ∀ n t x, 0 ≤ U n t x)
    (hUm : ∀ n t x, U n t x ≤ U (n + 1) t x) :
    ∀ p : ℕ, ∀ {c w m c₀ k : ℕ} (P : ℝ → TF c₀) (A : ℝ → TF k),
      IterCovCtl g ρ J (fun _ _ _ => (1 : ℝ)) c 0 P → IterCovCtl g ρ J U w m A →
      ∃ K : ℝ, ∀ t ∈ J, ∀ x : M, ρ t ^ (c + w + p) * normSq0S (g t) x (c₀ + k + p)
        (iterCov (g t) (c₀ + k) (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (P t) (A t)) p x) ≤
          K * U (m + p) t x := by
  intro p
  induction p with
  | zero =>
    intro c w m c₀ k P A hP hA
    obtain ⟨K₁, hK₁⟩ := hP 0
    obtain ⟨K₂, hK₂⟩ := hA 0
    refine ⟨max K₁ 0 * K₂, fun t ht x => ?_⟩
    have h1 := hK₁ t ht x
    have h2 := hK₂ t ht x
    simp only [Nat.add_zero, mul_one] at h1 h2
    change ρ t ^ (c + w) * normSq0S (g t) x (c₀ + k)
      (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (P t) (A t) x) ≤ max K₁ 0 * K₂ * U m t x
    change ρ t ^ c * normSq0S (g t) x c₀ (P t x) ≤ K₁ at h1
    change ρ t ^ w * normSq0S (g t) x k (A t x) ≤ K₂ * U m t x at h2
    rw [normSq0S_product', pow_add]
    have hP0 : 0 ≤ ρ t ^ c * normSq0S (g t) x c₀ (P t x) :=
      mul_nonneg (pow_nonneg (hρ t ht) _) (normSq0S_nonneg _ _ _ _)
    have hA0 : 0 ≤ ρ t ^ w * normSq0S (g t) x k (A t x) :=
      mul_nonneg (pow_nonneg (hρ t ht) _) (normSq0S_nonneg _ _ _ _)
    calc ρ t ^ c * ρ t ^ w * (normSq0S (g t) x c₀ (P t x) * normSq0S (g t) x k (A t x))
        = (ρ t ^ c * normSq0S (g t) x c₀ (P t x)) * (ρ t ^ w * normSq0S (g t) x k (A t x)) := by
          ring
      _ ≤ max K₁ 0 * (K₂ * U m t x) :=
          mul_le_mul (h1.trans (le_max_left _ _)) h2 hA0 (le_max_right _ _)
      _ = max K₁ 0 * K₂ * U m t x := by ring
  | succ p ih =>
    intro c w m c₀ k P A hP hA
    obtain ⟨K₁, hK₁⟩ := ih (fun t => covStep (g t) c₀ (P t)) A (one_m hP.cov) hA
    obtain ⟨K₂, hK₂⟩ := ih P (fun t => covStep (g t) k (A t)) hP hA.cov
    refine ⟨2 * max K₁ 0 + 2 * max K₂ 0, fun t ht x => ?_⟩
    have hw : 0 ≤ ρ t ^ (c + w + (p + 1)) := pow_nonneg (hρ t ht) _
    rw [← normSq0S_iterCov_covStep, covStep_product, iterCov_add, ContMDiffSection.coe_add,
      Pi.add_apply, iterCov_domDomCongr_iterFrontExtend, iterCov_domDomCongr_iterFrontExtend]
    have hle := normSq0S_add_le (g t) x _
      ((TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (iterFrontExtend (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv c₀ k) p)
        (iterCov (g t) (c₀ + 1 + k) (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞)
          (covStep (g t) c₀ (P t)) (A t)) p)) x)
      ((TensorField.Coordinates.Field.Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (iterFrontExtend (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv c₀ k) p)
        (iterCov (g t) (c₀ + (k + 1)) (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞)
          (P t) (covStep (g t) k (A t))) p)) x)
    rw [TensorField.Coordinates.Field.Tensor0SField.domDomCongr_apply, TensorField.Coordinates.Field.Tensor0SField.domDomCongr_apply,
      normSq0S_domDomCongr', normSq0S_domDomCongr'] at hle
    rw [TensorField.Coordinates.Field.Tensor0SField.domDomCongr_apply, TensorField.Coordinates.Field.Tensor0SField.domDomCongr_apply]
    have e1 := hK₁ t ht x
    have e2 := hK₂ t ht x
    rw [show c + 1 + w + p = c + w + (p + 1) by omega] at e1
    rw [show c + (w + 1) + p = c + w + (p + 1) by omega,
      show m + 1 + p = m + (p + 1) by omega] at e2
    have hU1 : U (m + p) t x ≤ U (m + (p + 1)) t x := hUm _ t x
    have hUp : 0 ≤ U (m + p) t x := hU0 _ t x
    calc ρ t ^ (c + w + (p + 1)) * normSq0S (g t) x (c₀ + k + 1 + p) _
        ≤ ρ t ^ (c + w + (p + 1)) * (2 * normSq0S (g t) x (c₀ + 1 + k + p)
            (iterCov (g t) (c₀ + 1 + k) (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞)
              (covStep (g t) c₀ (P t)) (A t)) p x) +
          2 * normSq0S (g t) x (c₀ + (k + 1) + p)
            (iterCov (g t) (c₀ + (k + 1)) (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞)
              (P t) (covStep (g t) k (A t))) p x)) := mul_le_mul_of_nonneg_left hle hw
      _ = 2 * (ρ t ^ (c + w + (p + 1)) * normSq0S (g t) x (c₀ + 1 + k + p)
            (iterCov (g t) (c₀ + 1 + k) (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞)
              (covStep (g t) c₀ (P t)) (A t)) p x)) +
          2 * (ρ t ^ (c + w + (p + 1)) * normSq0S (g t) x (c₀ + (k + 1) + p)
            (iterCov (g t) (c₀ + (k + 1)) (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞)
              (P t) (covStep (g t) k (A t))) p x)) := by ring
      _ ≤ 2 * (max K₁ 0 * U (m + (p + 1)) t x) + 2 * (max K₂ 0 * U (m + (p + 1)) t x) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two)
            (mul_le_mul_of_nonneg_left ?_ zero_le_two)
          · exact e1.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hUp).trans
              (mul_le_mul_of_nonneg_left hU1 (le_max_right _ _)))
          · exact e2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hU0 _ t x))
      _ = (2 * max K₁ 0 + 2 * max K₂ 0) * U (m + (p + 1)) t x := by ring

theorem product (hρ : ∀ t ∈ J, 0 ≤ ρ t) (hU0 : ∀ n t x, 0 ≤ U n t x)
    (hUm : ∀ n t x, U n t x ≤ U (n + 1) t x) {c w m c₀ k : ℕ} {P : ℝ → TF c₀} {A : ℝ → TF k}
    (hP : IterCovCtl g ρ J (fun _ _ _ => (1 : ℝ)) c 0 P) (hA : IterCovCtl g ρ J U w m A) :
    IterCovCtl g ρ J U (c + w) m
      (fun t => TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (P t) (A t)) :=
  fun p => product_aux hρ hU0 hUm p P A hP hA

theorem smulByFun (hρ : ∀ t ∈ J, 0 ≤ ρ t) (hU0 : ∀ n t x, 0 ≤ U n t x)
    (hUm : ∀ n t x, U n t x ≤ U (n + 1) t x) {c w m k : ℕ} (φ : ℝ → M → ℝ)
    (hφ : ∀ t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ t)) {A : ℝ → TF k}
    (hP : IterCovCtl g ρ J (fun _ _ _ => (1 : ℝ)) c 0
      (fun t => TensorField.Coordinates.Field.Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) (φ t) (hφ t)))
    (hA : IterCovCtl g ρ J U w m A) :
    IterCovCtl g ρ J U (c + w) m
      (fun t => TensorField.Coordinates.tensor0SFieldSmulByFun (∞ : WithTop ℕ∞) (φ t) (hφ t) (A t)) :=
  ((product hρ hU0 hUm hP hA).domDomCongr (finCongr (Nat.zero_add k))).congr fun t _ =>
    (smulByFun_eq_domDomCongr_product (φ t) (hφ t) (A t)).symm

end IterCovCtl

section FamilyRegularity

variable [I.Boundaryless]

theorem iterCov_family_components_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : UniqueDiffOn ℝ J)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {r : ℕ} (A : ℝ → TF r) (x₀ : M)
    (hbase : ∀ n : Fin r → CoordinateIdx (𝕜 := ℝ) E,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => frameComp0S (A p.1) (coordinateFrameAt (I := I) x₀) p.2 n)
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀))
    (k : ℕ) (n : Fin (r + k) → CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => iterCov (g p.1) r (A p.1) k p.2
        (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  have hsub : chartLeviCivitaGoodSet (I := I) x₀ ⊆ coordinateFrameSet (I := I) x₀ :=
    fun _ hx => chartLeviCivitaGoodSet_mem_baseSet hx
  have hc := Metric.Convergence.iterCovComp_joint_contMDiffOn J (chartLeviCivitaGoodSet (I := I) x₀)
    (chartLeviCivitaGoodSet_isOpen (I := I) x₀) (coordinateFrameAt (I := I) x₀)
    (fun i => ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn i).mono hsub)
    (fun t x => Connection.christoffelSymbolInFrame (leviCivitaConnection (g t))
      (coordinateFrameAt (I := I) x₀) (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x)
    (fun t => frameComp0S (A t) (coordinateFrameAt (I := I) x₀))
    (fun i j l => DifferentialGeometry.Geometry.Metric.connectionComponents_contMDiffOn g J hgram hJ x₀ i j l)
    hbase k n
  apply hc.congr
  intro p hp
  exact (Metric.Convergence.iterCovComp_eq_iterCov (g p.1) (A p.1) (coordinateFrameAt (I := I) x₀)
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀) (coordinateFrameSet_open (I := I) x₀)
    k (hsub hp.2) n).symm

omit [T2Space M] in
theorem family_normSq_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {s : ℕ} (B : ℝ → TF s)
    (hB : ∀ (x₀ : M) (n : Fin s → CoordinateIdx (𝕜 := ℝ) E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => B p.1 p.2 (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S (g p.1) p.2 s (B p.1 p.2)) (J ×ˢ (univ : Set M)) := by
  classical
  intro p hp
  let u := chartLeviCivitaGoodSet (I := I) p.2
  let frame := coordinateFrameAt (I := I) p.2
  let inv := fun q : ℝ × M => fun i j : CoordinateIdx (𝕜 := ℝ) E =>
    MetricCompatibility.inverseMetricFlatModelInChartComponent (g q.1) p.2 i j (extChartAt I p.2 q.2)
  let comp := fun q : ℝ × M => fun n : Fin s → CoordinateIdx (𝕜 := ℝ) E =>
    B q.1 q.2 (frameTuple frame q.2 n)
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => ∑ ns : Fin s → CoordinateIdx (𝕜 := ℝ) E,
        ∑ ms : Fin s → CoordinateIdx (𝕜 := ℝ) E,
          (∏ i : Fin s, inv q (ns i) (ms i)) * comp q ns * comp q ms) (J ×ˢ u) := by
    intro q hq
    refine ContMDiffWithinAt.sum fun ns _ => ContMDiffWithinAt.sum fun ms _ => ?_
    exact ((ContMDiffWithinAt.prod fun i _ =>
      DifferentialGeometry.Geometry.Metric.inverseComponents_contMDiffOn g J hgram p.2 (ns i) (ms i) q hq).mul
        (hB p.2 ns q hq)).mul (hB p.2 ms q hq)
  have hn : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => normSq0S (g q.1) q.2 s (B q.1 q.2)) (J ×ˢ u) := by
    apply hs.congr
    intro q hq
    have hx := chartLeviCivitaGoodSet_mem_baseSet hq.2
    rw [normSq0S_eq_coord (g q.1) q.2 s (coordinateFrameAtBasis (I := I) p.2 hx)
      (inv q) (MetricCompatibility.gInvBasisAt (g q.1) p.2 hx)]
    have hb (slots : Fin s → CoordinateIdx (𝕜 := ℝ) E) :
        (fun j => coordinateFrameAtBasis (I := I) p.2 hx (slots j)) =
          frameTuple frame q.2 slots := by
      funext j
      exact coordinateFrameAt_basis_apply (I := I) p.2 hx (slots j)
    simp only [coordInner0S, tensor0SComponent_apply, hb]
    rfl
  have hx : p.2 ∈ u := self_mem_chartLeviCivitaGoodSet (I := I) p.2
  apply (hn p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin
  have hu : {q : ℝ × M | q.2 ∈ u} ∈ 𝓝 p :=
    ((chartLeviCivitaGoodSet_isOpen (I := I) p.2).preimage continuous_snd).mem_nhds hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu] with q hq hqu
  exact ⟨hq.1, hqu⟩

omit [T2Space M] in
theorem family_apply_sections_contMDiffOn {J : Set ℝ} {s : ℕ} (B : ℝ → TF s)
    (hB : ∀ (x₀ : M) (n : Fin s → CoordinateIdx (𝕜 := ℝ) E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => B p.1 p.2 (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀))
    (V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => B p.1 p.2 (fun i => V i p.2)) (J ×ˢ (univ : Set M)) := by
  classical
  intro p hp
  let u := chartLeviCivitaGoodSet (I := I) p.2
  let e := trivializationAt E (TangentSpace I : M → Type _) p.2
  let b := Module.finBasis ℝ E
  let c : Fin s → CoordinateIdx (𝕜 := ℝ) E → M → ℝ := fun i j y =>
    e.localFrameCoeff I b j y (V i y)
  have hsub : u ⊆ e.baseSet := fun _ hy => chartLeviCivitaGoodSet_mem_baseSet hy
  have hc : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (c i j) u := fun i j =>
    contMDiffOn_localFrameCoeff (I := I) (e := e) b (chartLeviCivitaGoodSet_isOpen (I := I) p.2)
      hsub ((V i).contMDiff.contMDiffOn) j
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => ∑ n : Fin s → CoordinateIdx (𝕜 := ℝ) E,
        (∏ i, c i (n i) q.2) * B q.1 q.2 (frameTuple (coordinateFrameAt (I := I) p.2) q.2 n))
      (J ×ˢ u) := by
    intro q hq
    refine ContMDiffWithinAt.sum fun n _ => ?_
    refine (ContMDiffWithinAt.prod fun i _ => ?_).mul (hB p.2 n q hq)
    exact (hc i (n i) q.2 hq.2).comp q contMDiffWithinAt_snd (fun r hr => hr.2)
  have hn : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => B q.1 q.2 (fun i => V i q.2)) (J ×ˢ u) := by
    apply hs.congr
    intro q hq
    have hy : q.2 ∈ e.baseSet := hsub hq.2
    have hexp : (fun i => V i q.2) =
        fun i => ∑ j, c i j q.2 • coordinateFrameAt (I := I) p.2 j q.2 :=
      funext fun i => Bundle.Trivialization.eq_sum_localFrameCoeff_smul (I := I) (e := e)
        (b := b) (s := fun y => V i y) hy
    rw [hexp]
    have key := ContinuousMultilinearMap.map_sum
      (B q.1 q.2 : ContinuousMultilinearMap ℝ (fun _ : Fin s => TangentSpace I q.2) ℝ)
      (fun i j => c i j q.2 • coordinateFrameAt (I := I) p.2 j q.2)
    refine key.trans (Finset.sum_congr rfl fun n _ => ?_)
    have key2 := ContinuousMultilinearMap.map_smul_univ
      (B q.1 q.2 : ContinuousMultilinearMap ℝ (fun _ : Fin s => TangentSpace I q.2) ℝ)
      (fun i => c i (n i) q.2) (fun i => coordinateFrameAt (I := I) p.2 (n i) q.2)
    exact key2.trans (smul_eq_mul _ _)
  have hx : p.2 ∈ u := self_mem_chartLeviCivitaGoodSet (I := I) p.2
  apply (hn p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin
  have hu : {q : ℝ × M | q.2 ∈ u} ∈ 𝓝 p :=
    ((chartLeviCivitaGoodSet_isOpen (I := I) p.2).preimage continuous_snd).mem_nhds hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu] with q hq hqu
  exact ⟨hq.1, hqu⟩

end FamilyRegularity

end DifferentialGeometry.Geometry
