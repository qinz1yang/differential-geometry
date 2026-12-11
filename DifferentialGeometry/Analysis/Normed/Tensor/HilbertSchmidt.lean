module

public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Reconstruction
public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing

public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Normed.Tensor


open DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


omit [NeZero (Module.finrank ℝ E)] in
private lemma coframeS_zero_eq_unitZeroSec
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K₀ : Fin 0 → Fin n) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.coframeS (I := I) (M := M) g x 0 e K₀ = DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x := by
  classical
  apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  have hL : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.coframeS (I := I) (M := M) g x 0 e K₀) m = 1 := by
    have h1 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.coframeS (I := I) (M := M) g x 0 e K₀) m =
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.coframeS (I := I) (M := M) g x 0 e K₀ (fun k : Fin 0 => k.elim0) := by
      apply congrArg
      funext k; exact k.elim0
    rw [h1, DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.coframeS_apply (I := I) (M := M) g x 0 e K₀ (fun k : Fin 0 => k.elim0)]
    simp
  have hR : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) m = 1 := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec_apply (I := I) (M := M) x,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]
    rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
  rw [hL, hR]

omit [NeZero (Module.finrank ℝ E)] in
theorem riemannianFiberNormSq_twoSlotContraction_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (T : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 (s + 1 + 1) I x)
    (w : TangentSpace I x) (hw : g.inner x w w ≤ 1)
    (U : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 s I x)
    (hU : ∀ m : Fin s → E,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace s I x from U)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) m =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (s + 1 + 1) I x from T)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x w)
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x w) m))) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq (I := I) (M := M) g 0 s x U ≤
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1 + 1) x T := by
  classical
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun v : TangentSpace I x => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace I x |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  set n : ℕ := Module.finrank ℝ (TangentSpace I x) with hn_def
  set eob : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) := stdOrthonormalBasis ℝ _ with heob_def
  set e : Fin n → TangentSpace I x := fun i => eob i with he_def
  set em : Fin n → E :=
    fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (e i) with hem_def
  set K₀ : Fin 0 → Fin n := fun k => k.elim0 with hK₀
  have hinner_eq : ∀ u v : TangentSpace I x, (inner ℝ u v : ℝ) = g.inner x u v :=
    fun u v => rfl
  have hpars : ∀ v : TangentSpace I x, ∑ i : Fin n, g.inner x (e i) v ^ 2 = g.inner x v v := by
    intro v
    have h := OrthonormalBasis.sum_sq_inner_right eob v
    have hns : (inner ℝ v v : ℝ) = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    calc ∑ i : Fin n, g.inner x (e i) v ^ 2
        = ∑ i : Fin n, (inner ℝ (eob i) v : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_); rw [hinner_eq (eob i) v]
      _ = ‖v‖ ^ 2 := h
      _ = g.inner x v v := by rw [← hns, hinner_eq v v]
  have hexp : ∀ v : TangentSpace I x, v = ∑ i : Fin n, g.inner x (e i) v • e i := by
    intro v
    have hrepr : ∑ i : Fin n, (inner ℝ (eob i) v : ℝ) • eob i = v :=
      OrthonormalBasis.sum_repr' eob v
    have hcongr : (∑ i : Fin n, g.inner x (e i) v • e i) =
        ∑ i : Fin n, (inner ℝ (eob i) v : ℝ) • eob i := by
      refine Finset.sum_congr rfl (fun i _ => ?_); rw [hinner_eq (eob i) v]
    rw [hcongr, hrepr]
  have hreprS : ∀ S : TensorRSSpace 0 s I x,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq (I := I) (M := M) g 0 s x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin s → Fin n,
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqSummand (I := I) (M := M) g x 0 s S n e K J := fun S => rfl
  have hreprT : ∀ S : TensorRSSpace 0 (s + 1 + 1) I x,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1 + 1) x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin (s + 1 + 1) → Fin n,
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqSummand (I := I) (M := M) g x 0 (s + 1 + 1) S n e K J := fun S => rfl
  set Uu : Tensor0SSpace s I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from U)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) with hUu_def
  set Tu : Tensor0SSpace (s + 1 + 1) I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x from T)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) with hTu_def
  set D : Fin n → Fin n → (Fin s → Fin n) → ℝ :=
    fun a b J => Tensor0SSpace.toModel Tu
      (Fin.cons (em a) (Fin.cons (em b) (fun k : Fin s => em (J k)))) with hD_def
  have hcomp : ∀ J : Fin s → Fin n,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 s U n e K₀ J =
        ∑ a : Fin n, ∑ b : Fin n,
          (g.inner x (e a) w * g.inner x (e b) w) • D a b J := by
    intro J
    have hUcomp : DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 s U n e K₀ J =
        Tensor0SSpace.toModel Uu (fun k : Fin s => em (J k)) := by
      have hco : ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun k => g.inner x (e (K₀ k))) : Tensor0SSpace 0 I x) =
          DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x := by
        rw [show ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
            (fun k => g.inner x (e (K₀ k))) : Tensor0SSpace 0 I x) =
            DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.coframeS (I := I) (M := M) g x 0 e K₀ from rfl]
        exact coframeS_zero_eq_unitZeroSec (I := I) (M := M) g x e K₀
      unfold DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent
      rw [hco, hUu_def]
      rfl
    rw [hUcomp]
    have hUT : Tensor0SSpace.toModel Uu (fun k : Fin s => em (J k)) =
        Tensor0SSpace.toModel Tu
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x w)
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x w)
              (fun k : Fin s => em (J k)))) := hU _
    rw [hUT]
    have hstep1 : Tensor0SSpace.toModel Tu
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x w)
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x w)
              (fun k : Fin s => em (J k)))) =
        ∑ a : Fin n, g.inner x (e a) w • Tensor0SSpace.toModel
          (tensor0SCurry (I := I) (M := M) (s + 1) x Tu (e a))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x w)
            (fun k : Fin s => em (J k))) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.tensor0S_uncurry_cons_eval_of_expansion (I := I) (M := M) Tu
        (fun a => g.inner x (e a) w) e w (hexp w)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x w)
          (fun k : Fin s => em (J k)))
    rw [hstep1]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hstep2 : Tensor0SSpace.toModel
          (tensor0SCurry (I := I) (M := M) (s + 1) x Tu (e a))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x w)
            (fun k : Fin s => em (J k))) =
        ∑ b : Fin n, g.inner x (e b) w • Tensor0SSpace.toModel
          (tensor0SCurry (I := I) (M := M) s x
            (tensor0SCurry (I := I) (M := M) (s + 1) x Tu (e a)) (e b))
          (fun k : Fin s => em (J k)) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.tensor0S_uncurry_cons_eval_of_expansion (I := I) (M := M)
        (tensor0SCurry (I := I) (M := M) (s + 1) x Tu (e a))
        (fun b => g.inner x (e b) w) e w (hexp w) (fun k : Fin s => em (J k))
    rw [hstep2, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have hcurry2 : Tensor0SSpace.toModel
        (tensor0SCurry (I := I) (M := M) s x
          (tensor0SCurry (I := I) (M := M) (s + 1) x Tu (e a)) (e b))
        (fun k : Fin s => em (J k)) = D a b J := by
      rw [hD_def]
      have hcurry_b := Multilinear.Bundle.tensor0S_curry_toModel_apply (I := I) (M := M)
        (tensor0SCurry (I := I) (M := M) (s + 1) x Tu (e a)) (em b)
        (fun k : Fin s => em (J k))
      simp only [hem_def, ContinuousLinearEquiv.symm_apply_apply] at hcurry_b
      rw [hcurry_b]
      have hcurry_a := Multilinear.Bundle.tensor0S_curry_toModel_apply (I := I) (M := M)
        Tu (em a) (Fin.cons (em b) (fun k : Fin s => em (J k)))
      simp only [hem_def, ContinuousLinearEquiv.symm_apply_apply] at hcurry_a
      rw [hcurry_a]
    rw [hcurry2]
    exact (mul_smul (g.inner x (e a) w) (g.inner x (e b) w) (D a b J)).symm
  have hDcomp : ∀ (a b : Fin n) (J : Fin s → Fin n),
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1 + 1) T n e K₀
          (Fin.cons a (Fin.cons b J)) = D a b J := by
    intro a b J
    have hco : ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
        (fun k => g.inner x (e (K₀ k))) : Tensor0SSpace 0 I x) =
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x := by
      rw [show ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun k => g.inner x (e (K₀ k))) : Tensor0SSpace 0 I x) =
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.coframeS (I := I) (M := M) g x 0 e K₀ from rfl]
      exact coframeS_zero_eq_unitZeroSec (I := I) (M := M) g x e K₀
    have htuple : (fun k : Fin (s + 1 + 1) =>
          em ((Fin.cons a (Fin.cons b J) : Fin (s + 1 + 1) → Fin n) k)) =
        Fin.cons (em a) (Fin.cons (em b) (fun k : Fin s => em (J k))) := by
      funext k
      refine Fin.cases ?_ ?_ k
      · rfl
      · intro j
        refine Fin.cases ?_ ?_ j
        · rfl
        · intro i; rfl
    have hTcomp :
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1 + 1) T n e K₀
            (Fin.cons a (Fin.cons b J)) =
          Tensor0SSpace.toModel Tu (fun k : Fin (s + 1 + 1) =>
            em ((Fin.cons a (Fin.cons b J) : Fin (s + 1 + 1) → Fin n) k)) := by
      unfold DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent
      rw [hco, hTu_def]
      rfl
    rw [hTcomp, htuple, hD_def]
  have hCS : ∀ J : Fin s → Fin n,
      (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 s U n e K₀ J) ^ 2 ≤
        ∑ a : Fin n, ∑ b : Fin n,
          (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1 + 1) T n e K₀
            (Fin.cons a (Fin.cons b J))) ^ 2 := by
    intro J
    have hflat : DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 s U n e K₀ J =
        ∑ p : Fin n × Fin n,
          (g.inner x (e p.1) w * g.inner x (e p.2) w) * D p.1 p.2 J := by
      rw [hcomp J, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [smul_eq_mul]
    rw [hflat]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun p => g.inner x (e p.1) w * g.inner x (e p.2) w) (fun p => D p.1 p.2 J)
    have hcoeff : ∑ p : Fin n × Fin n,
        (g.inner x (e p.1) w * g.inner x (e p.2) w) ^ 2 = (g.inner x w w) ^ 2 := by
      rw [Fintype.sum_prod_type]
      have : ∀ a : Fin n, ∑ b : Fin n,
          (g.inner x (e a) w * g.inner x (e b) w) ^ 2 =
            (g.inner x (e a) w) ^ 2 * ∑ b : Fin n, (g.inner x (e b) w) ^ 2 := by
        intro a
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [mul_pow]
      simp_rw [this]
      rw [← Finset.sum_mul, hpars w, ← sq]
    have hle1 : (g.inner x w w) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ g.inner x w w := by
        rw [← hpars w]; positivity
      nlinarith only [hw, h0]
    calc (∑ p : Fin n × Fin n,
            (g.inner x (e p.1) w * g.inner x (e p.2) w) * D p.1 p.2 J) ^ 2
        ≤ (∑ p : Fin n × Fin n,
              (g.inner x (e p.1) w * g.inner x (e p.2) w) ^ 2) *
            ∑ p : Fin n × Fin n, (D p.1 p.2 J) ^ 2 := hcs
      _ = (g.inner x w w) ^ 2 * ∑ p : Fin n × Fin n, (D p.1 p.2 J) ^ 2 := by rw [hcoeff]
      _ ≤ 1 * ∑ p : Fin n × Fin n, (D p.1 p.2 J) ^ 2 := by
          refine mul_le_mul_of_nonneg_right hle1 ?_
          exact Finset.sum_nonneg (fun p _ => sq_nonneg _)
      _ = ∑ a : Fin n, ∑ b : Fin n, (D a b J) ^ 2 := by
          rw [one_mul, Fintype.sum_prod_type]
      _ = ∑ a : Fin n, ∑ b : Fin n,
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1 + 1) T n e K₀
              (Fin.cons a (Fin.cons b J))) ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [hDcomp a b J]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.riemannianFiberNormSq_eq_sum_componentS_sq (I := I) (M := M) g x s e hreprS U K₀]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.riemannianFiberNormSq_eq_sum_componentS_sq (I := I) (M := M) g x (s + 1 + 1) e hreprT T K₀]
  have hexpandT : ∑ J'' : Fin (s + 1 + 1) → Fin n,
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1 + 1) T n e K₀ J'') ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n, ∑ J : Fin s → Fin n,
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1 + 1) T n e K₀
          (Fin.cons a (Fin.cons b J))) ^ 2 := by
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1 + 1) => Fin n))
          (fun pr : Fin n × (Fin (s + 1) → Fin n) =>
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1 + 1) T n e K₀
              (Fin.cons pr.1 pr.2)) ^ 2)
          (fun J'' : Fin (s + 1 + 1) → Fin n =>
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1 + 1) T n e K₀ J'') ^ 2)
          (fun pr => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => Fin n))
          (fun pr : Fin n × (Fin s → Fin n) =>
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1 + 1) T n e K₀
              (Fin.cons a (Fin.cons pr.1 pr.2))) ^ 2)
          (fun J' : Fin (s + 1) → Fin n =>
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1 + 1) T n e K₀
              (Fin.cons a J')) ^ 2)
          (fun pr => rfl)]
    rw [Fintype.sum_prod_type]
  rw [hexpandT]
  calc ∑ J : Fin s → Fin n,
          (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 s U n e K₀ J) ^ 2
      ≤ ∑ J : Fin s → Fin n, ∑ a : Fin n, ∑ b : Fin n,
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1 + 1) T n e K₀
              (Fin.cons a (Fin.cons b J))) ^ 2 :=
        Finset.sum_le_sum (fun J _ => hCS J)
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ J : Fin s → Fin n,
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 (s + 1 + 1) T n e K₀
              (Fin.cons a (Fin.cons b J))) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_comm]


end DifferentialGeometry.Analysis.Normed.Tensor

end
