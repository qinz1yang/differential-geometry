module

public import DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.Covariant
public import DifferentialGeometry.Analysis.Calculus.Manifold.TensorFiberNormBounds
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.TensorRS
public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing
public import DifferentialGeometry.Analysis.FunctionalAnalysis.ContinuousLinearMap.FrobeniusNorm

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply exists_tangent_orthonormalBasisRS_with_norm_sum riemannianFiberNormSq_eq_sum_componentRS_sq riemannianFiberNormSq_eq_sum_componentS_sq tensorS_coframe_expansion)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (covariantTensorInnerPointwise lowerAllUpperIndices lowerAllUpperIndices_apply tensorInnerPointwise)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent fiberNormSqSummand fiberNormSqSummand_eq_component_sq riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg tensorInnerPointwise_0s_eq_diag_sum_orthoFrame)
open DifferentialGeometry.Analysis.Calculus.Manifold
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.FunctionalAnalysis.TensorField



open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

omit [CompactSpace M] [I.Boundaryless] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_repr_of_orthoFrame_cb
    (g : SmoothRiemannianMetric I M) (t : ℕ) (x : M) (S : TensorRSSpace 0 t I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hn : n = Module.finrank ℝ (TangentSpace I x))
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g 0 t x S =
      ∑ K : Fin 0 → Fin n, ∑ J : Fin t → Fin n,
        fiberNormSqSummand (I := I) (M := M) g x 0 t S n e K J := by
  classical
  subst hn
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
    basisOfLinearIndependentOfCardEqFinrank' e he_li hcard with hbse_def
  have hbse_eq : ∀ i, bse i = e i := by
    intro i
    rw [hbse_def]
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' e he_li hcard) i
  have hbse_orth : ∀ i j, g.inner x (bse i) (bse j) = if i = j then (1 : ℝ) else 0 := by
    intro i j; rw [hbse_eq i, hbse_eq j]; exact horth i j
  have hstep : riemannianFiberNormSq (I := I) (M := M) g 0 t x S =
      ∑ ψ : Fin t → Fin (Module.finrank ℝ (TangentSpace I x)),
        Tensor0SSpace.toModel
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from S)
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
            (fun k => e (ψ k)) ^ 2 := by
    rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g 0 t x S]
    rw [show tensorInnerPointwise (I := I) (M := M) g 0 t x
          (TensorRSSpace.toModel S) (TensorRSSpace.toModel S) =
        covariantTensorInnerPointwise (I := I) (M := M) (0 + t) g x
          (lowerAllUpperIndices (I := I) (M := M) g 0 t x (TensorRSSpace.toModel S))
          (lowerAllUpperIndices (I := I) (M := M) g 0 t x (TensorRSSpace.toModel S)) from rfl]
    rw [tensorInnerPointwise_0s_eq_diag_sum_orthoFrame (I := I) (M := M) g x (0 + t)
      bse hbse_orth _ _]
    have hkey : ∀ ξ : Fin (0 + t) → Fin (Module.finrank ℝ (TangentSpace I x)),
        lowerAllUpperIndices (I := I) (M := M) g 0 t x
            (TensorRSSpace.toModel S) (fun k => bse (ξ k)) =
          Tensor0SSpace.toModel
              ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from S)
                (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
              (fun j : Fin t => bse (ξ (Fin.natAdd 0 j))) := by
      intro ξ
      rw [lowerAllUpperIndices_apply (I := I) (M := M) g 0 t x (TensorRSSpace.toModel S)
        (fun k => bse (ξ k))]
      rw [toModel_tensorRS_apply (I := I) (M := M) 0 t x S (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)]
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec_apply (I := I) (M := M) x, Tensor0SSpace.toModel_ofModel]
      rw [separableFormAt_zero (I := I) (M := M) g x
        (fun i : Fin 0 => (fun k => bse (ξ k)) (Fin.castAdd t i))]
    have hstep2 : ∀ ξ : Fin (0 + t) → Fin (Module.finrank ℝ (TangentSpace I x)),
        lowerAllUpperIndices (I := I) (M := M) g 0 t x
              (TensorRSSpace.toModel S) (fun k => bse (ξ k)) *
            lowerAllUpperIndices (I := I) (M := M) g 0 t x
              (TensorRSSpace.toModel S) (fun k => bse (ξ k)) =
          Tensor0SSpace.toModel
              ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from S)
                (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
              (fun k => e (ξ (Fin.natAdd 0 k))) ^ 2 := by
      intro ξ
      rw [hkey ξ, ← pow_two]
      congr 2
      funext k
      rw [hbse_eq]
    refine Eq.trans (Finset.sum_congr rfl (fun ξ _ => hstep2 ξ)) ?_
    refine Fintype.sum_bijective
      (fun ξ : Fin (0 + t) → Fin (Module.finrank ℝ (TangentSpace I x)) =>
        fun k : Fin t => ξ (Fin.natAdd 0 k))
      ?_ _ _ (fun ξ => rfl)
    refine ⟨fun ξ₁ ξ₂ h => ?_, fun φ => ⟨fun k => φ (Fin.cast (Nat.zero_add t) k), ?_⟩⟩
    · funext k
      have hk : k = Fin.natAdd 0 (Fin.cast (Nat.zero_add t) k) := by ext; simp
      rw [hk]; exact congrFun h (Fin.cast (Nat.zero_add t) k)
    · funext k
      change φ (Fin.cast (Nat.zero_add t) (Fin.natAdd 0 k)) = φ k
      have : Fin.cast (Nat.zero_add t) (Fin.natAdd 0 k) = k := by ext; simp
      rw [this]
  rw [hstep]
  rw [Finset.sum_eq_single (fun k : Fin 0 => k.elim0)]
  · refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [fiberNormSqSummand_eq_component_sq]
    have hweight : ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
        (fun k => g.inner x (e ((fun k : Fin 0 => k.elim0) k))) : Tensor0SSpace 0 I x) =
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x := by
      have hcf : ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun k => g.inner x (e ((fun k : Fin 0 => k.elim0) k))) : Tensor0SSpace 0 I x) =
          coframeS (I := I) (M := M) g x 0 e (fun k : Fin 0 => k.elim0) := rfl
      rw [hcf]
      apply Tensor0SSpace.toModel_injective
      apply ContinuousMultilinearMap.ext
      intro mm
      have hL : Tensor0SSpace.toModel (coframeS (I := I) (M := M) g x 0 e
          (fun k : Fin 0 => k.elim0)) mm = 1 := by
        have h1 : Tensor0SSpace.toModel (coframeS (I := I) (M := M) g x 0 e
            (fun k : Fin 0 => k.elim0)) mm =
            coframeS (I := I) (M := M) g x 0 e (fun k : Fin 0 => k.elim0)
              (fun k : Fin 0 => k.elim0) := by
          apply congrArg; funext k; exact k.elim0
        rw [h1, coframeS_apply (I := I) (M := M) g x 0 e (fun k : Fin 0 => k.elim0)
          (fun k : Fin 0 => k.elim0)]
        simp
      have hR : Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) mm = 1 := by
        rw [DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec_apply (I := I) (M := M) x, Tensor0SSpace.toModel_ofModel,
          ContinuousMultilinearMap.constOfIsEmpty_apply]
      rw [hL, hR]
    rw [fiberNormSqComponent, hweight]
    rfl
  · intro K _ hK; exact absurd (Subsingleton.elim K (fun k : Fin 0 => k.elim0)) hK
  · intro h; exact absurd (Finset.mem_univ (fun k : Fin 0 => k.elim0)) h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma fiberNormSqComponent_comp_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (Φx : TensorRSSpace r s I x) (Wx : TensorRSSpace 0 r I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hbse : ∀ i : Fin n, bse i = e i)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K₀ : Fin 0 → Fin n) (J : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x 0 s
        (show TensorRSSpace 0 s I x from
          (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φx).comp
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from Wx)) n e K₀ J =
      ∑ P : Fin r → Fin n,
        fiberNormSqComponent (I := I) (M := M) g x 0 r Wx n e K₀ P *
          fiberNormSqComponent (I := I) (M := M) g x r s Φx n e P J := by
  classical
  change Tensor0SSpace.eval
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φx)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from Wx)
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
            (fun k => g.inner x (e (K₀ k))))))
      (fun k => e (J k)) = _
  set wval : Tensor0SSpace r I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from Wx)
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
        (fun k => g.inner x (e (K₀ k)))) with hwval
  have hexp := tensorS_coframe_expansion (I := I) (M := M) g x r e bse hbse horth wval
  conv_lhs => rw [hexp]
  rw [map_sum]
  rw [show (∑ P : Fin r → Fin n,
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φx)
          ((wval (fun k : Fin r => e (P k))) • coframeS (I := I) (M := M) g x r e P)) =
      ∑ P : Fin r → Fin n, (wval (fun k : Fin r => e (P k))) •
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φx)
          (coframeS (I := I) (M := M) g x r e P) from by
    refine Finset.sum_congr rfl (fun P _ => ?_); rw [map_smul]]
  rw [Tensor0SSpace.eval_sum]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Tensor0SSpace.eval_smul]
  have hΦcomp : Tensor0SSpace.eval
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φx)
        (coframeS (I := I) (M := M) g x r e P)) (fun k => e (J k)) =
      fiberNormSqComponent (I := I) (M := M) g x r s Φx n e P J := rfl
  rw [hΦcomp]
  have hwcomp : wval (fun k : Fin r => e (P k)) =
      fiberNormSqComponent (I := I) (M := M) g x 0 r Wx n e K₀ P := rfl
  rw [hwcomp, smul_eq_mul]

omit [CompactSpace M] [I.Boundaryless] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_comp_le_mul
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (Φx : TensorRSSpace r s I x) (Wx : TensorRSSpace 0 r I x) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (show TensorRSSpace 0 s I x from
          (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φx).comp
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from Wx)) ≤
      riemannianFiberNormSq (I := I) (M := M) g r s x Φx *
        riemannianFiberNormSq (I := I) (M := M) g 0 r x Wx := by
  classical
  obtain ⟨n, e, bse, hn, hbse, horth, _hpars, _hexpand, _hreprRS⟩ :=
    exists_tangent_orthonormalBasisRS_with_norm_sum (I := I) (M := M) g r s x
  set K₀ : Fin 0 → Fin n := fun k => k.elim0 with hK₀
  have hreprS : ∀ S : TensorRSSpace 0 s I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 s S n e K J :=
    fun S => riemannianFiberNormSq_repr_of_orthoFrame_cb (I := I) (M := M) g s x S e hn horth
  have hreprR : ∀ S : TensorRSSpace 0 r I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 r x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin r → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 r S n e K J :=
    fun S => riemannianFiberNormSq_repr_of_orthoFrame_cb (I := I) (M := M) g r x S e hn horth
  rw [riemannianFiberNormSq_eq_sum_componentS_sq (I := I) (M := M) g x s e hreprS _ K₀]
  have hWrepr : (∑ P : Fin r → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g x 0 r Wx n e K₀ P) ^ 2) =
      riemannianFiberNormSq (I := I) (M := M) g 0 r x Wx := by
    rw [riemannianFiberNormSq_eq_sum_componentS_sq (I := I) (M := M) g x r e hreprR Wx K₀]
  have hΦrepr : (∑ P : Fin r → Fin n, ∑ J : Fin s → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g x r s Φx n e P J) ^ 2) =
      riemannianFiberNormSq (I := I) (M := M) g r s x Φx := by
    rw [riemannianFiberNormSq_eq_sum_componentRS_sq (I := I) (M := M) g x r s e _hreprRS Φx]
  have hcomp_eq : ∀ J : Fin s → Fin n,
      fiberNormSqComponent (I := I) (M := M) g x 0 s
          (show TensorRSSpace 0 s I x from
            (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φx).comp
              (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from Wx)) n e K₀ J =
        ∑ P : Fin r → Fin n,
          fiberNormSqComponent (I := I) (M := M) g x 0 r Wx n e K₀ P *
            fiberNormSqComponent (I := I) (M := M) g x r s Φx n e P J :=
    fun J => fiberNormSqComponent_comp_eq (I := I) (M := M) g r s x Φx Wx e bse hbse horth K₀ J
  rw [Finset.sum_congr rfl (fun J (_ : J ∈ Finset.univ) => by rw [hcomp_eq J])]
  have hmat := ContinuousLinearMap.finset_sum_mul_sq_le_sum_sq_mul_sum_sq
    (ι := Unit) (κ := Fin r → Fin n) (μ := Fin s → Fin n)
    (B := fun _ (P : Fin r → Fin n) =>
      fiberNormSqComponent (I := I) (M := M) g x 0 r Wx n e K₀ P)
    (A := fun (P : Fin r → Fin n) (J : Fin s → Fin n) =>
      fiberNormSqComponent (I := I) (M := M) g x r s Φx n e P J)
  simpa [hWrepr, hΦrepr, mul_comm, mul_left_comm, mul_assoc] using hmat

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem exists_uniform_riemannianFiberNormSq_operatorFieldApplication_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (Φ : SmoothCcTensor g r s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : SmoothCcTensor g 0 r) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
          ((OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W).toSection x) ≤
        C * riemannianFiberNormSq (I := I) (M := M) g 0 r x (W.toSection x) := by
  obtain ⟨K, hK_nn, hK⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor g r s Φ
  refine ⟨K, hK_nn, fun W x => ?_⟩
  rw [OperatorField.Defs.Spectral.operatorFieldApplication_toSection (I := I) (M := M) g r s Φ W x]
  refine le_trans (riemannianFiberNormSq_comp_le_mul (I := I) (M := M) g r s x
    (Φ.toSection x) (W.toSection x)) ?_
  exact mul_le_mul_of_nonneg_right (hK x)
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 r x (W.toSection x))



end DifferentialGeometry.Analysis.FunctionalAnalysis.TensorField

end
