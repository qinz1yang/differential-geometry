module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.Basic

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Calculus.CovariantDerivative.BilinearLeibniz

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply exists_tangent_orthonormalBasis_with_norm_sum)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Metric.Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

section RicciContractionRemainderLeibnizDiagonal

private def ricciContractionRemainderPermutationValue (i v : ℕ) : ℕ :=
  if v = 0 then i + 1
  else if v = 1 then i + 3
  else if v < i + 2 then v - 2
  else if v = i + 2 then i + 4
  else if v = i + 3 then i + 5
  else if v = i + 4 then i
  else i + 2

private lemma ricciContractionRemainderPermutationValue_lt (i v : ℕ) : ricciContractionRemainderPermutationValue i v < 6 + i := by
  unfold ricciContractionRemainderPermutationValue
  split_ifs <;> omega

private lemma ricciContractionRemainderPermutationValue_eq_sub_two (i v : ℕ) (h2 : 2 ≤ v) (h : v < i + 2) :
    ricciContractionRemainderPermutationValue i v = v - 2 := by
  unfold ricciContractionRemainderPermutationValue
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]

private lemma ricciContractionRemainderPermutationValue_at_order_add_two (i : ℕ) : ricciContractionRemainderPermutationValue i (i + 2) = i + 4 := by
  unfold ricciContractionRemainderPermutationValue
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private lemma ricciContractionRemainderPermutationValue_at_order_add_three (i : ℕ) : ricciContractionRemainderPermutationValue i (i + 3) = i + 5 := by
  unfold ricciContractionRemainderPermutationValue
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private lemma ricciContractionRemainderPermutationValue_at_order_add_four (i : ℕ) : ricciContractionRemainderPermutationValue i (i + 4) = i := by
  unfold ricciContractionRemainderPermutationValue
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

private lemma ricciContractionRemainderPermutationValue_at_order_add_five (i : ℕ) : ricciContractionRemainderPermutationValue i (i + 5) = i + 2 := by
  unfold ricciContractionRemainderPermutationValue
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma decomposeFin_symm_val {m : ℕ} (ρ : Equiv.Perm (Fin m)) (j : Fin (m + 1)) :
    (((Equiv.Perm.decomposeFin.symm (0, ρ)) j : Fin (m + 1)) : ℕ) =
      if h : (j : ℕ) = 0 then 0
      else ((ρ ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin m) : ℕ) + 1 := by
  refine Fin.cases ?_ (fun j' => ?_) j
  · rw [Equiv.Perm.decomposeFin_symm_apply_zero]
    simp
  · rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
    rw [dite_eq_right (by simp [Fin.val_succ] : ¬((Fin.succ j' : Fin (m + 1)) : ℕ) = 0)]
    have harg : (⟨((Fin.succ j' : Fin (m + 1)) : ℕ) - 1,
        by have h1 := (Fin.succ j').isLt; have h2 := j'.isLt; omega⟩ : Fin m) = j' :=
      Fin.ext (by simp)
    rw [harg]
    simp [Fin.val_succ]

private lemma swap_zero_one_val {m : ℕ} (j : Fin (m + 2)) :
    (((Equiv.swap (0 : Fin (m + 2)) 1) j : Fin (m + 2)) : ℕ) =
      if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then 0 else (j : ℕ) := by
  rcases eq_or_ne j 0 with h0 | h0
  · subst h0
    rw [Equiv.swap_apply_left]
    simp
  · rcases eq_or_ne j 1 with h1 | h1
    · subst h1
      rw [Equiv.swap_apply_right]
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      rw [ite_eq_right (fun hv => h0 (Fin.ext (by simpa using hv))),
        ite_eq_right (fun hv => h1 (Fin.ext (by simpa using hv)))]

private lemma ricciContractionRemainderPermutationValue_succ {m : ℕ} (τ : Equiv.Perm (Fin (m + 2))) (i : ℕ)
    (hτ : ∀ j : Fin (m + 2), ((τ j : Fin (m + 2)) : ℕ) = ricciContractionRemainderPermutationValue i (j : ℕ))
    (hm : m = 4 + i) (j : Fin (m + 3)) :
    ((((Equiv.Perm.decomposeFin.symm (0, Equiv.swap (0 : Fin (m + 2)) 1)).trans
          ((Equiv.swap (0 : Fin (m + 3)) 1).trans
            (Equiv.Perm.decomposeFin.symm (0, τ)))) j : Fin (m + 3)) : ℕ) =
      ricciContractionRemainderPermutationValue (i + 1) (j : ℕ) := by
  rw [Equiv.trans_apply, Equiv.trans_apply]
  have hj1 := decomposeFin_symm_val (Equiv.swap (0 : Fin (m + 2)) 1) j
  set j1 : Fin (m + 3) := (Equiv.Perm.decomposeFin.symm (0, Equiv.swap (0 : Fin (m + 2)) 1)) j
    with hj1_def
  have hj2 := swap_zero_one_val (m := m + 1) ((Equiv.swap (0 : Fin (m + 3)) 1) j1)
  set j2 : Fin (m + 3) := (Equiv.swap (0 : Fin (m + 3)) 1) j1 with hj2_def
  have hj2v := swap_zero_one_val (m := m + 1) j1
  have hj3 := decomposeFin_symm_val τ j2
  rw [hj3]
  have hjlt : (j : ℕ) < m + 3 := j.isLt
  by_cases h0 : (j : ℕ) = 0
  · rw [dite_eq_left h0] at hj1
    have hj1v : (j1 : ℕ) = 0 := hj1
    have hj2vv : (j2 : ℕ) = 1 := by rw [hj2_def, hj2v, ite_eq_left hj1v]
    rw [dite_eq_right (by omega)]
    rw [hτ ⟨(j2 : ℕ) - 1, by omega⟩]
    have harg0 : ((⟨(j2 : ℕ) - 1, by omega⟩ : Fin (m + 2)) : ℕ) = 0 := by
      simp [hj2vv]
    rw [harg0]
    unfold ricciContractionRemainderPermutationValue
    rw [ite_eq_left rfl, ite_eq_left h0]
  · rw [dite_eq_right h0] at hj1
    rw [swap_zero_one_val (m := m) ⟨(j : ℕ) - 1, by omega⟩] at hj1
    simp only [] at hj1
    by_cases h1 : (j : ℕ) = 1
    · have hj1v : (j1 : ℕ) = 2 := by
        rw [hj1]
        simp [h1]
      have hj2vv : (j2 : ℕ) = 2 := by
        rw [hj2_def, hj2v, ite_eq_right (by omega), ite_eq_right (by omega), hj1v]
      rw [dite_eq_right (by omega)]
      rw [hτ ⟨(j2 : ℕ) - 1, by omega⟩]
      have harg1 : ((⟨(j2 : ℕ) - 1, by omega⟩ : Fin (m + 2)) : ℕ) = 1 := by
        simp [hj2vv]
      rw [harg1]
      unfold ricciContractionRemainderPermutationValue
      rw [ite_eq_right (by decide : ¬ ((1 : ℕ) = 0)), ite_eq_left rfl, ite_eq_right h0, ite_eq_left h1]
    · by_cases h2 : (j : ℕ) = 2
      · have hj1v : (j1 : ℕ) = 1 := by
          rw [hj1]
          simp [h2]
        have hj2vv : (j2 : ℕ) = 0 := by
          rw [hj2_def, hj2v, ite_eq_right (by omega), ite_eq_left hj1v]
        rw [dite_eq_left hj2vv]
        unfold ricciContractionRemainderPermutationValue
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left (show (j : ℕ) < (i + 1) + 2 by omega)]
        omega
      · have hj1v : (j1 : ℕ) = (j : ℕ) := by
          rw [hj1]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          omega
        have hj2vv : (j2 : ℕ) = (j : ℕ) := by
          rw [hj2_def, hj2v, ite_eq_right (by omega), ite_eq_right (by omega), hj1v]
        rw [dite_eq_right (by omega)]
        rw [hτ ⟨(j2 : ℕ) - 1, by omega⟩]
        have harg : ((⟨(j2 : ℕ) - 1, by omega⟩ : Fin (m + 2)) : ℕ) = (j : ℕ) - 1 := by
          simp [hj2vv]
        rw [harg]
        have hj_ge : 3 ≤ (j : ℕ) := by omega
        unfold ricciContractionRemainderPermutationValue
        rw [ite_eq_right (show ¬ ((j : ℕ) - 1 = 0) by omega),
          ite_eq_right (show ¬ ((j : ℕ) - 1 = 1) by omega), ite_eq_right h0, ite_eq_right h1]
        have hlt : (j : ℕ) - 1 < i + 2 ↔ (j : ℕ) < (i + 1) + 2 := by omega
        have heq2 : (j : ℕ) - 1 = i + 2 ↔ (j : ℕ) = (i + 1) + 2 := by omega
        have heq3 : (j : ℕ) - 1 = i + 3 ↔ (j : ℕ) = (i + 1) + 3 := by omega
        have heq4 : (j : ℕ) - 1 = i + 4 ↔ (j : ℕ) = (i + 1) + 4 := by omega
        simp only [hlt, heq2, heq3, heq4]
        split_ifs <;> omega

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma covGrad_castCcTensorRank (g : SmoothRiemannianMetric I M) (r : ℕ) {a b : ℕ}
    (h : a = b) (W : SmoothCcTensor g r a) :
    CovariantGradient.covGrad (I := I) (M := M) g r b (castCcTensorRank g r h W) =
      castCcTensorRank g r (by omega : a + 1 = b + 1)
        (CovariantGradient.covGrad (I := I) (M := M) g r a W) := by
  subst h
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma rsDomDomCongrSection_comp (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (σ ρ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g r s) :
    DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s σ
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s ρ S) =
      DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s (ρ.trans σ) S := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection, DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection,
    DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection]
  exact rsDomDomCongr_rsDomDomCongr (I := I) (M := M) σ ρ (S.toSection x)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma covGrad_rsDomDomCongrSection (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g r s) :
    CovariantGradient.covGrad (I := I) (M := M) g r s (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s σ S) =
      DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r (s + 1)
        (Equiv.Perm.decomposeFin.symm (0, σ))
        (CovariantGradient.covGrad (I := I) (M := M) g r s S) := by
  classical
  have hrel : ∀ (y : M) (d : Tensor0SSpace r I y),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace s I y from
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s σ S).toSection y) d) =
        ContinuousMultilinearMap.domDomCongr σ
          (Tensor0SSpace.toModel
            ((show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace s I y from S.toSection y) d)) := by
    intro y d
    rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  have hsec : (CovariantGradient.covGrad (I := I) (M := M) g r s
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s σ S)).toSection x =
      tensorRSDomDomCongr (I := I) (M := M) (Equiv.Perm.decomposeFin.symm (0, σ))
        ((CovariantGradient.covGrad (I := I) (M := M) g r s S).toSection x) := by
    apply ContinuousLinearMap.ext
    intro d
    apply Tensor0SSpace.toModel_injective
    change Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (CovariantGradient.covGrad (I := I) (M := M) g r s
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s σ S)).toSection x) d) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          tensorRSDomDomCongr (I := I) (M := M) (Equiv.Perm.decomposeFin.symm (0, σ))
            ((CovariantGradient.covGrad (I := I) (M := M) g r s S).toSection x)) d)
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) (Equiv.Perm.decomposeFin.symm (0, σ))
      ((CovariantGradient.covGrad (I := I) (M := M) g r s S).toSection x) d]
    exact ContinuousMultilinearMap.ext (fun v =>
      Tensor.CovGrad.Permutation.covGrad_rs_toModel_domDomCongr (I := I) (M := M) g r s σ S
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s σ S) hrel x d v)
  rw [hsec, DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma slotExtend_rsDomDomCongrSection (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ρ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g r s) :
    OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s ρ S) =
      DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g (r + 1) (s + 1)
        (Equiv.Perm.decomposeFin.symm (0, ρ))
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s S) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  have hsec : (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s ρ S)).toSection x =
      tensorRSDomDomCongr (I := I) (M := M) (Equiv.Perm.decomposeFin.symm (0, ρ))
        ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s S).toSection x) := by
    apply ContinuousLinearMap.ext
    intro d
    apply Tensor0SSpace.toModel_injective
    change Tensor0SSpace.toModel
        ((show Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s ρ S)).toSection x) d) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          tensorRSDomDomCongr (I := I) (M := M) (Equiv.Perm.decomposeFin.symm (0, ρ))
            ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s S).toSection x)) d)
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) (Equiv.Perm.decomposeFin.symm (0, ρ))
      ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s S).toSection x) d]
    apply ContinuousMultilinearMap.ext
    intro v
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    have hlam : (fun k : Fin (s + 1) => v ((Equiv.Perm.decomposeFin.symm (0, ρ)) k)) =
        Fin.cons (v 0) (fun k : Fin s => v (Fin.succ (ρ k))) := by
      funext k
      refine Fin.cases ?_ (fun k' => ?_) k
      · rw [Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cons_zero]
      · rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
          Fin.cons_succ]
    rw [hlam]
    rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s S).toSection x) d)
        (Fin.cons (v 0) (fun k : Fin s => v (Fin.succ (ρ k)))) =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from S.toSection x)
            ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) d (v 0)))
          (fun k : Fin s => v (Fin.succ (ρ k))) from
      OperatorField.Basic.Spectral.slotExtendFib_apply_eval (I := I) (M := M) r s x
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from S.toSection x)
        d (v 0) (fun k : Fin s => v (Fin.succ (ρ k)))]
    conv_lhs => rw [show v = Fin.cons (v 0) (Matrix.vecTail v) from (Fin.cons_self_tail v).symm]
    rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s ρ S)).toSection x) d)
        (Fin.cons (v 0) (Matrix.vecTail v)) =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s ρ S).toSection x)
            ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) d (v 0)))
          (Matrix.vecTail v) from
      OperatorField.Basic.Spectral.slotExtendFib_apply_eval (I := I) (M := M) r s x
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s ρ S).toSection x)
        d (v 0) (Matrix.vecTail v)]
    rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g r s ρ S).toSection x)
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) d (v 0)))
        (Matrix.vecTail v) =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from S.toSection x)
            ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) d (v 0)))
          (fun k : Fin s => Matrix.vecTail v (ρ k)) from by
      rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply,
        ContinuousMultilinearMap.domDomCongr_apply]]
    rfl
  rw [hsec, DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma covGrad_slotExtend (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) :
    CovariantGradient.covGrad (I := I) (M := M) g (r + 1) (s + 1) (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s Φ) =
      DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g (r + 1) (s + 1 + 1)
        (Equiv.swap (0 : Fin (s + 1 + 1)) 1)
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r (s + 1)
          (CovariantGradient.covGrad (I := I) (M := M) g r s Φ)) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [covGrad_slotExtend_toSection_rsDomDomCongr (I := I) (M := M) g r s Φ x,
    DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma exists_iteratedCovGrad_ricciContractionRemainderArgument_eq (g₀ : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g₀ 0 4) (i : ℕ) :
    ∃ τ : Equiv.Perm (Fin (((4 + i) + 1) + 1)),
      (∀ j : Fin (((4 + i) + 1) + 1),
        ((τ j : Fin (((4 + i) + 1) + 1)) : ℕ) = ricciContractionRemainderPermutationValue i (j : ℕ)) ∧
      CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 V)) =
        castCcTensorRank g₀ 2 (by omega : ((4 + i) + 1) + 1 = 6 + i)
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 (((4 + i) + 1) + 1) τ
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 ((4 + i) + 1)
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 0 (4 + i)
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V)))) := by
  induction i with
  | zero =>
      refine ⟨DeTurckLie.Kernel.pairTraceSlotPermutation, by decide, ?_⟩
      rw [CovariantGradient.iteratedCovGrad_zero, CovariantGradient.iteratedCovGrad_zero]
      rfl
  | succ i ih =>
      obtain ⟨τ, hτ, hEq⟩ := ih
      refine ⟨(Equiv.Perm.decomposeFin.symm
            (0, Equiv.swap (0 : Fin (((4 + i) + 1) + 1)) 1)).trans
          ((Equiv.swap (0 : Fin ((((4 + i) + 1) + 1) + 1)) 1).trans
            (Equiv.Perm.decomposeFin.symm (0, τ))), ?_, ?_⟩
      · intro j
        exact ricciContractionRemainderPermutationValue_succ (m := 4 + i) τ i hτ rfl j
      · rw [CovariantGradient.iteratedCovGrad_succ, hEq]
        rw [covGrad_castCcTensorRank]
        rw [covGrad_rsDomDomCongrSection]
        rw [covGrad_slotExtend (I := I) (M := M) g₀ 1 ((4 + i) + 1)]
        rw [covGrad_slotExtend (I := I) (M := M) g₀ 0 (4 + i)]
        rw [slotExtend_rsDomDomCongrSection]
        rw [rsDomDomCongrSection_comp, rsDomDomCongrSection_comp]
        rw [← CovariantGradient.iteratedCovGrad_succ]
        rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma castCcTensorRank_toModel (g : SmoothRiemannianMetric I M) (r : ℕ) {a b : ℕ}
    (h : a = b) (W : SmoothCcTensor g r a) (x : M) (D : Tensor0SSpace r I x)
    (w : Fin b → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace b I x from
          (castCcTensorRank g r h W).toSection x) D) w =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace a I x from W.toSection x) D)
        (fun q : Fin a => w (Fin.cast h q)) := by
  subst h
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma slotExtend_two_toModel (g₀ : SmoothRiemannianMetric I M) (c : ℕ)
    (S : SmoothCcTensor g₀ 0 c) (x : M) (D : Tensor0SSpace 2 I x)
    (u : Fin ((c + 1) + 1) → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace ((c + 1) + 1) I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 (c + 1)
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 0 c S)).toSection x) D)
        u =
      Tensor0SSpace.toModel D ![u 0, u 1] *
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ c S x
          (fun k : Fin c => u ⟨(k : ℕ) + 2, by omega⟩) := by
  have hu : u = Fin.cons (u 0)
      (Fin.cons (u 1) (fun k : Fin c => u ⟨(k : ℕ) + 2, by omega⟩)) := by
    funext k
    refine Fin.cases rfl (fun k1 => ?_) k
    refine Fin.cases rfl (fun k2 => ?_) k1
    change u (Fin.succ (Fin.succ k2)) = u ⟨(k2 : ℕ) + 2, by omega⟩
    congr 1
  rw [hu]
  refine Eq.trans (GridWindow.BackgroundDecomposition.slotExtend_toModel_cons (I := I) (M := M) g₀ 1 (c + 1)
    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 0 c S) x D
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0))
    (Fin.cons (u 1) (fun k : Fin c => u ⟨(k : ℕ) + 2, by omega⟩))) ?_
  refine Eq.trans (GridWindow.BackgroundDecomposition.slotExtend_toModel_cons (I := I) (M := M) g₀ 0 c S x
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0)))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 1))
    (fun k : Fin c => u ⟨(k : ℕ) + 2, by omega⟩)) ?_
  set t : Tensor0SSpace 0 I x :=
    tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0)))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 1)) with ht_def
  have htval : Tensor0SSpace.toModel t (fun i : Fin 0 => i.elim0) =
      Tensor0SSpace.toModel D ![u 0, u 1] := by
    rw [ht_def]
    rw [Multilinear.Bundle.tensor0S_curry_toModel_apply (I := I) (M := M)
      (T := tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0))) (v0 := u 1)
      (vs := fun i : Fin 0 => i.elim0)]
    rw [Multilinear.Bundle.tensor0S_curry_toModel_apply (I := I) (M := M)
      (T := D) (v0 := u 0) (vs := Fin.cons (u 1) (fun i : Fin 0 => i.elim0))]
    refine congrArg _ ?_
    funext k
    refine Fin.cases rfl (fun i => ?_) k
    refine Fin.cases rfl (fun i2 => i2.elim0) i
  have hdecomp := tensor0S_zero_rank_decomp_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) x t
  rw [htval] at hdecomp
  rw [hdecomp, map_smul]
  rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma iteratedCovGrad_ricciContractionRemainderArgument_toModel (g₀ : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g₀ 0 4) (i : ℕ) (x : M) (D : Tensor0SSpace 2 I x)
    (w : Fin (6 + i) → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace (6 + i) I x from
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 V))).toSection x) D)
        w =
      Tensor0SSpace.toModel D ![w ⟨i + 1, by omega⟩, w ⟨i + 3, by omega⟩] *
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ (4 + i) (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V) x
          (fun q : Fin (4 + i) =>
            w ⟨ricciContractionRemainderPermutationValue i ((q : ℕ) + 2),
              ricciContractionRemainderPermutationValue_lt i _⟩) := by
  classical
  obtain ⟨τ, hτ, hEq⟩ := exists_iteratedCovGrad_ricciContractionRemainderArgument_eq (I := I) (M := M) g₀ V i
  rw [hEq]
  rw [castCcTensorRank_toModel (I := I) (M := M) g₀ 2
    (by omega : ((4 + i) + 1) + 1 = 6 + i)
    (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 (((4 + i) + 1) + 1) τ
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 ((4 + i) + 1)
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 0 (4 + i)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V)))) x D w]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace (((4 + i) + 1) + 1) I x from
      (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 (((4 + i) + 1) + 1) τ
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 ((4 + i) + 1)
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 0 (4 + i)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V)))).toSection x) D) =
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace (((4 + i) + 1) + 1) I x from
        tensorRSDomDomCongr (I := I) (M := M) τ
          ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 ((4 + i) + 1)
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 0 (4 + i)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V))).toSection x)) D) from by
    rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection]]
  rw [toModel_rsDomDomCongr_apply (I := I) (M := M) τ
    ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 ((4 + i) + 1)
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 0 (4 + i)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V))).toSection x) D]
  change (ContinuousMultilinearMap.domDomCongr τ
      (Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace (((4 + i) + 1) + 1) I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 ((4 + i) + 1)
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 0 (4 + i)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V))).toSection x) D)))
      (fun q : Fin (((4 + i) + 1) + 1) =>
        w (Fin.cast (by omega : ((4 + i) + 1) + 1 = 6 + i) q)) = _
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun k : Fin (((4 + i) + 1) + 1) =>
      (fun q : Fin (((4 + i) + 1) + 1) =>
        w (Fin.cast (by omega : ((4 + i) + 1) + 1 = 6 + i) q)) (τ k)) =
      (fun k : Fin (((4 + i) + 1) + 1) =>
        w (Fin.cast (by omega : ((4 + i) + 1) + 1 = 6 + i) (τ k)))
      from rfl]
  rw [slotExtend_two_toModel (I := I) (M := M) g₀ (4 + i)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V) x D
    (fun k : Fin (((4 + i) + 1) + 1) =>
      w (Fin.cast (by omega : ((4 + i) + 1) + 1 = 6 + i) (τ k)))]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg _ ?_
    funext k
    fin_cases k
    · change w (Fin.cast _ (τ 0)) = w ⟨i + 1, _⟩
      congr 1
      refine Fin.ext ?_
      rw [Fin.val_cast, hτ 0]
      rfl
    · change w (Fin.cast _ (τ 1)) = w ⟨i + 3, _⟩
      congr 1
      refine Fin.ext ?_
      rw [Fin.val_cast, hτ 1]
      rfl
  · refine congrArg _ ?_
    funext q
    congr 1
    refine Fin.ext ?_
    rw [Fin.val_cast, hτ ⟨(q : ℕ) + 2, by have := q.isLt; omega⟩]

private def slotExtendIteratedPointwise (g : SmoothRiemannianMetric I M) (b c : ℕ) (x : M)
    (A : Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x) :
    ∀ w : ℕ, Tensor0SSpace (b + w) I x →L[ℝ] Tensor0SSpace (c + w) I x
  | 0 => A
  | (w + 1) => OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) (b + w) (c + w) x
      (slotExtendIteratedPointwise g b c x A w)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma operatorFieldApplicationLeibnizPsi_diag_toSection (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) (i : ℕ) (x : M) :
    ((operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i i).toSection x :
        Tensor0SSpace (b + i) I x →L[ℝ] Tensor0SSpace (c + i) I x) =
      slotExtendIteratedPointwise (I := I) (M := M) g b c x
        (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      have hdiag : operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) (i + 1) =
          OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (b + i) (c + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i i) := by
        rw [operatorFieldApplicationLeibnizPsi_succ_succ_eq (I := I) (M := M) g b c Φ i i]
        rw [ite_eq_right (by omega : ¬ (i + 1 < i + 1)), zero_add]
      rw [hdiag]
      rw [show (slotExtendIteratedPointwise (I := I) (M := M) g b c x
            (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x) (i + 1)) =
          OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) (b + i) (c + i) x
            (slotExtendIteratedPointwise (I := I) (M := M) g b c x
              (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x) i)
          from rfl]
      rw [← ih]
      rfl

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma secondMetricPairTraceOperator_toModel (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (Z : Tensor0SSpace 6 I x) (v : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 6 I x →L[ℝ] Tensor0SSpace 2 I x from
          (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁).toSection x) Z)
        (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j)) =
      ∑ b : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel Z
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x a x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x a x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g₁ x b x))
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (smoothOrthoFrame (I := I) g₁ x b x))
                  (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j)))))) := by
  classical
  rw [show ((show Tensor0SSpace 6 I x →L[ℝ] Tensor0SSpace 2 I x from
      (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁).toSection x) Z) =
      CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₁ 2 x
        (CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₁ 4 x Z) from by
    rw [show GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁ =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 6 4 2
          (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2)
          (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 4) from rfl]
    rw [OperatorField.operatorFieldComposition_toSection]
    rfl]
  rw [cometricDoubleTraceFib_toModel (I := I) g₁ 2 x]
  refine Eq.trans (modelDoubleTrace_apply (E := E) 2 (CometricDoubleTrace.cometricLmodel (I := I) g₁ x)
    (Tensor0SSpace.toModel (CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₁ 4 x Z))
    (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j))) ?_
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₁ x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel (CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₁ 4 x Z))
    (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cometricDoubleTraceFib_toModel (I := I) g₁ 4 x Z]
  rw [modelDoubleTrace_apply (E := E) 4 (CometricDoubleTrace.cometricLmodel (I := I) g₁ x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₁ x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel Z)
    (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g₁ x b x))
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x b x))
        (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j))))]

private def secondMetricPairTraceFrameTuple (g₁ : SmoothRiemannianMetric I M) (x : M) (i : ℕ)
    (u : Fin (2 + i) → TangentSpace I x) (a b : Fin (Module.finrank ℝ E)) :
    Fin (6 + i) → E := fun k =>
  if h : (k : ℕ) < i then
    tangentSpaceModelContinuousLinearEquiv (I := I) x (u ⟨(k : ℕ), by omega⟩)
  else if (k : ℕ) = i ∨ (k : ℕ) = i + 1 then
    tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x)
  else if (k : ℕ) = i + 2 ∨ (k : ℕ) = i + 3 then
    tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)
  else if (k : ℕ) = i + 4 then
    tangentSpaceModelContinuousLinearEquiv (I := I) x (u ⟨i, by omega⟩)
  else tangentSpaceModelContinuousLinearEquiv (I := I) x (u ⟨i + 1, by omega⟩)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma secondMetricPairTraceFrameTuple_zero (g₁ : SmoothRiemannianMetric I M) (x : M)
    (u : Fin 2 → TangentSpace I x) (a b : Fin (Module.finrank ℝ E)) :
    secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x 0 u a b =
      Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x a x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x a x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x b x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x b x))
              (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (u j))))) := by
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma secondMetricPairTraceFrameTuple_succ (g₁ : SmoothRiemannianMetric I M) (x : M) (w : ℕ)
    (u : Fin (2 + (w + 1)) → TangentSpace I x) (a b : Fin (Module.finrank ℝ E)) :
    secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x (w + 1) u a b =
      Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (u 0))
        (secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x w (fun k => u (Fin.succ k)) a b) := by
  funext k
  refine Fin.cases ?_ (fun k' => ?_) k
  · change secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x (w + 1) u a b 0 =
      tangentSpaceModelContinuousLinearEquiv (I := I) x (u 0)
    unfold secondMetricPairTraceFrameTuple
    rw [dite_eq_left (by simp : ((0 : Fin (6 + (w + 1))) : ℕ) < w + 1)]
    exact congrArg u (Fin.ext (by simp))
  · change secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x (w + 1) u a b
        (Fin.succ k') =
      secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x w
        (fun k => u (Fin.succ k)) a b k'
    unfold secondMetricPairTraceFrameTuple
    by_cases h1 : (k' : ℕ) < w
    · rw [dite_eq_left (show ((Fin.succ k' : Fin (6 + (w + 1))) : ℕ) < w + 1 by
        simp only [Fin.val_succ]; omega), dite_eq_left h1]
      beta_reduce
      exact congrArg u (Fin.ext (by simp [Fin.val_succ]))
    · rw [dite_eq_right (show ¬ ((Fin.succ k' : Fin (6 + (w + 1))) : ℕ) < w + 1 by
        simp only [Fin.val_succ]; omega), dite_eq_right h1]
      by_cases h2 : (k' : ℕ) = w ∨ (k' : ℕ) = w + 1
      · rw [ite_eq_left (show ((Fin.succ k' : Fin (6 + (w + 1))) : ℕ) = (w + 1) ∨
            ((Fin.succ k' : Fin (6 + (w + 1))) : ℕ) = (w + 1) + 1 by
          simp only [Fin.val_succ]; omega), ite_eq_left h2]
      · rw [ite_eq_right (show ¬ (((Fin.succ k' : Fin (6 + (w + 1))) : ℕ) = (w + 1) ∨
            ((Fin.succ k' : Fin (6 + (w + 1))) : ℕ) = (w + 1) + 1) by
          simp only [Fin.val_succ]; omega), ite_eq_right h2]
        by_cases h3 : (k' : ℕ) = w + 2 ∨ (k' : ℕ) = w + 3
        · rw [ite_eq_left (show ((Fin.succ k' : Fin (6 + (w + 1))) : ℕ) = (w + 1) + 2 ∨
              ((Fin.succ k' : Fin (6 + (w + 1))) : ℕ) = (w + 1) + 3 by
            simp only [Fin.val_succ]; omega), ite_eq_left h3]
        · rw [ite_eq_right (show ¬ (((Fin.succ k' : Fin (6 + (w + 1))) : ℕ) = (w + 1) + 2 ∨
              ((Fin.succ k' : Fin (6 + (w + 1))) : ℕ) = (w + 1) + 3) by
            simp only [Fin.val_succ]; omega), ite_eq_right h3]
          by_cases h4 : (k' : ℕ) = w + 4
          · rw [ite_eq_left (show ((Fin.succ k' : Fin (6 + (w + 1))) : ℕ) = (w + 1) + 4 by
              simp only [Fin.val_succ]; omega), ite_eq_left h4]
            beta_reduce
            exact congrArg u (Fin.ext (by simp))
          · rw [ite_eq_right (show ¬ ((Fin.succ k' : Fin (6 + (w + 1))) : ℕ) = (w + 1) + 4 by
              simp only [Fin.val_succ]; omega), ite_eq_right h4]
            beta_reduce
            exact congrArg u (Fin.ext (by simp))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma slotExtendIteratedPointwise_secondMetricPairTraceOperator_toModel (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    ∀ (i : ℕ) (Y : Tensor0SSpace (6 + i) I x) (u : Fin (2 + i) → TangentSpace I x),
    Tensor0SSpace.toModel
        (slotExtendIteratedPointwise (I := I) (M := M) g₀ 6 2 x
          (show Tensor0SSpace 6 I x →L[ℝ] Tensor0SSpace 2 I x from
            (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁).toSection x) i Y)
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (u k)) =
      ∑ b : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel Y (secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x i u a b)
  | 0, Y, u => by
      rw [show slotExtendIteratedPointwise (I := I) (M := M) g₀ 6 2 x
          (show Tensor0SSpace 6 I x →L[ℝ] Tensor0SSpace 2 I x from
            (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁).toSection x) 0 Y =
          (show Tensor0SSpace 6 I x →L[ℝ] Tensor0SSpace 2 I x from
            (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁).toSection x) Y from rfl]
      rw [secondMetricPairTraceOperator_toModel (I := I) (M := M) g₀ g₁ x Y u]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [secondMetricPairTraceFrameTuple_zero (I := I) (M := M) g₁ x u a b]
  | (w + 1), Y, u => by
      have hu : (fun k : Fin (2 + (w + 1)) =>
          tangentSpaceModelContinuousLinearEquiv (I := I) x (u k)) =
          Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (u 0))
            (fun k : Fin (2 + w) =>
              tangentSpaceModelContinuousLinearEquiv (I := I) x (u (Fin.succ k))) := by
        funext k
        exact Fin.cases rfl (fun k' => rfl) k
      rw [show slotExtendIteratedPointwise (I := I) (M := M) g₀ 6 2 x
          (show Tensor0SSpace 6 I x →L[ℝ] Tensor0SSpace 2 I x from
            (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁).toSection x) (w + 1) Y =
          OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) (6 + w) (2 + w) x
            (slotExtendIteratedPointwise (I := I) (M := M) g₀ 6 2 x
              (show Tensor0SSpace 6 I x →L[ℝ] Tensor0SSpace 2 I x from
                (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁).toSection x) w) Y from rfl]
      rw [hu]
      refine Eq.trans (OperatorField.Basic.Spectral.slotExtendFib_apply_eval (I := I) (M := M) (6 + w) (2 + w) x
        (slotExtendIteratedPointwise (I := I) (M := M) g₀ 6 2 x
          (show Tensor0SSpace 6 I x →L[ℝ] Tensor0SSpace 2 I x from
            (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁).toSection x) w)
        Y (tangentSpaceModelContinuousLinearEquiv (I := I) x (u 0))
        (fun k : Fin (2 + w) =>
          tangentSpaceModelContinuousLinearEquiv (I := I) x (u (Fin.succ k)))) ?_
      refine Eq.trans (slotExtendIteratedPointwise_secondMetricPairTraceOperator_toModel g₀ g₁ x w
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (6 + w) x) Y
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (u 0)))
        (fun k : Fin (2 + w) => u (Fin.succ k))) ?_
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      refine Eq.trans (Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
        (T := Y) (v0 := u 0)
        (vs := secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x w
          (fun k => u (Fin.succ k)) a b)) ?_
      refine congrArg _ ?_
      exact (secondMetricPairTraceFrameTuple_succ (I := I) (M := M) g₁ x w u a b).symm

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma metricComparisonEndomorphism_frame_sum (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (v z : TangentSpace I x) :
    ∑ a : Fin (Module.finrank ℝ E),
        g₀.inner x v (smoothOrthoFrame (I := I) g₁ x a x) *
          g₀.inner x z (smoothOrthoFrame (I := I) g₁ x a x) =
      g₀.inner x v (metricComparisonEndomorphism (I := I) g₀ g₁ x z) := by
  classical
  have hg1w : ∀ u : TangentSpace I x,
      g₁.inner x (metricComparisonEndomorphism (I := I) g₀ g₁ x z) u = g₀.inner x z u := by
    intro u
    rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_inner]
    rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x)
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x z) u =
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x z) u from rfl]
    rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
  have hrepr := Geometry.Curvature.smoothOrthoFrame_parseval_expand (I := I) (M := M) g₁ x
    (metricComparisonEndomorphism (I := I) g₀ g₁ x z)
  conv_rhs => rw [hrepr]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]
  have hcoef : g₁.inner x (smoothOrthoFrame (I := I) g₁ x a x)
      (metricComparisonEndomorphism (I := I) g₀ g₁ x z) =
      g₀.inner x z (smoothOrthoFrame (I := I) g₁ x a x) := by
    rw [g₁.symm x (smoothOrthoFrame (I := I) g₁ x a x)
      (metricComparisonEndomorphism (I := I) g₀ g₁ x z)]
    exact hg1w (smoothOrthoFrame (I := I) g₁ x a x)
  rw [hcoef]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma metricComparisonEndomorphism_sq_le (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    {δ₀ δ : ℝ} (hδ₀ : δ₀ < 1) (hδ_le : δ ≤ δ₀) (hδ0 : 0 ≤ δ)
    (hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
    (x : M) (u : TangentSpace I x) :
    g₀.inner x (metricComparisonEndomorphism (I := I) g₀ g₁ x u) (metricComparisonEndomorphism (I := I) g₀ g₁ x u) ≤
      (1 / (1 - δ₀)) ^ 2 * g₀.inner x u u := by
  have h1δ : (0 : ℝ) < 1 - δ := by linarith
  have h1δ₀ : (0 : ℝ) < 1 - δ₀ := by linarith
  have hs := sqrt_inner_metricComparisonEndomorphism_le (I := I) (M := M) g₀ g₁
    (fun y => ccTensorBilinSymm (I := I) g₀ P y) htie
    (show δ < 1 from by linarith) hδ0 hbound x u
  have h0T : 0 ≤ g₀.inner x (metricComparisonEndomorphism (I := I) g₀ g₁ x u)
      (metricComparisonEndomorphism (I := I) g₀ g₁ x u) :=
    DifferentialGeometry.metric_inner_self_nonneg (I := I) (M := M) g₀ x _
  have h0u : 0 ≤ g₀.inner x u u :=
    DifferentialGeometry.metric_inner_self_nonneg (I := I) (M := M) g₀ x u
  have hinv : 1 / (1 - δ) ≤ 1 / (1 - δ₀) := by
    rw [div_le_div_iff₀ h1δ h1δ₀]
    linarith
  have hsq := Real.sq_sqrt h0T
  have hsqu := Real.sq_sqrt h0u
  have h1 : Real.sqrt (g₀.inner x (metricComparisonEndomorphism (I := I) g₀ g₁ x u)
      (metricComparisonEndomorphism (I := I) g₀ g₁ x u)) ≤
      (1 / (1 - δ₀)) * Real.sqrt (g₀.inner x u u) :=
    le_trans hs (mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _))
  calc g₀.inner x (metricComparisonEndomorphism (I := I) g₀ g₁ x u)
         (metricComparisonEndomorphism (I := I) g₀ g₁ x u)
      = Real.sqrt (g₀.inner x (metricComparisonEndomorphism (I := I) g₀ g₁ x u)
          (metricComparisonEndomorphism (I := I) g₀ g₁ x u)) ^ 2 := hsq.symm
    _ ≤ ((1 / (1 - δ₀)) * Real.sqrt (g₀.inner x u u)) ^ 2 := by
        nlinarith [h1, Real.sqrt_nonneg (g₀.inner x (metricComparisonEndomorphism (I := I) g₀ g₁ x u)
          (metricComparisonEndomorphism (I := I) g₀ g₁ x u))]
    _ = (1 / (1 - δ₀)) ^ 2 * g₀.inner x u u := by
        rw [mul_pow, hsqu]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma metricComparisonEndomorphism_frame_sum_sq_le (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    {δ₀ δ : ℝ} (hδ₀ : δ₀ < 1) (hδ_le : δ ≤ δ₀) (hδ0 : 0 ≤ δ)
    (hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
    (x : M) {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g₀.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hpars : ∀ v : TangentSpace I x,
      ∑ i : Fin n, g₀.inner x (e i) v ^ 2 = g₀.inner x v v)
    (B : Fin n → ℝ) :
    ∑ r : Fin n,
        (∑ p : Fin n, g₀.inner x (e r) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) * B p) ^ 2 ≤
      (1 / (1 - δ₀)) ^ 2 * ∑ p : Fin n, (B p) ^ 2 := by
  classical
  set u : TangentSpace I x := ∑ p : Fin n, B p • e p with hu_def
  have hlin : ∀ r : Fin n,
      (∑ p : Fin n, g₀.inner x (e r) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) * B p) =
        g₀.inner x (e r) (metricComparisonEndomorphism (I := I) g₀ g₁ x u) := by
    intro r
    rw [hu_def, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl (fun r _ => by rw [hlin r])]
  rw [hpars (metricComparisonEndomorphism (I := I) g₀ g₁ x u)]
  have hone : ∀ w : TangentSpace I x,
      g₀.inner x w u = ∑ q : Fin n, B q * g₀.inner x w (e q) := by
    intro w
    rw [hu_def, map_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [map_smul, smul_eq_mul]
  have htwo : ∀ q : Fin n, g₀.inner x u (e q) = B q := by
    intro q
    rw [g₀.symm x u (e q), hone (e q)]
    rw [Finset.sum_congr rfl (fun p (_ : p ∈ Finset.univ) => by
      rw [horth q p] :
      ∀ p ∈ Finset.univ, B p * g₀.inner x (e q) (e p) =
        B p * (if q = p then (1 : ℝ) else 0))]
    rw [Finset.sum_eq_single q (fun p _ hp => by rw [ite_eq_right (fun hqp => hp hqp.symm), mul_zero])
      (fun hq => absurd (Finset.mem_univ q) hq)]
    rw [ite_eq_left rfl, mul_one]
  have hnorm : g₀.inner x u u = ∑ p : Fin n, (B p) ^ 2 := by
    calc g₀.inner x u u = ∑ q : Fin n, B q * g₀.inner x u (e q) := hone u
      _ = ∑ p : Fin n, (B p) ^ 2 := Finset.sum_congr rfl fun q _ => by rw [htwo q]; ring
  rw [← hnorm]
  exact metricComparisonEndomorphism_sq_le (I := I) (M := M) g₀ g₁ P htie hδ₀ hδ_le hδ0 hbound x u

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensor0SModel_update_sum {m : ℕ} (Zm : Tensor0SModel m ℝ E)
    (w : Fin m → E) (t : Fin m) (d : ℕ) (c : Fin d → ℝ) (u : Fin d → E) :
    Zm (Function.update w t (∑ j, c j • u j)) =
      ∑ j, c j * Zm (Function.update w t (u j)) := by
  classical
  have hgen : ∀ ss : Finset (Fin d),
      Zm (Function.update w t (∑ j ∈ ss, c j • u j)) =
        ∑ j ∈ ss, c j * Zm (Function.update w t (u j)) := by
    intro ss
    induction ss using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        rw [show (0 : E) = ((0 : ℝ) • (0 : E)) from (zero_smul ℝ (0 : E)).symm]
        rw [ContinuousMultilinearMap.map_update_smul]
        rw [zero_smul]
    | @insert a ss ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        rw [ContinuousMultilinearMap.map_update_add]
        rw [ih]
        congr 1
        rw [ContinuousMultilinearMap.map_update_smul]
        rw [smul_eq_mul]
  exact hgen Finset.univ

private def ricciContractionRemainderFrameIndex (i : ℕ) {n : ℕ} (J : Fin (2 + i) → Fin n) (p q : Fin n) :
    Fin (4 + i) → Fin n := fun t =>
  if h : (t : ℕ) < 2 + i then J ⟨(t : ℕ), h⟩
  else if (t : ℕ) = 2 + i then p
  else q

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma secondMetricPairTraceFrameTuple_apply_initial (g₁ : SmoothRiemannianMetric I M) (x : M) (i : ℕ)
    (u : Fin (2 + i) → TangentSpace I x) (a b : Fin (Module.finrank ℝ E))
    (t : Fin (6 + i)) (h : (t : ℕ) < i) :
    secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x i u a b t =
      tangentSpaceModelContinuousLinearEquiv (I := I) x (u ⟨(t : ℕ), by omega⟩) := by
  unfold secondMetricPairTraceFrameTuple
  with_unfolding_all rw [dite_eq_left h]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma secondMetricPairTraceFrameTuple_apply_firstFrame (g₁ : SmoothRiemannianMetric I M) (x : M) (i : ℕ)
    (u : Fin (2 + i) → TangentSpace I x) (a b : Fin (Module.finrank ℝ E))
    (t : Fin (6 + i)) (h : (t : ℕ) = i ∨ (t : ℕ) = i + 1) :
    secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x i u a b t =
      tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g₁ x a x) := by
  unfold secondMetricPairTraceFrameTuple
  with_unfolding_all rw [dite_eq_right (by omega), ite_eq_left h]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma secondMetricPairTraceFrameTuple_apply_secondFrame (g₁ : SmoothRiemannianMetric I M) (x : M) (i : ℕ)
    (u : Fin (2 + i) → TangentSpace I x) (a b : Fin (Module.finrank ℝ E))
    (t : Fin (6 + i)) (h : (t : ℕ) = i + 2 ∨ (t : ℕ) = i + 3) :
    secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x i u a b t =
      tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g₁ x b x) := by
  unfold secondMetricPairTraceFrameTuple
  with_unfolding_all rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma secondMetricPairTraceFrameTuple_apply_firstInput (g₁ : SmoothRiemannianMetric I M) (x : M) (i : ℕ)
    (u : Fin (2 + i) → TangentSpace I x) (a b : Fin (Module.finrank ℝ E))
    (t : Fin (6 + i)) (h : (t : ℕ) = i + 4) :
    secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x i u a b t =
      tangentSpaceModelContinuousLinearEquiv (I := I) x (u ⟨i, by omega⟩) := by
  unfold secondMetricPairTraceFrameTuple
  with_unfolding_all rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma secondMetricPairTraceFrameTuple_apply_secondInput (g₁ : SmoothRiemannianMetric I M) (x : M) (i : ℕ)
    (u : Fin (2 + i) → TangentSpace I x) (a b : Fin (Module.finrank ℝ E))
    (t : Fin (6 + i)) (h : i + 5 ≤ (t : ℕ)) :
    secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x i u a b t =
      tangentSpaceModelContinuousLinearEquiv (I := I) x (u ⟨i + 1, by omega⟩) := by
  unfold secondMetricPairTraceFrameTuple
  with_unfolding_all
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma secondMetricPairTraceFrameTuple_ricciContractionPermutation_eq_update (g₁ : SmoothRiemannianMetric I M) (x : M) (i : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x) (J : Fin (2 + i) → Fin n)
    (a b : Fin (Module.finrank ℝ E)) :
    (fun q' : Fin (4 + i) =>
        secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x i (fun k => e (J k)) a b
          ⟨ricciContractionRemainderPermutationValue i ((q' : ℕ) + 2),
            ricciContractionRemainderPermutationValue_lt i ((q' : ℕ) + 2)⟩) =
      Function.update
        (Function.update
          (fun t : Fin (4 + i) =>
            if h : (t : ℕ) < 2 + i then
              tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J ⟨(t : ℕ), h⟩))
            else (0 : E))
          ⟨2 + i, by omega⟩
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x a x)))
        ⟨3 + i, by omega⟩
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x b x)) := by
  classical
  funext t
  rw [Function.update_apply, Function.update_apply]
  by_cases h3 : (t : ℕ) = 3 + i
  · rw [ite_eq_left (Fin.ext h3 : t = ⟨3 + i, by omega⟩)]
    have hidx : (⟨ricciContractionRemainderPermutationValue i ((t : ℕ) + 2),
        ricciContractionRemainderPermutationValue_lt i ((t : ℕ) + 2)⟩ : Fin (6 + i)) =
        ⟨i + 2, by omega⟩ := by
      refine Fin.ext ?_
      change ricciContractionRemainderPermutationValue i ((t : ℕ) + 2) = i + 2
      rw [show (t : ℕ) + 2 = i + 5 from by omega]
      exact ricciContractionRemainderPermutationValue_at_order_add_five i
    rw [hidx]
    exact secondMetricPairTraceFrameTuple_apply_secondFrame (I := I) (M := M) g₁ x i (fun k => e (J k)) a b _ (Or.inl rfl)
  · rw [ite_eq_right (fun ht' => h3 (by rw [ht']))]
    by_cases h2 : (t : ℕ) = 2 + i
    · rw [ite_eq_left (Fin.ext h2 : t = ⟨2 + i, by omega⟩)]
      have hidx : (⟨ricciContractionRemainderPermutationValue i ((t : ℕ) + 2),
          ricciContractionRemainderPermutationValue_lt i ((t : ℕ) + 2)⟩ : Fin (6 + i)) =
          ⟨i, by omega⟩ := by
        refine Fin.ext ?_
        change ricciContractionRemainderPermutationValue i ((t : ℕ) + 2) = i
        rw [show (t : ℕ) + 2 = i + 4 from by omega]
        exact ricciContractionRemainderPermutationValue_at_order_add_four i
      rw [hidx]
      exact secondMetricPairTraceFrameTuple_apply_firstFrame (I := I) (M := M) g₁ x i (fun k => e (J k)) a b _ (Or.inl rfl)
    · rw [ite_eq_right (fun ht' => h2 (by rw [ht']))]
      have ht : (t : ℕ) < 2 + i := by have := t.isLt; omega
      with_unfolding_all rw [dite_eq_left ht]
      by_cases hlt : (t : ℕ) < i
      · have hidx : (⟨ricciContractionRemainderPermutationValue i ((t : ℕ) + 2),
            ricciContractionRemainderPermutationValue_lt i ((t : ℕ) + 2)⟩ : Fin (6 + i)) =
            ⟨(t : ℕ), by omega⟩ := by
          refine Fin.ext ?_
          change ricciContractionRemainderPermutationValue i ((t : ℕ) + 2) = (t : ℕ)
          rw [ricciContractionRemainderPermutationValue_eq_sub_two i ((t : ℕ) + 2) (by omega) (by omega)]
          omega
        rw [hidx]
        rw [secondMetricPairTraceFrameTuple_apply_initial (I := I) (M := M) g₁ x i (fun k => e (J k)) a b _
          (show ((⟨(t : ℕ), by omega⟩ : Fin (6 + i)) : ℕ) < i from hlt)]
      · by_cases hi : (t : ℕ) = i
        · have hidx : (⟨ricciContractionRemainderPermutationValue i ((t : ℕ) + 2),
              ricciContractionRemainderPermutationValue_lt i ((t : ℕ) + 2)⟩ : Fin (6 + i)) =
              ⟨i + 4, by omega⟩ := by
            refine Fin.ext ?_
            change ricciContractionRemainderPermutationValue i ((t : ℕ) + 2) = i + 4
            rw [show (t : ℕ) + 2 = i + 2 from by omega]
            exact ricciContractionRemainderPermutationValue_at_order_add_two i
          rw [hidx]
          rw [secondMetricPairTraceFrameTuple_apply_firstInput (I := I) (M := M) g₁ x i (fun k => e (J k)) a b _ rfl]
          exact congrArg e (congrArg J (Fin.ext hi.symm))
        · have hi1 : (t : ℕ) = i + 1 := by omega
          have hidx : (⟨ricciContractionRemainderPermutationValue i ((t : ℕ) + 2),
              ricciContractionRemainderPermutationValue_lt i ((t : ℕ) + 2)⟩ : Fin (6 + i)) =
              ⟨i + 5, by omega⟩ := by
            refine Fin.ext ?_
            change ricciContractionRemainderPermutationValue i ((t : ℕ) + 2) = i + 5
            rw [show (t : ℕ) + 2 = i + 3 from by omega]
            exact ricciContractionRemainderPermutationValue_at_order_add_three i
          rw [hidx]
          rw [secondMetricPairTraceFrameTuple_apply_secondInput (I := I) (M := M) g₁ x i (fun k => e (J k)) a b _
            (le_refl (i + 5))]
          exact congrArg e (congrArg J (Fin.ext hi1.symm))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma frameIndexUpdates_eq_ricciContractionRemainderFrameIndex (x : M) (i : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x) (J : Fin (2 + i) → Fin n) (p q : Fin n) :
    Function.update
        (Function.update
          (fun t : Fin (4 + i) =>
            if h : (t : ℕ) < 2 + i then
              tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J ⟨(t : ℕ), h⟩))
            else (0 : E))
          ⟨2 + i, by omega⟩ (tangentSpaceModelContinuousLinearEquiv (I := I) x (e p)))
        ⟨3 + i, by omega⟩ (tangentSpaceModelContinuousLinearEquiv (I := I) x (e q)) =
      fun t : Fin (4 + i) => tangentSpaceModelContinuousLinearEquiv (I := I) x
        (e (ricciContractionRemainderFrameIndex i J p q t)) := by
  classical
  funext t
  rw [Function.update_apply, Function.update_apply]
  unfold ricciContractionRemainderFrameIndex
  by_cases h3 : (t : ℕ) = 3 + i
  · rw [ite_eq_left (Fin.ext h3 : t = ⟨3 + i, by omega⟩), dite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (fun ht' => h3 (by rw [ht']))]
    by_cases h2 : (t : ℕ) = 2 + i
    · rw [ite_eq_left (Fin.ext h2 : t = ⟨2 + i, by omega⟩), dite_eq_right (by omega), ite_eq_left h2]
    · rw [ite_eq_right (fun ht' => h2 (by rw [ht']))]
      have ht : (t : ℕ) < 2 + i := by have := t.isLt; omega
      with_unfolding_all rw [dite_eq_left ht, dite_eq_left ht]

private lemma ricciContractionRemainderFrameIndex_apply_initial (i : ℕ) {n : ℕ} (J : Fin (2 + i) → Fin n) (p q : Fin n)
    (t : Fin (4 + i)) (h : (t : ℕ) < 2 + i) :
    ricciContractionRemainderFrameIndex i J p q t = J ⟨(t : ℕ), h⟩ := by
  unfold ricciContractionRemainderFrameIndex
  rw [dite_eq_left h]

private lemma ricciContractionRemainderFrameIndex_apply_penultimate (i : ℕ) {n : ℕ} (J : Fin (2 + i) → Fin n) (p q : Fin n)
    (t : Fin (4 + i)) (h : (t : ℕ) = 2 + i) :
    ricciContractionRemainderFrameIndex i J p q t = p := by
  unfold ricciContractionRemainderFrameIndex
  rw [dite_eq_right (by omega), ite_eq_left h]

private lemma ricciContractionRemainderFrameIndex_apply_last (i : ℕ) {n : ℕ} (J : Fin (2 + i) → Fin n) (p q : Fin n)
    (t : Fin (4 + i)) (h2 : ¬ (t : ℕ) < 2 + i) (h3 : ¬ (t : ℕ) = 2 + i) :
    ricciContractionRemainderFrameIndex i J p q t = q := by
  unfold ricciContractionRemainderFrameIndex
  rw [dite_eq_right h2, ite_eq_right h3]

private lemma doubleFrameSum_reindex {d m : ℕ} (A B : Fin d → ℝ) (C D : Fin m → Fin d → ℝ)
    (Z : Fin m → Fin m → ℝ) :
    (∑ bb : Fin d, ∑ aa : Fin d, (A aa * B bb) *
        ∑ q : Fin m, C q bb * ∑ p : Fin m, D p aa * Z p q) =
      ∑ q : Fin m, (∑ bb : Fin d, B bb * C q bb) *
        ∑ p : Fin m, (∑ aa : Fin d, A aa * D p aa) * Z p q := by
  classical
  calc (∑ bb : Fin d, ∑ aa : Fin d, (A aa * B bb) *
        ∑ q : Fin m, C q bb * ∑ p : Fin m, D p aa * Z p q)
      = ∑ bb : Fin d, ∑ aa : Fin d, ∑ q : Fin m, ∑ p : Fin m,
          (A aa * B bb) * (C q bb * (D p aa * Z p q)) := by
        refine Finset.sum_congr rfl fun bb _ => Finset.sum_congr rfl fun aa _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ bb : Fin d, ∑ q : Fin m, ∑ aa : Fin d, ∑ p : Fin m,
          (A aa * B bb) * (C q bb * (D p aa * Z p q)) :=
        Finset.sum_congr rfl fun bb _ => Finset.sum_comm
    _ = ∑ bb : Fin d, ∑ q : Fin m, ∑ p : Fin m, ∑ aa : Fin d,
          (A aa * B bb) * (C q bb * (D p aa * Z p q)) :=
        Finset.sum_congr rfl fun bb _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = ∑ q : Fin m, ∑ bb : Fin d, ∑ p : Fin m, ∑ aa : Fin d,
          (A aa * B bb) * (C q bb * (D p aa * Z p q)) := Finset.sum_comm
    _ = ∑ q : Fin m, ∑ p : Fin m, ∑ bb : Fin d, ∑ aa : Fin d,
          (A aa * B bb) * (C q bb * (D p aa * Z p q)) :=
        Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = ∑ q : Fin m, (∑ bb : Fin d, B bb * C q bb) *
          ∑ p : Fin m, (∑ aa : Fin d, A aa * D p aa) * Z p q := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun bb _ => ?_
        rw [show (B bb * C q bb) * ((∑ aa : Fin d, A aa * D p aa) * Z p q) =
            (∑ aa : Fin d, A aa * D p aa) * ((B bb * C q bb) * Z p q) from by ring]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun aa _ => ?_
        ring

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_secondMetricPairTraceOperator_leibnizDiagonal_ricciContractionRemainder_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    {δ₀ δ : ℝ} (hδ₀ : δ₀ < 1) (hδ_le : δ ≤ δ₀) (hδ0 : 0 ≤ δ)
    (hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
    (σ : Equiv.Perm (Fin 4)) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
            (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁) i i)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
                  (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2
                    (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))))))).toSection x) ≤
      ((1 / (1 - δ₀)) ^ 2) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x) := by
  classical
  set V : SmoothCcTensor g₀ 0 4 :=
    Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)) with hV_def
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hrepr, _⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  set Zm : Tensor0SModel (4 + i) ℝ E :=
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ (4 + i) (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V) x
    with hZm_def
  set Zc : (Fin (2 + i) → Fin n) → Fin n → Fin n → ℝ := fun J p q =>
    Zm (fun t => tangentSpaceModelContinuousLinearEquiv (I := I) x
      (e (ricciContractionRemainderFrameIndex i J p q t))) with hZc_def
  refine (GagliardoNirenberg.FiberNorm.riemannianFiberNormSq_eq_sum_fiberNormSqComponent_sq_of_orthonormalFrame
    (I := I) (M := M) g₀ 2 (2 + i) x _ e hnE horth).trans_le ?_
  have hexp_fa : ∀ c : Fin (Module.finrank ℝ E),
      tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x c x) =
        ∑ p : Fin n, g₀.inner x (e p) (smoothOrthoFrame (I := I) g₁ x c x) •
          tangentSpaceModelContinuousLinearEquiv (I := I) x (e p) := fun c => by
    simpa only [map_sum, map_smul] using congrArg
      (tangentSpaceModelContinuousLinearEquiv (I := I) x)
      (hrepr (smoothOrthoFrame (I := I) g₁ x c x))
  have hupdcomm : ((⟨2 + i, by omega⟩ : Fin (4 + i))) ≠ (⟨3 + i, by omega⟩ : Fin (4 + i)) :=
    fun hcontra => by simpa using congrArg Fin.val hcontra
  have hcomp : ∀ (K : Fin 2 → Fin n) (J : Fin (2 + i) → Fin n),
      fiberNormSqComponent (I := I) (M := M) g₀ x 2 (2 + i)
        ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
            (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁) i i)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 V)))).toSection x) n e K J =
        ∑ q : Fin n,
          g₀.inner x (e (K 1)) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e q)) *
            ∑ p : Fin n,
              g₀.inner x (e (K 0)) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) * Zc J p q := by
    intro K J
    have hdiag := operatorFieldApplicationLeibnizPsi_diag_toSection (I := I) (M := M) g₀ 6 2
      (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁) i x
    have h1 : fiberNormSqComponent (I := I) (M := M) g₀ x 2 (2 + i)
        ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
            (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁) i i)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 V)))).toSection x) n e K J =
        Tensor0SSpace.toModel
          ((slotExtendIteratedPointwise (I := I) (M := M) g₀ 6 2 x
            (show Tensor0SSpace 6 I x →L[ℝ] Tensor0SSpace 2 I x from
              (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁).toSection x) i)
            ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace (6 + i) I x from
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i
                (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
                  (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 V))).toSection x)
              (coframeS (I := I) (M := M) g₀ x 2 e K)))
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) := by
      rw [← hdiag]
      rfl
    refine h1.trans ?_
    refine Eq.trans (slotExtendIteratedPointwise_secondMetricPairTraceOperator_toModel g₀ g₁ x i
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace (6 + i) I x from
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 V))).toSection x)
        (coframeS (I := I) (M := M) g₀ x 2 e K))
      (fun k => e (J k))) ?_
    have hterm : ∀ (bb aa : Fin (Module.finrank ℝ E)),
        Tensor0SSpace.toModel
            ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace (6 + i) I x from
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i
                (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
                  (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 V))).toSection x)
              (coframeS (I := I) (M := M) g₀ x 2 e K))
            (secondMetricPairTraceFrameTuple (I := I) (M := M) g₁ x i (fun k => e (J k)) aa bb) =
          (g₀.inner x (e (K 0)) (smoothOrthoFrame (I := I) g₁ x aa x) *
            g₀.inner x (e (K 1)) (smoothOrthoFrame (I := I) g₁ x bb x)) *
            ∑ q : Fin n, g₀.inner x (e q) (smoothOrthoFrame (I := I) g₁ x bb x) *
              ∑ p : Fin n, g₀.inner x (e p) (smoothOrthoFrame (I := I) g₁ x aa x) *
                Zc J p q := by
      intro bb aa
      refine Eq.trans (iteratedCovGrad_ricciContractionRemainderArgument_toModel (I := I) (M := M) g₀ V i x
        (coframeS (I := I) (M := M) g₀ x 2 e K)
        (fun k => secondMetricPairTraceFrameTuple (E := E) (I := I) (M := M) g₁ x i
          (fun k' => e (J k')) aa bb k)) ?_
      rw [secondMetricPairTraceFrameTuple_apply_firstFrame (I := I) (M := M) g₁ x i (fun k' => e (J k')) aa bb
        ⟨i + 1, by omega⟩ (Or.inr rfl)]
      rw [secondMetricPairTraceFrameTuple_apply_secondFrame (I := I) (M := M) g₁ x i (fun k' => e (J k')) aa bb
        ⟨i + 3, by omega⟩ (Or.inr rfl)]
      have hcof : Tensor0SSpace.toModel (coframeS (I := I) (M := M) g₀ x 2 e K)
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x aa x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x bb x)] =
          g₀.inner x (e (K 0)) (smoothOrthoFrame (I := I) g₁ x aa x) *
            g₀.inner x (e (K 1)) (smoothOrthoFrame (I := I) g₁ x bb x) := by
        have h := coframeS_apply (I := I) (M := M) g₀ x 2 e K
          ![smoothOrthoFrame (I := I) g₁ x aa x, smoothOrthoFrame (I := I) g₁ x bb x]
        rw [show Tensor0SSpace.toModel (coframeS (I := I) (M := M) g₀ x 2 e K)
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x aa x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x bb x)] =
            coframeS (I := I) (M := M) g₀ x 2 e K
              ![smoothOrthoFrame (I := I) g₁ x aa x,
                smoothOrthoFrame (I := I) g₁ x bb x] from rfl]
        rw [h, Fin.prod_univ_two]
        rfl
      rw [hcof]
      refine congrArg _ ?_
      refine Eq.trans (congrArg Zm (secondMetricPairTraceFrameTuple_ricciContractionPermutation_eq_update (I := I) (M := M) g₁ x i e J
        aa bb)) ?_
      conv_lhs => rw [show tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x bb x) =
          ∑ q : Fin n, g₀.inner x (e q) (smoothOrthoFrame (I := I) g₁ x bb x) •
            tangentSpaceModelContinuousLinearEquiv (I := I) x (e q) from hexp_fa bb]
      with_unfolding_all
        rw [tensor0SModel_update_sum Zm _ ⟨3 + i, by omega⟩ n
          (fun q => g₀.inner x (e q) (smoothOrthoFrame (I := I) g₁ x bb x))
          (fun q => tangentSpaceModelContinuousLinearEquiv (I := I) x (e q))]
      refine Finset.sum_congr rfl fun q _ => ?_
      refine congrArg _ ?_
      rw [Function.update_comm hupdcomm]
      conv_lhs => rw [show tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x aa x) =
          ∑ p : Fin n, g₀.inner x (e p) (smoothOrthoFrame (I := I) g₁ x aa x) •
            tangentSpaceModelContinuousLinearEquiv (I := I) x (e p) from hexp_fa aa]
      rw [tensor0SModel_update_sum Zm _ ⟨2 + i, by omega⟩ n
        (fun p => g₀.inner x (e p) (smoothOrthoFrame (I := I) g₁ x aa x))
        (fun p => tangentSpaceModelContinuousLinearEquiv (I := I) x (e p))]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine congrArg _ ?_
      rw [Function.update_comm (Ne.symm hupdcomm)]
      rw [frameIndexUpdates_eq_ricciContractionRemainderFrameIndex (I := I) (M := M) x i e J p q]
    refine Eq.trans (Finset.sum_congr rfl fun bb _ => Finset.sum_congr rfl fun aa _ =>
      hterm bb aa) ?_
    refine Eq.trans (doubleFrameSum_reindex
      (fun aa => g₀.inner x (e (K 0)) (smoothOrthoFrame (I := I) g₁ x aa x))
      (fun bb => g₀.inner x (e (K 1)) (smoothOrthoFrame (I := I) g₁ x bb x))
      (fun q bb => g₀.inner x (e q) (smoothOrthoFrame (I := I) g₁ x bb x))
      (fun p aa => g₀.inner x (e p) (smoothOrthoFrame (I := I) g₁ x aa x))
      (fun p q => Zc J p q)) ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [metricComparisonEndomorphism_frame_sum (I := I) (M := M) g₀ g₁ x (e (K 1)) (e q)]
    refine congrArg _ ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [metricComparisonEndomorphism_frame_sum (I := I) (M := M) g₀ g₁ x (e (K 0)) (e p)]
  refine (Finset.sum_congr rfl (fun K (_ : K ∈ Finset.univ) => Finset.sum_congr rfl
    (fun J (_ : J ∈ Finset.univ) => congrArg (· ^ 2) (hcomp K J)))).trans_le ?_
  have habs1 : ∀ (J : Fin (2 + i) → Fin n) (k0 : Fin n),
      (∑ k1 : Fin n, (∑ q : Fin n,
          g₀.inner x (e k1) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e q)) *
            ∑ p : Fin n,
              g₀.inner x (e k0) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) * Zc J p q) ^ 2) ≤
        (1 / (1 - δ₀)) ^ 2 * ∑ q : Fin n,
          (∑ p : Fin n,
            g₀.inner x (e k0) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) * Zc J p q) ^ 2 :=
    fun J k0 => metricComparisonEndomorphism_frame_sum_sq_le (I := I) (M := M) g₀ g₁ P htie hδ₀ hδ_le hδ0 hbound x e
      horth hpars (fun q => ∑ p : Fin n,
        g₀.inner x (e k0) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) * Zc J p q)
  have habs0 : ∀ (J : Fin (2 + i) → Fin n) (q : Fin n),
      (∑ k0 : Fin n, (∑ p : Fin n,
          g₀.inner x (e k0) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) * Zc J p q) ^ 2) ≤
        (1 / (1 - δ₀)) ^ 2 * ∑ p : Fin n, (Zc J p q) ^ 2 :=
    fun J q => metricComparisonEndomorphism_frame_sum_sq_le (I := I) (M := M) g₀ g₁ P htie hδ₀ hδ_le hδ0 hbound x e
      horth hpars (fun p => Zc J p q)
  have hd2_nn : (0 : ℝ) ≤ (1 / (1 - δ₀)) ^ 2 := sq_nonneg _
  have hKsplit : (∑ K : Fin 2 → Fin n, ∑ J : Fin (2 + i) → Fin n,
      (∑ q : Fin n,
        g₀.inner x (e (K 1)) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e q)) *
          ∑ p : Fin n,
            g₀.inner x (e (K 0)) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) * Zc J p q) ^ 2) =
      ∑ J : Fin (2 + i) → Fin n, ∑ k0 : Fin n, ∑ k1 : Fin n,
        (∑ q : Fin n,
          g₀.inner x (e k1) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e q)) *
            ∑ p : Fin n,
              g₀.inner x (e k0) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) * Zc J p q) ^ 2 := by
    refine Eq.trans Finset.sum_comm ?_
    refine Finset.sum_congr rfl fun J _ => ?_
    calc (∑ K : Fin 2 → Fin n,
        (∑ q : Fin n,
          g₀.inner x (e (K 1)) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e q)) *
            ∑ p : Fin n,
              g₀.inner x (e (K 0)) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) * Zc J p q) ^ 2)
        = ∑ pr : Fin n × Fin n,
            (∑ q : Fin n,
              g₀.inner x (e pr.2) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e q)) *
                ∑ p : Fin n,
                  g₀.inner x (e pr.1) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) *
                    Zc J p q) ^ 2 :=
          Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) _ _ (fun K => rfl)
      _ = ∑ k0 : Fin n, ∑ k1 : Fin n,
            (∑ q : Fin n,
              g₀.inner x (e k1) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e q)) *
                ∑ p : Fin n,
                  g₀.inner x (e k0) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) *
                    Zc J p q) ^ 2 := Fintype.sum_prod_type _
  rw [hKsplit]
  have hstep1 : (∑ J : Fin (2 + i) → Fin n, ∑ k0 : Fin n, ∑ k1 : Fin n,
      (∑ q : Fin n,
        g₀.inner x (e k1) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e q)) *
          ∑ p : Fin n,
            g₀.inner x (e k0) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) * Zc J p q) ^ 2) ≤
      (1 / (1 - δ₀)) ^ 2 * ((1 / (1 - δ₀)) ^ 2 *
        ∑ J : Fin (2 + i) → Fin n, ∑ q : Fin n, ∑ p : Fin n, (Zc J p q) ^ 2) := by
    calc (∑ J : Fin (2 + i) → Fin n, ∑ k0 : Fin n, ∑ k1 : Fin n,
        (∑ q : Fin n,
          g₀.inner x (e k1) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e q)) *
            ∑ p : Fin n,
              g₀.inner x (e k0) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) * Zc J p q) ^ 2)
        ≤ ∑ J : Fin (2 + i) → Fin n, ∑ k0 : Fin n, (1 / (1 - δ₀)) ^ 2 *
            ∑ q : Fin n, (∑ p : Fin n,
              g₀.inner x (e k0) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) * Zc J p q) ^ 2 :=
          Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun k0 _ => habs1 J k0
      _ = ∑ J : Fin (2 + i) → Fin n, ((1 / (1 - δ₀)) ^ 2 *
            ∑ q : Fin n, ∑ k0 : Fin n, (∑ p : Fin n,
              g₀.inner x (e k0) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e p)) * Zc J p q) ^ 2) :=
          Finset.sum_congr rfl fun J _ =>
            Eq.trans (Finset.mul_sum _ _ _).symm
              (congrArg (fun t => (1 / (1 - δ₀)) ^ 2 * t) Finset.sum_comm)
      _ ≤ ∑ J : Fin (2 + i) → Fin n, ((1 / (1 - δ₀)) ^ 2 *
            ∑ q : Fin n, ((1 / (1 - δ₀)) ^ 2 * ∑ p : Fin n, (Zc J p q) ^ 2)) := by
          refine Finset.sum_le_sum fun J _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ hd2_nn
          exact Finset.sum_le_sum fun q _ => habs0 J q
      _ = ∑ J : Fin (2 + i) → Fin n, ((1 / (1 - δ₀)) ^ 2 * ((1 / (1 - δ₀)) ^ 2 *
            ∑ q : Fin n, ∑ p : Fin n, (Zc J p q) ^ 2)) :=
          Finset.sum_congr rfl fun J _ =>
            congrArg (fun t => (1 / (1 - δ₀)) ^ 2 * t) (Finset.mul_sum _ _ _).symm
      _ = (1 / (1 - δ₀)) ^ 2 * ((1 / (1 - δ₀)) ^ 2 *
            ∑ J : Fin (2 + i) → Fin n, ∑ q : Fin n, ∑ p : Fin n, (Zc J p q) ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine le_trans hstep1 ?_
  have hbij : (∑ J : Fin (2 + i) → Fin n, ∑ q : Fin n, ∑ p : Fin n, (Zc J p q) ^ 2) =
      ∑ R : Fin (4 + i) → Fin n,
        (Zm (fun t => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (R t)))) ^ 2 := by
    rw [show (∑ J : Fin (2 + i) → Fin n, ∑ q : Fin n, ∑ p : Fin n, (Zc J p q) ^ 2) =
        ∑ tr : (Fin (2 + i) → Fin n) × Fin n × Fin n,
          (Zc tr.1 tr.2.2 tr.2.1) ^ 2 from by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun J _ =>
        (Fintype.sum_prod_type (fun y : Fin n × Fin n => (Zc J y.2 y.1) ^ 2)).symm]
    refine Fintype.sum_bijective
      (fun tr : (Fin (2 + i) → Fin n) × Fin n × Fin n => ricciContractionRemainderFrameIndex i tr.1 tr.2.2 tr.2.1) ?_ _ _
      (fun tr => by rw [hZc_def])
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun R => (fun j => R ⟨(j : ℕ), by have := j.isLt; omega⟩,
        R ⟨3 + i, by omega⟩, R ⟨2 + i, by omega⟩), ?_, ?_⟩
    · rintro ⟨J', qq, pp⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext j
        refine Eq.trans (ricciContractionRemainderFrameIndex_apply_initial i J' pp qq ⟨(j : ℕ), by have := j.isLt; omega⟩
          j.isLt) ?_
        exact congrArg J' (Fin.ext rfl)
      · exact ricciContractionRemainderFrameIndex_apply_last i J' pp qq ⟨3 + i, by omega⟩
          (by change ¬(3 + i < 2 + i); omega) (by change ¬(3 + i = 2 + i); omega)
      · exact ricciContractionRemainderFrameIndex_apply_penultimate i J' pp qq ⟨2 + i, by omega⟩ rfl
    · intro R
      funext t
      change ricciContractionRemainderFrameIndex i (fun j => R ⟨(j : ℕ), by have := j.isLt; omega⟩)
        (R ⟨2 + i, by omega⟩) (R ⟨3 + i, by omega⟩) t = R t
      by_cases hlt : (t : ℕ) < 2 + i
      · refine Eq.trans (ricciContractionRemainderFrameIndex_apply_initial i _ _ _ t hlt) ?_
        exact congrArg R (Fin.ext rfl)
      · by_cases heq2 : (t : ℕ) = 2 + i
        · refine Eq.trans (ricciContractionRemainderFrameIndex_apply_penultimate i _ _ _ t heq2) ?_
          exact congrArg R (Fin.ext (by simpa using heq2.symm))
        · refine Eq.trans (ricciContractionRemainderFrameIndex_apply_last i _ _ _ t hlt heq2) ?_
          have heq3 : (t : ℕ) = 3 + i := by have := t.isLt; omega
          exact congrArg R (Fin.ext (by simpa using heq3.symm))
  rw [hbij]
  have hZmass : (∑ R : Fin (4 + i) → Fin n,
      (Zm (fun t => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (R t)))) ^ 2) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V).toSection x) := by
    rw [GagliardoNirenberg.FiberNorm.riemannianFiberNormSq_eq_sum_fiberNormSqComponent_sq_of_orthonormalFrame (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V).toSection x) e hnE horth]
    rw [Fintype.sum_unique (fun K : Fin 0 → Fin n =>
      ∑ R : Fin (4 + i) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (4 + i)
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V).toSection x) n e K R) ^ 2)]
    refine Finset.sum_congr rfl fun R _ => ?_
    refine congrArg (· ^ 2) ?_
    refine Eq.trans ?_ (Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.fiberNormSqComponent_zero_toModel_pt (I := I) (M := M) g₀ (4 + i) x
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V) e default R).symm
    rfl
  rw [hZmass]
  have hVjets : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x) := by
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V).toSection x)
        = riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2
                (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))).toSection x) := by
          rw [hV_def]
          exact Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M)
            g₀ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)) i x
      _ = riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (2 + i)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (2 + i)
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x) :=
          Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g₀ 0 2 2 i
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) x
      _ ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (2 + i)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (2 + i) P).toSection x) :=
          Spectral.riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ P (2 + i) x
      _ = riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x) :=
          Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_order_congr (I := I) (M := M) g₀ 0 2
            (by omega : 2 + i = i + 2) P x
  calc (1 / (1 - δ₀)) ^ 2 * ((1 / (1 - δ₀)) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i V).toSection x))
      ≤ (1 / (1 - δ₀)) ^ 2 * ((1 / (1 - δ₀)) ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVjets hd2_nn) hd2_nn
    _ = ((1 / (1 - δ₀)) ^ 2) ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x) := by
        rw [pow_two ((1 / (1 - δ₀)) ^ 2), mul_assoc]

omit [I.Boundaryless] in
theorem decompositionKernelContractionMonomialField_leibniz_remainder_norm_sq_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (σ : Equiv.Perm (Fin 4)) (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField (I := I) (M := M) g₀ g₁
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))
                σ)).toSection x
              - (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
                  (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁) i i)
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i
                  (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
                    (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                        (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
                        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2
                          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))))))).toSection x) ≤
          K i * Sobolev.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) := by
  classical
  obtain ⟨CPT, hCPT_nn, hCPT⟩ :=
    GridWindow.BackgroundDecomposition.exists_riemannianFiberNormSq_iteratedCovGrad_movingMetricPairTraceOperator_window (I := I) (M := M) g₀ hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => (i : ℝ) * diagonalGridGrowthFactor (E := E) i *
      ∑ k ∈ Finset.range i, CPT (i - k) * fr ^ 2,
    fun i => mul_nonneg (mul_nonneg (Nat.cast_nonneg i) (operatorFieldApplicationGdiag_nonneg (E := E) i))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hCPT_nn (i - k)) (by positivity)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound σ i x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have hb_nn : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set Xarg : SmoothCcTensor g₀ 2 6 :=
    DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))))
    with hX_def
  have hsub : (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField (I := I) (M := M) g₀ g₁
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))
        σ)).toSection x
      - (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
          (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁) i i)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i Xarg)).toSection x =
      ((∑ k ∈ Finset.range i,
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + k) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
            (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁) i k)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 k Xarg)).toSection x) := by
    rw [GridWindow.decompositionKernelContractionMonomialField_eq_movingMetricPairTraceOperator_comp (I := I) (M := M) g₀ g₁
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)) σ]
    rw [← hX_def]
    rw [iteratedCovGrad_operatorFieldComposition_eq_argCorner_add_lower (I := I) (M := M) g₀ 2 6 2
      (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁) Xarg i]
    rw [show ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
          (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁) i i)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i Xarg) +
        ∑ k ∈ Finset.range i,
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + k) (2 + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
              (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁) i k)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 k Xarg)).toSection x) =
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
            (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁) i i)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i Xarg)).toSection x +
        (∑ k ∈ Finset.range i,
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + k) (2 + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2
              (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁) i k)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 k Xarg)).toSection x from by
      rw [SmoothCcTensor.toSection_add]
      rfl]
    rw [add_sub_cancel_left]
  rw [hsub]
  refine le_trans (riemannianFiberNormSq_operatorFieldComposition_argLower_le (I := I) (M := M) g₀ 2 6 2
    (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁) Xarg i x) ?_
  have hWb : ∀ k : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + k) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 k Xarg).toSection x) ≤
        fr ^ 2 * b (2 + k) := by
    intro k
    rw [hX_def]
    rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq (I := I) (M := M) g₀ 2 6
      DeTurckLie.Kernel.pairTraceSlotPermutation _ k x]
    rw [show Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))) =
        OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 5
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 0 4
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))))
        from rfl]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5 _ k x) ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4 _ k x) hfr_nn) ?_
    rw [Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)) k x]
    rw [Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g₀ 0 2 2 k
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) x]
    have hstep := Spectral.riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ P (2 + k) x
    calc fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (2 + k)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (2 + k)
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x))
        ≤ fr * (fr * b (2 + k)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hstep hfr_nn) hfr_nn
      _ = fr ^ 2 * b (2 + k) := by ring
  have hterm : ∀ k ∈ Finset.range i,
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + (i - k)) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 2 (i - k)
            (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + k) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 k Xarg).toSection x) ≤
      (CPT (i - k) * fr ^ 2) * Sobolev.boundedFactorGridWindow b (i + 1) (i + 3) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hker := hCPT g₁ P htie hδ_le hδ0 hbound (i - k) (i + 1) (by omega) x
    have harg := hWb k
    have hker_nn : (0 : ℝ) ≤ CPT (i - k) * Sobolev.boundedFactorGridWindow b
        (i + 1) ((i - k) + 1) :=
      mul_nonneg (hCPT_nn (i - k))
        (Sobolev.boundedFactorGridWindow_nonneg b hb_nn _ _)
    refine le_trans (mul_le_mul hker harg
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + k) x _) hker_nn) ?_
    have habsorb : b (2 + k) * Sobolev.boundedFactorGridWindow b (i + 1)
        ((i - k) + 1) ≤
        Sobolev.boundedFactorGridWindow b (i + 1) (((i - k) + 1) + (2 + k)) :=
      Sobolev.single_factor_mul_boundedFactorGridWindow_le b hb_nn
        (by omega) (by omega)
    calc (CPT (i - k) * Sobolev.boundedFactorGridWindow b (i + 1) ((i - k) + 1)) *
          (fr ^ 2 * b (2 + k))
        = (CPT (i - k) * fr ^ 2) *
            (b (2 + k) * Sobolev.boundedFactorGridWindow b (i + 1) ((i - k) + 1)) := by
          ring
      _ ≤ (CPT (i - k) * fr ^ 2) *
            Sobolev.boundedFactorGridWindow b (i + 1) (((i - k) + 1) + (2 + k)) :=
          mul_le_mul_of_nonneg_left habsorb
            (mul_nonneg (hCPT_nn (i - k)) (by positivity))
      _ = (CPT (i - k) * fr ^ 2) *
            Sobolev.boundedFactorGridWindow b (i + 1) (i + 3) := by
          rw [show ((i - k) + 1) + (2 + k) = i + 3 from by omega]
  calc (i : ℝ) * diagonalGridGrowthFactor (E := E) i *
        ∑ k ∈ Finset.range i,
          riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + (i - k)) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 2 (i - k)
                (GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + k) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 k Xarg).toSection x)
      ≤ (i : ℝ) * diagonalGridGrowthFactor (E := E) i *
          ∑ k ∈ Finset.range i,
            (CPT (i - k) * fr ^ 2) *
              Sobolev.boundedFactorGridWindow b (i + 1) (i + 3) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
          (mul_nonneg (Nat.cast_nonneg i) (operatorFieldApplicationGdiag_nonneg (E := E) i))
    _ = ((i : ℝ) * diagonalGridGrowthFactor (E := E) i *
          ∑ k ∈ Finset.range i, CPT (i - k) * fr ^ 2) *
          Sobolev.boundedFactorGridWindow b (i + 1) (i + 3) := by
        rw [← Finset.sum_mul]
        ring

end RicciContractionRemainderLeibnizDiagonal




end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField

end
