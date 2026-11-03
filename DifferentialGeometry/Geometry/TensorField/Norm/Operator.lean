module

public import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Tensor0SBundle

open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M]
variable {r s : ℕ}

omit [FiniteDimensional 𝕜 E] in
@[simp]
theorem tensor0SSpace_continuousLinearEquiv_norm_apply (s : ℕ) (b : M)
    (T : Tensor0SSpace s I b) :
    ‖tensor0SSpaceContinuousLinearEquiv (𝕜 := 𝕜) (E := E) (I := I) (M := M) s b T‖
      = ‖T‖ := rfl

omit [FiniteDimensional 𝕜 E] in
@[simp]
theorem tensor0SSpace_continuousLinearEquiv_symm_norm_apply (s : ℕ) (b : M)
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E) 𝕜) :
    ‖(tensor0SSpaceContinuousLinearEquiv (𝕜 := 𝕜) (E := E) (I := I)
        (M := M) s b).symm f‖ = ‖f‖ := rfl

@[simp]
theorem tensorRSSpace_continuousLinearEquiv_norm_apply (r s : ℕ) (b : M)
    (T : TensorRSSpace r s I b) :
    ‖tensorRSSpaceContinuousLinearEquiv (𝕜 := 𝕜) (E := E) (I := I)
        (M := M) r s b T‖ = ‖T‖ := rfl

theorem tensorRSSpace_norm_eq_carrier_opNorm {b : M} (T : TensorRSSpace r s I b) :
    ‖T‖ = sInf {c : ℝ | 0 ≤ c ∧
      ∀ x : Tensor0SSpace r I b,
        ‖(T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b) x‖ ≤ c * ‖x‖} := by
  classical
  let e_r := tensor0SSpaceContinuousLinearEquiv (𝕜 := 𝕜) (E := E)
    (I := I) (M := M) r b
  let e_s := tensor0SSpaceContinuousLinearEquiv (𝕜 := 𝕜) (E := E)
    (I := I) (M := M) s b
  have h_e_r : ∀ x : Tensor0SSpace r I b, ‖e_r x‖ = ‖x‖ := fun x =>
    tensor0SSpace_continuousLinearEquiv_norm_apply (𝕜 := 𝕜) (E := E)
      (I := I) (M := M) r b x
  have h_e_s : ∀ x : Tensor0SSpace s I b, ‖e_s x‖ = ‖x‖ := fun x =>
    tensor0SSpace_continuousLinearEquiv_norm_apply (𝕜 := 𝕜) (E := E)
      (I := I) (M := M) s b x
  have h_e_r_symm : ∀ x : Tensor0SModel r 𝕜 E, ‖e_r.symm x‖ = ‖x‖ := fun x =>
    tensor0SSpace_continuousLinearEquiv_symm_norm_apply (𝕜 := 𝕜) (E := E)
      (I := I) (M := M) r b x
  have h_le : ‖e_r.arrowCongr e_s
        (T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b)‖ ≤
      ‖(T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [ContinuousLinearEquiv.arrowCongr_apply, h_e_s, ← h_e_r_symm x]
    exact (T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b).le_opNorm _
  have h_ge : ‖(T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b)‖ ≤
      ‖e_r.arrowCongr e_s
        (T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    have h := (e_r.arrowCongr e_s
      (T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b)).le_opNorm (e_r y)
    rw [ContinuousLinearEquiv.arrowCongr_apply, e_r.symm_apply_apply,
      h_e_s, h_e_r] at h
    exact h
  have hEq : ‖e_r.arrowCongr e_s
        (T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b)‖ =
      ‖(T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b)‖ :=
    le_antisymm h_le h_ge
  calc ‖T‖ = ‖e_r.arrowCongr e_s
        (T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b)‖ := rfl
    _ = ‖(T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b)‖ := hEq
    _ = sInf {c : ℝ | 0 ≤ c ∧
        ∀ x : Tensor0SSpace r I b,
          ‖(T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b) x‖ ≤ c * ‖x‖} :=
      ContinuousLinearMap.norm_def _

omit [FiniteDimensional 𝕜 E] in
private lemma _bounds_bddBelow_carrier {b : M} (T : TensorRSSpace r s I b) :
    BddBelow {c : ℝ | 0 ≤ c ∧
      ∀ x : Tensor0SSpace r I b,
        ‖(T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b) x‖ ≤ c * ‖x‖} :=
  ⟨0, fun _ ⟨hn, _⟩ => hn⟩

theorem tensorRSSpace_norm_apply_le {b : M} (T : TensorRSSpace r s I b)
    (x : Tensor0SSpace r I b) :
    ‖(T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b) x‖ ≤ ‖T‖ * ‖x‖ := by
  rw [tensorRSSpace_norm_eq_carrier_opNorm]
  exact (T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b).le_opNorm x

theorem tensorRSSpace_opNorm_le_bound {b : M} (T : TensorRSSpace r s I b)
    {C : ℝ} (hCpos : 0 ≤ C)
    (hbd : ∀ x : Tensor0SSpace r I b,
      ‖(T : Tensor0SSpace r I b →L[𝕜] Tensor0SSpace s I b) x‖ ≤ C * ‖x‖) :
    ‖T‖ ≤ C := by
  rw [tensorRSSpace_norm_eq_carrier_opNorm]
  exact ContinuousLinearMap.opNorm_le_bound _ hCpos hbd

end Tensor0SBundle

end DifferentialGeometry
end
