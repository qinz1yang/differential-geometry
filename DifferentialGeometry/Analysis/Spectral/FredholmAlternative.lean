module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.GDelta.MetrizableSpace

@[expose] public section

noncomputable section
open Filter
open scoped Topology BigOperators RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (T : H →L[ℝ] H) (hTsym : (T : Module.End ℝ H).IsSymmetric)
  (hK : IsCompactOperator T)

omit [CompleteSpace H] in
private lemma bounded_below_on_iSup
    (hTsym : (T : Module.End ℝ H).IsSymmetric)
    {c : ℝ} (hc : 0 < c)
    (hgap : ∀ μ : ℝ, Module.End.HasEigenvalue (T : Module.End ℝ H) μ → μ ≠ 0 → c ≤ |μ|)
    (x : H) (hx : x ∈ ⨆ μ : {μ : ℝ // μ ≠ 0}, Module.End.eigenspace (T : Module.End ℝ H) μ.val) :
    c * ‖x‖ ≤ ‖T x‖ := by
  classical
  let S := {μ : ℝ // μ ≠ 0}
  let E : S → Submodule ℝ H := fun μ => Module.End.eigenspace (T : Module.End ℝ H) μ.val
  have hfam : OrthogonalFamily ℝ (fun μ : S => ↥(E μ)) (fun μ => (E μ).subtypeₗᵢ) := by
    change OrthogonalFamily ℝ
      (fun μ : S => ↥(Module.End.eigenspace (T : Module.End ℝ H) μ.val))
      (fun μ => (Module.End.eigenspace (T : Module.End ℝ H) μ.val).subtypeₗᵢ)
    exact hTsym.orthogonalFamily_eigenspaces.comp Subtype.val_injective
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp E x).mp hx
  let s : Finset S := f.support
  have hx_eq : x = ∑ μ ∈ s, f μ := by
    rw [← hsum]
    simp [Finsupp.sum, s]
  have hTx : T x = ∑ μ ∈ s, μ.val • f μ := by
    rw [hx_eq, map_sum]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    exact (Module.End.mem_eigenspace_iff).mp (hf μ)
  let l : ∀ μ : S, E μ := fun μ => ⟨f μ, hf μ⟩
  have hnormx : ‖x‖ ^ 2 = ∑ μ ∈ s, ‖f μ‖ ^ 2 := by
    rw [hx_eq]
    simpa [l] using hfam.norm_sum l s
  have hnormTx : ‖T x‖ ^ 2 = ∑ μ ∈ s, ‖μ.val • f μ‖ ^ 2 := by
    rw [hTx]
    simpa [l] using hfam.norm_sum (fun μ : S => μ.val • l μ) s
  have hpoint : ∀ μ ∈ s, c ^ 2 * ‖f μ‖ ^ 2 ≤ ‖μ.val • f μ‖ ^ 2 := by
    intro μ _
    by_cases hzero : f μ = 0
    · simp [hzero]
    · have hvec : Module.End.HasEigenvector (T : Module.End ℝ H) μ.val (f μ) :=
        (Module.End.hasEigenvector_iff).mpr ⟨hf μ, hzero⟩
      have hev : Module.End.HasEigenvalue (T : Module.End ℝ H) μ.val :=
        Module.End.hasEigenvalue_of_hasEigenvector hvec
      have hcμ : c ≤ |μ.val| := hgap μ.val hev μ.property
      have hnorm : ‖μ.val • f μ‖ = |μ.val| * ‖f μ‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      have hc_sq : c ^ 2 ≤ |μ.val| ^ 2 := by
        nlinarith [hc.le, abs_nonneg μ.val]
      have hmul : c ^ 2 * ‖f μ‖ ^ 2 ≤ |μ.val| ^ 2 * ‖f μ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hc_sq (sq_nonneg _)
      calc
        c ^ 2 * ‖f μ‖ ^ 2 ≤ |μ.val| ^ 2 * ‖f μ‖ ^ 2 := hmul
        _ = ‖μ.val • f μ‖ ^ 2 := by rw [hnorm]; ring
  have hsum_le : ∑ μ ∈ s, c ^ 2 * ‖f μ‖ ^ 2 ≤ ∑ μ ∈ s, ‖μ.val • f μ‖ ^ 2 :=
    Finset.sum_le_sum hpoint
  have hcx : c ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [hnormx, hnormTx]
    calc
      c ^ 2 * ∑ μ ∈ s, ‖f μ‖ ^ 2 = ∑ μ ∈ s, c ^ 2 * ‖f μ‖ ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ ∑ μ ∈ s, ‖μ.val • f μ‖ ^ 2 := hsum_le
  have hsq : (c * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [mul_pow]
    exact hcx
  have h1 : 0 ≤ c * ‖x‖ := mul_nonneg hc.le (norm_nonneg _)
  have h2 : 0 ≤ ‖T x‖ := norm_nonneg _
  have habs := (sq_le_sq.mp hsq)
  rwa [abs_of_nonneg h1, abs_of_nonneg h2] at habs

private lemma orthogonal_iSup_nonzero_eq_ker
    (hTsym : (T : Module.End ℝ H).IsSymmetric) (hK : IsCompactOperator T) :
    (⨆ μ : {μ : ℝ // μ ≠ 0}, Module.End.eigenspace (T : Module.End ℝ H) μ.val)ᗮ =
      T.ker := by
  classical
  let S := {μ : ℝ // μ ≠ 0}
  let E : S → Submodule ℝ H := fun μ => Module.End.eigenspace (T : Module.End ℝ H) μ.val
  let A : Submodule ℝ H := ⨆ μ : S, E μ
  have hsup_eq : (⨆ μ : ℝ, Module.End.eigenspace (T : Module.End ℝ H) μ) =
      A ⊔ Module.End.eigenspace (T : Module.End ℝ H) 0 := by
    apply le_antisymm
    · refine iSup_le (fun μ => ?_)
      by_cases hμ : μ = 0
      · subst hμ
        exact le_sup_right
      · exact le_sup_of_le_left (le_iSup (fun μ : S => E μ) ⟨μ, hμ⟩)
    · refine sup_le ?_ ?_
      · exact iSup_le (fun μ : S =>
          le_iSup (fun μ : ℝ => Module.End.eigenspace (T : Module.End ℝ H) μ) μ.val)
      · exact le_iSup (fun μ : ℝ => Module.End.eigenspace (T : Module.End ℝ H) μ) 0
  have hsup_orth : (A ⊔ T.ker)ᗮ = ⊥ := by
    rw [← Module.End.eigenspace_zero (T : Module.End ℝ H), ← hsup_eq]
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hK hTsym
  have hA_le : A ≤ T.kerᗮ := by
    refine iSup_le (fun μ : S => ?_)
    intro y hy z hz
    have hy' : T y = μ.val • y := (Module.End.mem_eigenspace_iff).mp hy
    have hz' : T z = 0 := hz
    have hinner : μ.val * ⟪z, y⟫_ℝ = 0 := by
      calc
        μ.val * ⟪z, y⟫_ℝ = ⟪z, μ.val • y⟫_ℝ := by rw [real_inner_smul_right]
        _ = ⟪z, T y⟫_ℝ := by rw [hy']
        _ = ⟪T z, y⟫_ℝ := (hTsym.apply_clm z y).symm
        _ = 0 := by rw [hz']; simp
    exact (mul_eq_zero.mp hinner).resolve_left μ.property
  have hker_le : T.ker ≤ Aᗮ :=
    (Submodule.le_orthogonal_orthogonal T.ker).trans (Submodule.orthogonal_le hA_le)
  apply le_antisymm
  · intro x hx
    have hk_mem : T.ker.starProjection x ∈ T.ker :=
      Submodule.starProjection_apply_mem _ _
    have hkA : T.ker.starProjection x ∈ Aᗮ := hker_le hk_mem
    have hyA : x - T.ker.starProjection x ∈ Aᗮ := Aᗮ.sub_mem hx hkA
    have hyK : x - T.ker.starProjection x ∈ T.kerᗮ :=
      Submodule.sub_starProjection_mem_orthogonal x
    have hy : x - T.ker.starProjection x ∈ (A ⊔ T.ker)ᗮ := by
      rw [← Submodule.inf_orthogonal]
      exact ⟨hyA, hyK⟩
    rw [hsup_orth] at hy
    have hy0 : x - T.ker.starProjection x = 0 := by simpa using hy
    have hx_eq : x = T.ker.starProjection x := sub_eq_zero.mp hy0
    rw [hx_eq]
    exact hk_mem
  · intro x hx
    exact hker_le hx

theorem range_eq_orthogonal_kernel_of_spectral_gap
    (T : H →L[ℝ] H) (hT : IsSelfAdjoint T) (hK : IsCompactOperator T)
    (hgap : ∃ c : ℝ, 0 < c ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (T : Module.End ℝ H) μ → μ ≠ 0 → c ≤ |μ|) :
    LinearMap.range (T : H →ₗ[ℝ] H) = (LinearMap.ker (T : H →ₗ[ℝ] H))ᗮ := by
  classical
  obtain ⟨c, hc, hgap⟩ := hgap
  have hTsym : (T : Module.End ℝ H).IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp hT
  let S := {μ : ℝ // μ ≠ 0}
  let A : Submodule ℝ H := ⨆ μ : S, Module.End.eigenspace (T : Module.End ℝ H) μ.val
  have hA_orth : Aᗮ = T.ker := by
    change (⨆ μ : S, Module.End.eigenspace (T : Module.End ℝ H) μ.val)ᗮ = T.ker
    exact orthogonal_iSup_nonzero_eq_ker T hTsym hK
  have hbel : ∀ x ∈ A, c * ‖x‖ ≤ ‖T x‖ := by
    intro x hx
    exact bounded_below_on_iSup T hTsym hc hgap x (by simpa [A] using hx)
  have hbel' : ∀ x ∈ Aᗮᗮ, c * ‖x‖ ≤ ‖T x‖ := by
    intro x hx
    have hx' : x ∈ A.topologicalClosure := by
      change x ∈ Aᗮᗮ at hx
      rwa [Submodule.orthogonal_orthogonal_eq_closure] at hx
    have hx_cl : x ∈ closure (A : Set H) := by
      change x ∈ (A.topologicalClosure : Set H) at hx'
      rw [Submodule.topologicalClosure_coe] at hx'
      exact hx'
    exact le_on_closure
      (fun y hy => hbel y hy) (by fun_prop) (by fun_prop) hx_cl
  have hrange_le : T.range ≤ T.kerᗮ := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hTz : T z = 0 := by simpa using hz
    calc
      ⟪z, T x⟫_ℝ = ⟪T z, x⟫_ℝ := (hTsym.apply_clm z x).symm
      _ = 0 := by simp [hTz]
  have hrange_closed : IsClosed (T.range : Set H) := by
    rw [← isSeqClosed_iff_isClosed]
    intro x p hxmem hxlim
    choose u hu using hxmem
    let w : ℕ → H := fun n => u n - T.ker.starProjection (u n)
    have hw_mem : ∀ n, w n ∈ T.kerᗮ := fun n =>
      Submodule.sub_starProjection_mem_orthogonal (u n)
    have hTw : ∀ n, T (w n) = x n := by
      intro n
      have hkm : T.ker.starProjection (u n) ∈ T.ker :=
        Submodule.starProjection_apply_mem (T.ker) (u n)
      have hk : T (T.ker.starProjection (u n)) = 0 :=
        (LinearMap.mem_ker).mp hkm
      calc
        T (w n) = T (u n) - T (T.ker.starProjection (u n)) := by
          change T (u n - T.ker.starProjection (u n)) = _
          rw [map_sub]
        _ = T (u n) := by rw [hk, sub_zero]
        _ = x n := hu n
    have hw_bdd : ∀ n, w n ∈ Aᗮᗮ := by
      intro n
      have : w n ∈ (T.ker)ᗮ := hw_mem n
      rwa [← hA_orth] at this
    have hxT : Tendsto (fun n => T (w n)) atTop (𝓝 p) := by
      simpa only [hTw] using hxlim
    have hw_cauchy : CauchySeq w := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hεc : 0 < ε * c := mul_pos hε hc
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hxT.cauchySeq) (ε * c) hεc
      refine ⟨N, fun m hm n hn => ?_⟩
      have hsub : w m - w n ∈ Aᗮᗮ := Aᗮᗮ.sub_mem (hw_bdd m) (hw_bdd n)
      have hle := hbel' (w m - w n) hsub
      have hTdist : ‖T (w m) - T (w n)‖ < ε * c := by
        have := hN m hm n hn
        simpa [dist_eq_norm] using this
      have hlt : c * ‖w m - w n‖ < ε * c := lt_of_le_of_lt hle (by simpa [map_sub] using hTdist)
      rw [dist_eq_norm]
      nlinarith [hc]
    obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hw_cauchy
    have hTq : Tendsto (fun n => T (w n)) atTop (𝓝 (T q)) :=
      T.continuous.tendsto q |>.comp hq
    have hpq : T q = p := tendsto_nhds_unique hTq hxT
    exact ⟨q, hpq⟩
  have hclosure : T.range.topologicalClosure = T.kerᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hTsym.orthogonal_range]
  have hrange_eq : T.range = T.kerᗮ := by
    calc
      T.range = T.range.topologicalClosure :=
        (hrange_closed.submodule_topologicalClosure_eq).symm
      _ = T.kerᗮ := hclosure
  exact hrange_eq

end Spectral
end Analysis
end DifferentialGeometry
