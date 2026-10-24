import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Defs

open Set

noncomputable section

namespace DifferentialGeometry.Bundle

private theorem exists_frame_of_projections {d N r : ℕ} {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hKc : Convex ℝ K) (P : (Fin d → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (hP : ContinuousOn P K)
    (hidem : ∀ y ∈ K, (P y).comp (P y) = P y)
    (hrank : ∀ y ∈ K,
      Module.finrank ℝ (LinearMap.range (P y : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))) = r) :
    ∃ F : (Fin d → ℝ) → Fin r → (Fin N → ℝ), ContinuousOn F K ∧
      ∀ y ∈ K, LinearIndependent ℝ (F y) ∧
        ∀ i, F y i ∈ LinearMap.range (P y : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨fun _ _ => 0, continuousOn_empty _, fun y hy => absurd hy (Set.notMem_empty y)⟩
  have huc : UniformContinuousOn P K := hK.uniformContinuousOn_of_continuous hP
  obtain ⟨δ, hδ, hδP⟩ := Metric.uniformContinuousOn_iff.1 huc (1 / 2) (by norm_num)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ y ∈ K, ‖y - y₀‖ ≤ R :=
    hK.exists_bound_of_continuousOn (continuous_id.sub continuous_const).continuousOn
  obtain ⟨L, hL⟩ := exists_nat_gt (max R 0 / δ)
  have hLpos : (0 : ℝ) < L := lt_of_le_of_lt (div_nonneg (le_max_right _ _) hδ.le) hL
  let pt : ℕ → (Fin d → ℝ) → (Fin d → ℝ) := fun j y => y₀ + ((j : ℝ) / L) • (y - y₀)
  have hptK : ∀ j ≤ L, ∀ y ∈ K, pt j y ∈ K := by
    intro j hj y hy
    exact hKc.add_smul_sub_mem hy₀ hy
      ⟨div_nonneg (Nat.cast_nonneg _) hLpos.le, (div_le_one hLpos).2 (by exact_mod_cast hj)⟩
  have hpt0 : ∀ y, pt 0 y = y₀ := by intro y; simp [pt]
  have hptL : ∀ y, pt L y = y := by intro y; simp [pt, div_self hLpos.ne']
  have hptd : ∀ j, ∀ y ∈ K, dist (pt (j + 1) y) (pt j y) < δ := by
    intro j y hy
    have hdiff : pt (j + 1) y - pt j y = (1 / (L : ℝ)) • (y - y₀) := by
      simp only [pt]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc 1 / (L : ℝ) * ‖y - y₀‖ ≤ 1 / L * max R 0 := by
          gcongr
          exact (hR y hy).trans (le_max_left _ _)
      _ = max R 0 / L := by ring
      _ < δ := by
          rw [div_lt_iff₀ hLpos]
          rw [div_lt_iff₀ hδ] at hL
          linarith
  obtain ⟨Q, hQ0, hQs⟩ : ∃ Q : ℕ → (Fin d → ℝ) → ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ)),
      (∀ y, Q 0 y = P y₀) ∧ ∀ j y, Q (j + 1) y = (P (pt (j + 1) y)).comp (Q j y) :=
    ⟨fun j y => Nat.rec (motive := fun _ => (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (P y₀)
      (fun j q => (P (pt (j + 1) y)).comp q) j, fun _ => rfl, fun _ _ => rfl⟩
  have hQc : ∀ j ≤ L, ContinuousOn (Q j) K := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : Q 0 = fun _ => P y₀ := funext hQ0
      rw [h0]
      exact continuousOn_const
    | succ j ih =>
      intro hj
      have h1 : ContinuousOn (fun y => P (pt (j + 1) y)) K :=
        hP.comp (show Continuous (pt (j + 1)) by simp only [pt]; fun_prop).continuousOn
          (fun y hy => hptK _ hj y hy)
      have h2 : Q (j + 1) = fun y => (P (pt (j + 1) y)).comp (Q j y) := funext (hQs j)
      rw [h2]
      exact h1.clm_comp (ih (by omega))
  let W := LinearMap.range (P y₀ : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))
  let bW : Module.Basis (Fin r) ℝ W := Module.finBasisOfFinrankEq ℝ W (hrank y₀ hy₀)
  let b : Fin r → (Fin N → ℝ) := fun i => (bW i : Fin N → ℝ)
  have hb : LinearIndependent ℝ b := bW.linearIndependent.map' W.subtype W.ker_subtype
  have hfix : ∀ z x, x ∈ LinearMap.range (P z : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) → z ∈ K →
      P z x = x := by
    rintro z x ⟨w, rfl⟩ hz
    have h := congrArg (fun T => T w) (hidem z hz)
    simpa using h
  have hinv : ∀ j ≤ L, ∀ y ∈ K, LinearIndependent ℝ (fun i => Q j y (b i)) ∧
      ∀ i, Q j y (b i) ∈ LinearMap.range (P (pt j y) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) := by
    intro j
    induction j with
    | zero =>
      intro _ y hy
      have hbi : ∀ i, b i ∈ W := fun i => (bW i).2
      have hQb : ∀ i, Q 0 y (b i) = b i := fun i => by
        rw [hQ0]
        exact hfix y₀ _ (hbi i) hy₀
      refine ⟨?_, fun i => ?_⟩
      · simp_rw [hQb]
        exact hb
      · rw [hQb, hpt0]
        exact hbi i
    | succ j ih =>
      intro hj y hy
      obtain ⟨hli, hmem⟩ := ih (by omega) y hy
      have hzK : pt j y ∈ K := hptK j (by omega) y hy
      have hz'K : pt (j + 1) y ∈ K := hptK (j + 1) hj y hy
      have hclose : ‖P (pt (j + 1) y) - P (pt j y)‖ < 1 / 2 := by
        rw [← dist_eq_norm]
        exact hδP _ hz'K _ hzK (hptd j y hy)
      refine ⟨?_, fun i => ?_⟩
      · simp_rw [hQs]
        have hdisj : Disjoint (Submodule.span ℝ (Set.range fun i => Q j y (b i)))
            (LinearMap.ker (P (pt (j + 1) y) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))) := by
          rw [Submodule.disjoint_def]
          intro x hx hxk
          have hxW : x ∈ LinearMap.range (P (pt j y) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) :=
            (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hmem i)) hx
          have hPx : P (pt j y) x = x := hfix _ _ hxW hzK
          have hk : P (pt (j + 1) y) x = 0 := hxk
          have h1 : ‖x‖ ≤ 1 / 2 * ‖x‖ := by
            calc ‖x‖ = ‖(P (pt (j + 1) y) - P (pt j y)) x‖ := by
                    rw [sub_apply, hk, hPx, zero_sub, norm_neg]
              _ ≤ ‖P (pt (j + 1) y) - P (pt j y)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 / 2 * ‖x‖ := by gcongr
          have h2 : ‖x‖ = 0 := by linarith [norm_nonneg x]
          exact norm_eq_zero.1 h2
        exact hli.map hdisj
      · rw [hQs]
        exact ⟨_, rfl⟩
  refine ⟨fun y i => Q L y (b i), ?_, fun y hy => ?_⟩
  · exact continuousOn_pi.2 fun i => (hQc L le_rfl).clm_apply continuousOn_const
  · obtain ⟨h1, h2⟩ := hinv L le_rfl y hy
    refine ⟨h1, fun i => ?_⟩
    have h3 := h2 i
    rwa [hptL] at h3

theorem exists_continuous_kernel_frame {d N r s : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (hKc : Convex ℝ K)
    (B : (Fin d → ℝ) → Matrix (Fin r) (Fin N) ℝ) (hB : ContinuousOn B K)
    (hsurj : ∀ y ∈ K, Function.Surjective (B y).mulVec) (hs : s + r = N) :
    ∃ F : (Fin d → ℝ) → Fin s → (Fin N → ℝ), ContinuousOn F K ∧
      ∀ y ∈ K, LinearIndependent ℝ (F y) ∧ ∀ i, (B y).mulVec (F y i) = 0 := by
  classical
  have hGpd : ∀ y ∈ K, (B y * (B y).transpose).PosDef := by
    intro y hy
    have h := Matrix.PosDef.mul_conjTranspose_self (B y) ?_
    · rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    · intro x x' hxx'
      have hsub : Matrix.vecMul (x - x') (B y) = 0 := by
        rw [Matrix.sub_vecMul]; exact sub_eq_zero.2 hxx'
      obtain ⟨v, hv⟩ := hsurj y hy (x - x')
      have h0 : (x - x') ⬝ᵥ (x - x') = 0 := by
        calc (x - x') ⬝ᵥ (x - x') = (x - x') ⬝ᵥ (B y).mulVec v := by rw [hv]
          _ = Matrix.vecMul (x - x') (B y) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
          _ = 0 := by rw [hsub, zero_dotProduct]
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0)
  have hGdet : ∀ y ∈ K, (B y * (B y).transpose).det ≠ 0 := fun y hy => (hGpd y hy).det_pos.ne'
  let Φ : Matrix (Fin r) (Fin (N)) ℝ → Matrix (Fin (N)) (Fin (N)) ℝ := fun X =>
    1 - X.transpose * (((X * X.transpose).det)⁻¹ • (X * X.transpose).adjugate) * X
  have hΦinv : ∀ X : Matrix (Fin r) (Fin (N)) ℝ, (X * X.transpose).det ≠ 0 →
      Φ X = 1 - X.transpose * (X * X.transpose)⁻¹ * X := by
    intro X hX
    simp only [Φ, Matrix.inv_def, Ring.inverse_eq_inv']
  have hΦc : ContinuousOn Φ {X | (X * X.transpose).det ≠ 0} := by
    have hΨ : Continuous (fun p : ℝ × Matrix (Fin r) (Fin (N)) ℝ =>
        1 - p.2.transpose * (p.1 • (p.2 * p.2.transpose).adjugate) * p.2) := by
      refine continuous_const.sub ?_
      refine Continuous.matrix_mul (Continuous.matrix_mul continuous_snd.matrix_transpose ?_)
        continuous_snd
      exact continuous_fst.smul (Continuous.matrix_adjugate
        (continuous_snd.matrix_mul continuous_snd.matrix_transpose))
    have hc : ContinuousOn (fun X : Matrix (Fin r) (Fin (N)) ℝ => ((X * X.transpose).det)⁻¹)
        {X | (X * X.transpose).det ≠ 0} :=
      ((continuous_id.matrix_mul continuous_id.matrix_transpose).matrix_det).continuousOn.inv₀
        fun X hX => hX
    refine (hΨ.comp_continuousOn (hc.prodMk continuousOn_id)).congr fun X _ => ?_
    simp only [Φ, Function.comp_apply, id]
  let P : (Fin d → ℝ) → (Fin (N) → ℝ) →L[ℝ] (Fin (N) → ℝ) := fun y =>
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Φ (B y)))
  have hPapp : ∀ y v, P y v = (Φ (B y)).mulVec v := fun y v => rfl
  have hPc : ContinuousOn P K := by
    rw [continuousOn_clm_apply]
    intro v
    simp only [hPapp]
    have h1 : ContinuousOn (fun y => Φ (B y)) K := hΦc.comp hB fun y hy => hGdet y hy
    exact (continuous_id.matrix_mulVec continuous_const).comp_continuousOn h1
  have hQ : ∀ y ∈ K, B y * Φ (B y) = 0 := by
    intro y hy
    rw [hΦinv _ (hGdet y hy), Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hGdet y hy)),
      Matrix.one_mul, sub_self]
  have hPidem : ∀ y ∈ K, (P y).comp (P y) = P y := by
    intro y hy
    ext1 v
    rw [ContinuousLinearMap.comp_apply, hPapp, hPapp, Matrix.mulVec_mulVec]
    congr 1
    have h := hQ y hy
    nth_rewrite 1 [hΦinv _ (hGdet y hy)]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ (B y), h, Matrix.mul_zero, sub_zero]
  have hrange : ∀ y ∈ K, LinearMap.range (P y : (Fin (N) → ℝ) →ₗ[ℝ] (Fin (N) → ℝ)) =
      LinearMap.ker (Matrix.mulVecLin (B y)) := by
    intro y hy
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      change (B y).mulVec ((Φ (B y)).mulVec u) = 0
      rw [Matrix.mulVec_mulVec, hQ y hy, Matrix.zero_mulVec]
    · intro hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      refine ⟨v, ?_⟩
      change (Φ (B y)).mulVec v = v
      rw [hΦinv _ (hGdet y hy), Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_zero, sub_zero]
  have hrank : ∀ y ∈ K,
      Module.finrank ℝ (LinearMap.range (P y : (Fin (N) → ℝ) →ₗ[ℝ] (Fin (N) → ℝ))) = s := by
    intro y hy
    rw [hrange y hy]
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (B y))
    have htop : LinearMap.range (Matrix.mulVecLin (B y)) = ⊤ := by
      rw [LinearMap.range_eq_top]
      exact hsurj y hy
    rw [htop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  obtain ⟨F, hFc, hF⟩ := exists_frame_of_projections hK hKc P hPc hPidem hrank
  refine ⟨F, hFc, fun y hy => ⟨(hF y hy).1, fun i => ?_⟩⟩
  have h := (hF y hy).2 i
  rw [hrange y hy, LinearMap.mem_ker, Matrix.mulVecLin_apply] at h
  exact h
end DifferentialGeometry.Bundle

end
