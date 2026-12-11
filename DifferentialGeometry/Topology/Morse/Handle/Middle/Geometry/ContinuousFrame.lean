module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels

public section

open Set

noncomputable section

namespace DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry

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
  obtain ⟨F, hFc, hF⟩ := Topology.exists_frame_of_projections hK hKc P hPc hPidem hrank
  refine ⟨F, hFc, fun y hy => ⟨(hF y hy).1, fun i => ?_⟩⟩
  have h := (hF y hy).2 i
  rw [hrange y hy, LinearMap.mem_ker, Matrix.mulVecLin_apply] at h
  exact h
end DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry

end
